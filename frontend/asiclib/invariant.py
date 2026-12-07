"""Invariant certificates (M4): an untrusted model checker finds an inductive
invariant, Lean re-proves it.

1. The flat model goes to BTOR2 (`asiclib.btor`), property = its `assert`s.
2. pono races the IC3 engines `mbic3` and `ic3bits` to find an inductive
   invariant as an SMT-LIB term over the `State` field names.
3. The term becomes a Lean `inv : State → Bool`, and the emitted file proves
   `inv_init`, `inv_step` and `inv_prop` with `bv_decide`, and from them
   `always`: every assertion holds on every cycle, under every stimulus.

Nothing here is trusted: a wrong invariant or a translation slip makes the
Lean proof fail. When the checker finds a counterexample, `prove` reports it
and emits nothing.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from pathlib import Path
import re
import subprocess
from subprocess import TimeoutExpired
import tempfile
from threading import Lock
import time

from asiclib import audit, btor, emit_lean, lean_worker, tools
from asiclib.errors import ASIClibError, Unsupported
from asiclib.ir import Model

ENGINES = ("mbic3", "ic3bits")


# ---------------------------------------------------------------------------
# The checker


@dataclass
class CheckerResult:
    status: str            # "proved" | "refuted" | "unknown"
    engine: str
    invariant: str | None  # the SMT-LIB term, when proved
    log: str


def find_pono():
    path = tools.find("pono")
    if path is None:
        raise ASIClibError("pono not found: put it on PATH, set ASICLIB_PONO, or install the OSS CAD Suite")
    return path


def _checker_answer(model: Model, engine: str, out: str, logs: list[str]) -> CheckerResult | None:
    logs.append(f"[{engine}]\n{out}")
    lines = [line.strip() for line in out.splitlines()]
    if "sat" in lines:
        return CheckerResult("refuted", engine, None, "\n".join(logs))
    if "unsat" in lines:
        inv = next((line[len("INVAR:"):].strip() for line in lines if line.startswith("INVAR:")), None)
        if inv:
            # Some pono versions promote inputs to state. Reject invariants over them.
            try:
                to_lean(model, inv)
            except Unsupported as exc:
                logs.append(f"[{engine}] invariant not usable: {exc}; trying the next engine")
            else:
                return CheckerResult("proved", engine, inv, "\n".join(logs))
    return None


def _race_engines(model: Model, work: Path, src: Path, pono: str | Path, timeout: float,
                  engines) -> CheckerResult:
    logs: list[str] = []
    running: set[subprocess.Popen] = set()
    lock = Lock()
    stopped = False
    env = tools._env()

    def run(engine: str) -> str:
        with lock:
            if stopped:
                return ""
            process = subprocess.Popen([str(pono), "-e", engine, "--show-invar", str(src)],
                                       cwd=work, env=env, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                                       errors="replace")
            running.add(process)
        try:
            return process.communicate(timeout=timeout)[0]
        except TimeoutExpired:
            process.kill()
            process.communicate()
            raise
        finally:
            with lock:
                running.discard(process)

    with ThreadPoolExecutor(max_workers=len(engines)) as pool:
        futures = {pool.submit(run, engine): engine for engine in engines}
        try:
            for future in as_completed(futures):
                engine = futures[future]
                try:
                    out = future.result()
                except TimeoutExpired as exc:
                    logs.append(f"[{engine}] {tools.timeout_log(exc)}")
                    continue
                except OSError as exc:
                    logs.append(f"[{engine}] {exc}")
                    continue
                answer = _checker_answer(model, engine, out, logs)
                if answer is not None:
                    return answer
        finally:
            with lock:
                stopped = True
                for process in running:
                    process.kill()
    return CheckerResult("unknown", "", None, "\n".join(logs))


def run_checker(model: Model, work: Path, timeout: float = 600, engines=ENGINES) -> CheckerResult:
    pono = find_pono()
    src = work / "model.btor"
    src.write_text(btor.emit(model), encoding="utf-8")
    if not tools.is_run_patched() and len(engines) > 1:
        return _race_engines(model, work, src.resolve(), pono, timeout, engines)
    logs = []
    # engines differ by orders of magnitude per design (mbic3 can stall where ic3bits
    # takes a second): every engine gets a short budget first, then the full one
    short = min(timeout, 10.0)
    plan = [(e, short) for e in engines] + ([(e, timeout) for e in engines] if timeout > short else [])
    for engine, budget in plan:
        try:
            r = tools.run([pono, "-e", engine, "--show-invar", src], work, timeout=budget)
        except TimeoutExpired as exc:
            logs.append(f"[{engine}] {tools.timeout_log(exc)}")
            continue
        except OSError as exc:
            logs.append(f"[{engine}] {exc}")
            continue
        answer = _checker_answer(model, engine, r.stdout, logs)
        if answer is not None:
            return answer
    return CheckerResult("unknown", "", None, "\n".join(logs))


def counterexample(model: Model, work: Path, bound: int = 40, timeout: float = 600) -> str:
    """A BMC run with a witness, for the report."""
    pono = find_pono()
    r = tools.run([pono, "-e", "bmc", "-k", str(bound), "--witness", work / "model.btor"], work,
                  timeout=timeout)
    return r.stdout


# ---------------------------------------------------------------------------
# SMT-LIB to Lean


def _tokens(text: str):
    for m in re.finditer(r"\(|\)|\|[^|]*\||[^\s()]+", text):
        yield m.group(0)


def parse_sexpr(text: str):
    stack: list[list] = [[]]
    for tok in _tokens(text):
        if tok == "(":
            stack.append([])
        elif tok == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(tok[1:-1] if tok.startswith("|") else tok)
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ASIClibError(f"unbalanced SMT-LIB term: {text[:200]}")
    return stack[0][0]


class _ToLean:
    """Translate an SMT-LIB term to a Lean `Bool`/`BitVec` expression with its sort
    ("bool" or a width)."""

    def __init__(self, model: Model):
        names = emit_lean.state_names(model)
        self.vars = {v.name: (f"s.{emit_lean.field_path(names, v.name, str)}", v.width)
                     for v in model.states}
        self.vars[btor.OK] = ("(1#1)", 1)
        self.lets = 0

    def lit(self, tok: str):
        if tok.startswith("#b"):
            return f"({int(tok[2:], 2)}#{len(tok) - 2})", len(tok) - 2
        if tok.startswith("#x"):
            return f"({int(tok[2:], 16)}#{4 * (len(tok) - 2)})", 4 * (len(tok) - 2)
        return None

    def tr(self, e, env):
        if isinstance(e, str):
            if e in ("true", "false"):
                return e, "bool"
            lit = self.lit(e)
            if lit:
                return lit
            if e in env:
                return env[e]
            if e in self.vars:
                return self.vars[e]
            raise Unsupported(f"invariant mentions {e!r}, which is not a state field")
        head = e[0]
        if isinstance(head, list):  # indexed operator: ((_ extract i j) x)
            idx = head
            if idx[0] != "_":
                raise Unsupported(f"SMT-LIB operator {idx}")
            (x, w), = [self.tr(a, env) for a in e[1:]]
            name = idx[1]
            if name == "extract":
                hi, lo = int(idx[2]), int(idx[3])
                return f"(BitVec.extractLsb' {lo} {hi - lo + 1} {x})", hi - lo + 1
            if name == "zero_extend":
                k = int(idx[2])
                return f"(BitVec.setWidth {w + k} {x})", w + k
            if name == "sign_extend":
                k = int(idx[2])
                return f"(BitVec.signExtend {w + k} {x})", w + k
            raise Unsupported(f"SMT-LIB operator (_ {name} ...)")
        if head == "_":  # (_ bvN w)
            if e[1].startswith("bv"):
                w = int(e[2])
                return f"({int(e[1][2:])}#{w})", w
            raise Unsupported(f"SMT-LIB term {e}")
        if head == "let":
            # a chain of lets (pono nests one per shared subterm) is walked in a loop,
            # not by recursion: it can be thousands deep
            env = dict(env)
            binds = []
            while isinstance(e, list) and e and e[0] == "let":
                for name, val in e[1]:
                    expr, sort = self.tr(val, env)
                    self.lets += 1
                    local = f"l_{self.lets}"
                    ty = "Bool" if sort == "bool" else f"BitVec {sort}"
                    binds.append(f"let {local} : {ty} := {expr}\n  ")
                    env[name] = (local, sort)
                e = e[2]
            body, sort = self.tr(e, env)
            return "(" + "".join(binds) + body + ")", sort
        args = [self.tr(a, env) for a in e[1:]]
        xs = [a for a, _ in args]
        sorts = [s for _, s in args]
        bv = {"bvand": "&&&", "bvor": "|||", "bvxor": "^^^", "bvadd": "+", "bvsub": "-", "bvmul": "*"}
        if head in bv:
            return "(" + f" {bv[head]} ".join(xs) + ")", sorts[0]
        if head in ("bvnand", "bvnor", "bvxnor"):
            op = {"bvnand": "&&&", "bvnor": "|||", "bvxnor": "^^^"}[head]
            return f"(~~~({xs[0]} {op} {xs[1]}))", sorts[0]
        if head == "bvnot":
            return f"(~~~{xs[0]})", sorts[0]
        if head == "bvneg":
            return f"(-{xs[0]})", sorts[0]
        fn = {"bvudiv": "BitVec.smtUDiv", "bvurem": "BitVec.umod", "bvsdiv": "BitVec.smtSDiv",
              "bvsrem": "BitVec.srem", "bvsmod": "BitVec.smod", "bvashr": "BitVec.sshiftRight'"}
        if head in fn:
            return f"({fn[head]} {xs[0]} {xs[1]})", sorts[0]
        if head == "bvshl":
            return f"({xs[0]} <<< {xs[1]})", sorts[0]
        if head == "bvlshr":
            return f"({xs[0]} >>> {xs[1]})", sorts[0]
        cmp = {"bvult": ("ult", False), "bvule": ("ule", False), "bvugt": ("ult", True),
               "bvuge": ("ule", True), "bvslt": ("slt", False), "bvsle": ("sle", False),
               "bvsgt": ("slt", True), "bvsge": ("sle", True)}
        if head in cmp:
            f, swap = cmp[head]
            a, b = (xs[1], xs[0]) if swap else (xs[0], xs[1])
            return f"(BitVec.{f} {a} {b})", "bool"
        if head == "concat":
            return "(" + " ++ ".join(xs) + ")", sum(sorts)
        if head == "bvcomp":
            return f"(if {xs[0]} = {xs[1]} then (1#1) else (0#1))", 1
        if head == "=":
            return "(" + " && ".join(f"({xs[k]} == {xs[k + 1]})" for k in range(len(xs) - 1)) + ")", "bool"
        if head == "distinct":
            if len(xs) != 2:
                raise Unsupported("n-ary distinct")
            return f"({xs[0]} != {xs[1]})", "bool"
        if head in ("and", "or"):
            op = " && " if head == "and" else " || "
            return "(" + op.join(xs) + ")", "bool"
        if head == "xor":
            return "(" + " ^^ ".join(xs) + ")", "bool"
        if head == "not":
            return f"(!{xs[0]})", "bool"
        if head == "=>":
            return f"(!{xs[0]} || {xs[1]})", "bool"
        if head == "ite":
            return f"(if {xs[0]} then {xs[1]} else {xs[2]})", sorts[1]
        raise Unsupported(f"SMT-LIB operator {head}")


def _deep(fn, *args):
    """`fn(*args)` on a thread with a large stack: invariants nest thousands deep."""
    import sys
    import threading
    out: dict = {}

    def body():
        try:
            out["v"] = fn(*args)
        except BaseException as exc:  # re-raised on the caller's thread
            out["e"] = exc
    old_limit, old_size = sys.getrecursionlimit(), threading.stack_size()
    sys.setrecursionlimit(max(old_limit, 200000))
    threading.stack_size(64 * 1024 * 1024)
    try:
        t = threading.Thread(target=body)
        t.start()
        t.join()
    finally:
        threading.stack_size(old_size)
        sys.setrecursionlimit(old_limit)
    if "e" in out:
        raise out["e"]
    return out["v"]


def to_lean(model: Model, term: str) -> str:
    expr, sort = _deep(lambda: _ToLean(model).tr(parse_sexpr(term), {}))
    return expr if sort == "bool" else f"({expr} == (1#1))" if sort == 1 else f"({expr} != 0#{sort})"


# ---------------------------------------------------------------------------
# The certificate


def emit_cert(model: Model, ns: str, inv_lean: str, defs: list[str], engine: str,
              imports: tuple[str, ...] = ()) -> str:
    unfold = ", ".join(["inv"] + defs)
    pre = "assm s i = true → " if model.assumes() else ""
    lines = ["/-",
             f"  Generated by asiclib from `{model.top}`: an inductive invariant found by pono "
             f"({engine}), re-proved in Lean. Do not edit.",
             "-/"]
    lines += [f"import {m}" for m in imports] + ["import ASIClib.Invariant", ""]
    lines += ["set_option autoImplicit false", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
              "set_option linter.all false", "", f"namespace {ns}.Inv", "", f"open ASIClib {ns}", "",
              "/-- The invariant, from the model checker. -/",
              f"def inv (s : State) : Bool :=", f"  {inv_lean}", "",
              "theorem inv_init : inv init = true := by",
              f"  model_reduce [{unfold}, {ns}.init]", "  inv_decide", "",
              f"theorem inv_step (s : State) (i : Input) : {pre}inv s = true → inv (next s i) = true := by",
              f"  model_reduce [{unfold}]", "  inv_decide", "",
              f"theorem inv_prop (s : State) (i : Input) : {pre}inv s = true → prop s i = true := by",
              f"  model_reduce [{unfold}]", "  inv_decide", ""]
    if model.assumes():
        lines += ["/-- **Every assertion holds on every cycle** of a run that meets the assumptions. -/",
                  "theorem always (stim : Nat → Input)",
                  "    (ha : ∀ n, assm (machine.stateAt stim init n) (stim n) = true) (n : Nat) :",
                  "    prop (machine.stateAt stim init n) (stim n) = true :=",
                  "  Machine.always_of_inv_under (step := next) (out := out) (init := init)\n    inv assm prop inv_init inv_step inv_prop stim ha n", ""]
    else:
        lines += ["/-- **Every assertion holds on every cycle**, under every stimulus. -/",
                  "theorem always (stim : Nat → Input) (n : Nat) :",
                  "    prop (machine.stateAt stim init n) (stim n) = true :=",
                  "  Machine.always_of_inv (step := next) (out := out) (init := init)\n    inv prop inv_init inv_step inv_prop stim n", ""]
    lines += [
              f"end {ns}.Inv", ""]
    return "\n".join(lines)


@dataclass
class ProveResult:
    status: str        # "proved" | "refuted" | "unknown" | "lean-failed" | "vacuous"
    engine: str
    invariant: str | None
    lean_text: str | None
    seconds: float
    log: str
    axioms: list[str] = field(default_factory=list)
    vacuity: str = ""

    @property
    def ok(self) -> bool:
        return self.status == "proved"

    def render(self) -> str:
        head = {"proved": f"PROVED: every assertion holds on every cycle (invariant from {self.engine}, "
                          f"re-proved in Lean, {self.seconds:.1f} s)",
                "refuted": "REFUTED: an assertion fails (counterexample below)",
                "unknown": "UNKNOWN: the model checker found neither an invariant nor a counterexample",
                "lean-failed": "LEAN FAILED: the checker's invariant did not re-prove (a bug: please report)",
                "vacuous": f"VACUOUS: {self.vacuity or 'assertions are vacuously satisfied'}"
                }[self.status]
        return head if self.ok else head + "\n" + self.log[-4000:]


def prove(model: Model, workdir=None, timeout: float = 600, check_vacuity: bool = True) -> ProveResult:
    """Find an invariant for `model`'s assertions and check the certificate with Lean."""
    with tempfile.TemporaryDirectory(prefix="asiclib-inv-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        t0 = time.monotonic()
        res = run_checker(model, work, timeout)
        if res.status == "refuted":
            return ProveResult("refuted", res.engine, None, None, time.monotonic() - t0,
                               counterexample(model, work, timeout=timeout))
        if res.status != "proved":
            return ProveResult("unknown", "", None, None, time.monotonic() - t0, res.log)
        (work / "invariant.smt2").write_text(res.invariant + "\n", encoding="utf-8")
        ns = f"InvCheck.{model.name}"
        mtext, defs = emit_lean.emit_full(model, ns)
        cert = emit_cert(model, ns, to_lean(model, res.invariant), defs, res.engine)
        if model.assumes():
            expected = (f"∀ (stim : Nat → {ns}.Input), "
                        f"(∀ n, {ns}.assm ({ns}.machine.stateAt stim {ns}.init n) (stim n) = true) → "
                        f"∀ (n : Nat), {ns}.prop ({ns}.machine.stateAt stim {ns}.init n) (stim n) = true")
        else:
            expected = (f"∀ (stim : Nat → {ns}.Input) (n : Nat), "
                        f"{ns}.prop ({ns}.machine.stateAt stim {ns}.init n) (stim n) = true")
        audit_cmd = audit.audit_line(f"{ns}.Inv.always", expected_type=expected)
        bundle = ["import ASIClib.Invariant", "import ASIClib.Audit"] + \
            [l for l in mtext.splitlines() if not l.startswith("import ")] + \
            [l for l in cert.splitlines() if not l.startswith("import ")] + ["", audit_cmd]
        text = "\n".join(l for l in mtext.splitlines() if l.startswith("import ")) + "\n" + "\n".join(bundle) + "\n"
        src = work / "InvCheck.lean"
        src.write_text(text, encoding="utf-8")
        vac_summary = ""
        if check_vacuity:
            with ThreadPoolExecutor(max_workers=2) as pool:
                vacuity = pool.submit(audit.check_non_vacuity, model, work, timeout=min(timeout, 60.0))
                lean = pool.submit(lean_worker.check, src, text, module_name="InvCheck", timeout=3600)
                vac = vacuity.result()
                vac_summary = vac.summary
                if not vac.ok:
                    return ProveResult("vacuous", res.engine, res.invariant, None, time.monotonic() - t0,
                                       vac.summary + ("\n" + vac.log if vac.log else ""), vacuity=vac.summary)
                ok, stdout = lean.result()
        else:
            ok, stdout = lean_worker.check(src, text, module_name="InvCheck", timeout=3600)
        ok = ok and "error" not in stdout
        axioms: list[str] = []
        log = stdout + "\n" + res.log
        if ok:
            ar = audit.parse_audit(stdout, [f"{ns}.Inv.always"])
            if not ar.ok:
                ok = False
                log = f"{ar.error}\n{log}"
            axioms = ar.axioms
        return ProveResult("proved" if ok else "lean-failed", res.engine, res.invariant, cert,
                           time.monotonic() - t0, log, axioms=axioms, vacuity=vac_summary)
