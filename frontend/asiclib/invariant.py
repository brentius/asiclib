"""Invariant certificates (M4): an untrusted model checker finds an inductive
invariant, Lean re-proves it.

1. The flat model goes to BTOR2 (`asiclib.btor`), property = its `assert`s.
2. Pono IC3 and ABC PDR race to find an inductive invariant. Pono returns
   SMT-LIB. ABC returns blocked cubes over AIGER latches, which are mapped
   back to SMT-LIB over the same `State` fields.
3. The term becomes a Lean `inv : State → Bool`, and the emitted file proves
   `inv_init`, `inv_step` and `inv_prop` with `bv_decide`, and from them
   `always`: every assertion holds on every cycle, under every stimulus.

Nothing here is trusted: a wrong invariant or a translation slip makes the
Lean proof fail. When the checker finds a counterexample, `prove` reports it
and writes untrusted debug artifacts.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field, replace
from pathlib import Path
import re
import subprocess
from subprocess import TimeoutExpired
import tempfile
from threading import Lock
import time

from asiclib import audit, btor, difftest, emit_lean, lean_worker, sim, tools, vcd
from asiclib.config import Design
from asiclib.errors import ASIClibError, Unsupported
from asiclib.ir import Model, StateVar

ABC_ENGINE = "abc-pdr"
ENGINES = ("mbic3", "ic3bits", ABC_ENGINE)
# pono's IC3 engines give up (unknown) at `-k` frames, default 10; let the
# timeout bound the search instead (a Gray pointer next to a binary counter
# needs 18 frames at 4 bits).
IC3_FRAMES = 100000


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


@dataclass(frozen=True)
class _AbcLatch:
    field: str
    bit: int
    inverted: bool
    symbol: str


def _abc_latches(vmap: str, state_wires: dict[str, tuple[str, int, int]],
                 count: int) -> list[_AbcLatch]:
    """Read a one-to-one map from AIGER latch positions to original state bits."""
    slots = {}
    mapped = set()
    for line in vmap.splitlines():
        fields = line.split(maxsplit=3)
        if len(fields) != 4 or fields[0] not in ("latch", "invlatch") or fields[3] not in state_wires:
            continue
        kind, slot, bit, wire = fields
        slot, bit = int(slot), int(bit)
        state, width, init = state_wires[wire]
        inverted = kind == "invlatch"
        if (not 0 <= slot < count or not 0 <= bit < width or (slot in slots or (wire, bit) in mapped)
                or inverted != bool((init >> bit) & 1)):
            raise Unsupported(f"ABC latch map is ambiguous or inconsistent at {line!r}")
        symbol = f"{'!' if inverted else ''}{wire}" + (f"[{bit}]" if width > 1 else "")
        slots[slot] = _AbcLatch(state, bit, inverted, symbol)
        mapped.add((wire, bit))
    if len(slots) != count or count != sum(width for _, width, _ in state_wires.values()):
        raise Unsupported("ABC latch map does not account for every model state bit")
    return [slots[slot] for slot in range(count)]


def _abc_invariant(pla: str, latches: list[_AbcLatch], folded: bool) -> str:
    """Project the complement of ABC's blocked cubes onto model state."""
    lines = [line.split() for line in pla.splitlines() if line.strip() and not line.lstrip().startswith("#")]
    headings = {line[0]: line[1:] for line in lines if line[0].startswith(".")}
    rows = [line for line in lines if not line[0].startswith(".")]
    labels = headings.get(".ilb", [])
    count = len(latches) + int(folded)
    if (len(labels) != count or headings.get(".i") != [str(count)] or headings.get(".o") != ["1"]
            or headings.get(".p") != [str(len(rows))] or lines[-1:] != [[".e"]]):
        raise Unsupported("ABC PLA does not describe the expected latch set")
    numbered = all(re.fullmatch(r"lo\d+", label) and int(label[2:]) == k for k, label in enumerate(labels))
    if folded:
        # With sequential cleanup disabled, fold copies the original latches
        # in order and appends one zero-initialized constraint-violation latch.
        if not numbered:
            raise Unsupported("ABC folded PLA latch order could not be established")
    elif not numbered:
        for label, latch in zip(labels, latches, strict=True):
            if label != latch.symbol and not ("[" not in latch.symbol and label == latch.symbol + "[0]"):
                raise Unsupported(f"ABC PLA latch {label!r} disagrees with the AIGER latch map")
    clauses = []
    for row in rows:
        if len(row) != 2 or row[1] != "1" or len(row[0]) != count or set(row[0]) - set("01-"):
            raise Unsupported("ABC PLA contains an invalid blocked cube")
        cube = row[0]
        if folded and cube[-1] == "1":
            continue  # states in violation of the constraints are out of scope
        literals = []
        for value, latch in zip(cube, latches):
            if value == "-":
                continue
            other = int(value) ^ int(latch.inverted) ^ 1
            literals.append(f"(= ((_ extract {latch.bit} {latch.bit}) |{latch.field}|) #b{other})")
        clauses.append(f"(or {' '.join(literals)})" if len(literals) > 1 else next(iter(literals), "false"))
    return f"(and {' '.join(clauses)})" if len(clauses) > 1 else next(iter(clauses), "true")


def _run_abc(model: Model, src: Path, yosys: Path, abc: Path, timeout: float, run) -> str:
    start = time.monotonic()
    rtl, wires = btor.assertion_verilog(src.read_text(encoding="utf-8"))
    expected = {(state.name, state.width, state.init) for state in model.states} | {(btor.OK, 1, 1)}
    expected.update((symbol, mem.width, mem.init[index]) for mem, index, symbol in btor.memory_words(model))
    if (set(wires.values()) != expected or len(wires) != len(expected)
            or len({name for name, _, _ in wires.values()}) != len(wires)):
        raise Unsupported("ABC state declarations disagree with the model")
    work = src.parent / "abc"
    work.mkdir(exist_ok=True)
    pla = work / "inv.pla"
    pla.unlink(missing_ok=True)
    (work / "design.v").write_text(rtl, encoding="utf-8")
    # Named AIGER latches with several Verilog aliases become several PLA
    # labels for the same column. The vmap already recovers the model names.
    symbols = "" if model.memories else "-symbols "
    script = ("read_verilog -formal design.v; hierarchy -top asiclib_checker; proc; chformal -lower; "
              "opt_expr; techmap; opt_expr; aigmap; "
              f"write_aiger -I -zinit {symbols}-vmap design.vmap design.aig")
    code, out = run([yosys, "-Q", "-q", "-p", script], work, timeout)
    if code != 0:
        return out
    with (work / "design.aig").open("rb") as stream:
        header = stream.readline().split()
    if len(header) < 7 or header[0] != b"aig" or header[4] != b"0" or header[6] != b"1":
        raise Unsupported("ABC expected a binary AIGER file with one bad property")
    count = int(header[3])
    folded = len(header) > 7 and int(header[7]) > 0
    latches = _abc_latches((work / "design.vmap").read_text(encoding="utf-8"), wires, count)
    remaining = timeout - (time.monotonic() - start)
    if remaining <= 0:
        return out + "\nABC timed out during AIGER preparation"
    # -s preserves latch order in fold. -e makes the PLA list all latch columns.
    pdr = "read_aiger design.aig; fold -s; pdr -d -e -I inv.pla"
    code, log = run([abc, "-c", pdr], work, remaining)
    out += "\n" + log
    if code == 0 and "Property proved." in log and pla.is_file():
        candidate = _abc_invariant(pla.read_text(encoding="utf-8"), latches, folded)
        out += f"\nunsat\nINVAR: {candidate}\n"
    return out


def _run_engine(model: Model, engine: str, work: Path, src: Path, paths, timeout: float, run) -> str:
    if engine == ABC_ENGINE:
        yosys, abc = paths
        return _run_abc(model, src, yosys, abc, timeout, run)
    (pono,) = paths
    _, out = run([pono, "-e", engine, "-k", str(IC3_FRAMES), "--show-invar", src], work, timeout)
    return out


def _race_engines(model: Model, work: Path, src: Path, timeout: float, engines, logs) -> CheckerResult:
    running: set[subprocess.Popen] = set()
    lock = Lock()
    stopped = False
    env = tools._env()

    def run(command, cwd: Path, budget: float) -> tuple[int, str]:
        with lock:
            if stopped:
                return 1, ""
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                                       errors="replace")
            running.add(process)
        try:
            out = process.communicate(timeout=budget)[0]
            return process.returncode, out
        except TimeoutExpired:
            process.kill()
            process.communicate()
            raise
        finally:
            with lock:
                running.discard(process)

    with ThreadPoolExecutor(max_workers=len(engines)) as pool:
        futures = {pool.submit(_run_engine, model, engine, work, src, paths, timeout, run): engine
                   for engine, paths in engines.items()}
        try:
            for future in as_completed(futures):
                engine = futures[future]
                try:
                    out = future.result()
                except TimeoutExpired as exc:
                    logs.append(f"[{engine}] {tools.timeout_log(exc)}")
                    continue
                except (OSError, Unsupported, ValueError) as exc:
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
    work = work.resolve()
    src = work / "model.btor"
    src.write_text(btor.emit(model), encoding="utf-8")
    logs: list[str] = []
    paths = {}
    if any(e != ABC_ENGINE for e in engines):
        try:
            pono = find_pono()
        except ASIClibError as exc:
            logs.append(str(exc))
        else:
            paths.update((e, (pono,)) for e in engines if e != ABC_ENGINE)
    if ABC_ENGINE in engines:
        yosys, abc = tools.find("yosys"), tools.find("yosys-abc")
        if yosys is not None and abc is not None:
            paths[ABC_ENGINE] = (yosys, abc)
        else:
            logs.append(f"[{ABC_ENGINE}] requires yosys and yosys-abc")
    if not tools.is_run_patched() and len(paths) > 1:
        return _race_engines(model, work, src, timeout, paths, logs)

    def run(command, cwd: Path, budget: float) -> tuple[int, str]:
        result = tools.run(command, cwd, timeout=budget)
        return getattr(result, "returncode", 0), result.stdout

    # engines differ by orders of magnitude per design (mbic3 can stall where ic3bits
    # takes a second): every engine gets a short budget first, then the full one
    short = min(timeout, 10.0)
    plan = [(e, short) for e in paths] + ([(e, timeout) for e in paths] if timeout > short else [])
    for engine, budget in plan:
        try:
            out = _run_engine(model, engine, work, src, paths[engine], budget, run)
        except TimeoutExpired as exc:
            logs.append(f"[{engine}] {tools.timeout_log(exc)}")
            continue
        except (OSError, Unsupported, ValueError) as exc:
            logs.append(f"[{engine}] {exc}")
            continue
        answer = _checker_answer(model, engine, out, logs)
        if answer is not None:
            return answer
    return CheckerResult("unknown", "", None, "\n".join(logs))


BMC_ENGINES = ("btormc", "pono")


@dataclass
class BmcResult:
    status: str  # "sat" | "bounded" | "error"
    log: str


def run_bmc(src: Path, engine: str, bound: int, timeout: float) -> BmcResult:
    """Search one BTOR2 bad property, including frame `bound`."""
    executable = tools.find(engine)
    if executable is None:
        return BmcResult("error", f"{engine} not found")
    if engine == "btormc":
        args = ["-kmax", str(bound), "--trace-gen", "--trace-gen-full"]
    elif engine == "pono":
        args = ["-e", "bmc", "-k", str(bound), "--witness"]
    else:
        raise ValueError(f"unknown BMC engine: {engine}")
    try:
        result = tools.run([executable, *args, src.name], src.parent, timeout=timeout)
    except TimeoutExpired as exc:
        return BmcResult("error", tools.timeout_log(exc))
    except OSError as exc:
        return BmcResult("error", str(exc))
    lines = result.stdout.strip().splitlines()
    if "sat" in lines:
        return BmcResult("sat", result.stdout)
    if engine == "btormc" and result.returncode == 0 and not lines:
        # btormc produces no output at default verbosity on bounded exhaustion.
        return BmcResult("bounded", result.stdout)
    if lines in (["unsat"], ["unsat", "b0"]) or (engine == "pono" and lines == ["unknown", "b0"]):
        return BmcResult("bounded", result.stdout)
    return BmcResult("error", result.stdout.strip() or f"{engine} exited with code {result.returncode}")


def counterexample(model: Model, work: Path, bound: int = 40, timeout: float = 600) -> str:
    """A BMC run with a witness, for the report."""
    src = work / "model.btor"
    logs = []
    deadline = time.monotonic() + timeout
    for index, engine in enumerate(BMC_ENGINES):
        budget = deadline - time.monotonic()
        if budget <= 0:
            break
        if engine == "btormc" and "pono" in BMC_ENGINES[index + 1:] and tools.find("pono"):
            budget = min(10.0, budget / 2)
        result = run_bmc(src, engine, bound, budget)
        if result.status == "sat":
            return result.log
        logs.append(f"[{engine}] {result.log.strip() or f'no counterexample through bound {bound}'}")
    return "\n".join(logs)


# ---------------------------------------------------------------------------
# BTOR2 witness replay


def parse_witness(btor_text: str, witness: str) -> tuple[dict[int, dict[str, str]],
                                                         dict[int, dict[str, str]]]:
    """Map input and state frame indexes to the corresponding BTOR2 declarations.

    Each kind has its own declaration order. Optional solver decorations such
    as in__data@2 and count#0 do not affect the mapping. Expanded memory words
    are ordinary state declarations and use the same mapping.
    """
    names: dict[str, list[str]] = {"@": [], "#": []}
    for line in btor_text.splitlines():
        fields = line.split(";", 1)[0].split()
        if len(fields) < 4:
            continue
        if fields[1] == "input":
            names["@"].append(fields[3].removeprefix("in__"))
        elif fields[1] == "state":
            names["#"].append(fields[3])

    frames: dict[str, dict[int, dict[str, str]]] = {"@": {}, "#": {}}
    after_sat = False
    frame = None
    for raw_line in witness.splitlines():
        line = raw_line.strip()
        if not after_sat:
            after_sat = line == "sat"
            continue
        if line == ".":
            if any(frames.values()):
                return frames["@"], frames["#"]
            break
        marker = re.fullmatch(r"([#@])(\d+)", line)
        if marker:
            kind, cycle = marker.groups()
            frame = frames[kind].setdefault(int(cycle), {})
        elif frame is not None and line:
            assignment = re.fullmatch(r"(\d+)\s+([01xXzZ]+)(?:\s+.*)?", line)
            if assignment is None:
                raise ValueError(f"invalid BTOR2 witness assignment: {line}")
            index, value = assignment.groups()
            if int(index) >= len(names[kind]):
                raise ValueError(f"BTOR2 witness {kind} index {index} is out of range")
            frame[names[kind][int(index)]] = value.lower().replace("z", "x")
    raise ValueError("the model checker did not return a complete BTOR2 witness")


def memory_signals(model: Model) -> dict[str, StateVar]:
    """Map flat witness symbols to the address-labelled signals in a waveform."""
    return {symbol: StateVar(f"{mem.name}[{mem.offset + index}]", mem.width, mem.origin, mem.init[index])
            for mem, index, symbol in btor.memory_words(model)}


def _counterexample_trace(model: Model, inputs: dict[int, dict[str, str]],
                          states: dict[int, dict[str, str]]):
    count = max([*inputs, *states]) + 1
    shown = [[inputs.get(cycle, {}).get(sig.name) for sig in model.inputs] for cycle in range(count)]
    # Complete don't-care input bits with zero for the concrete replay.
    rows = [[int((bits or "0").replace("x", "0"), 2) for bits in row] for row in shown]
    state0 = states.get(0, {})
    initial = []
    for sig in model.states:
        bits = state0.get(sig.name, "").rjust(sig.width, "x")
        default = format(sig.init % (1 << sig.width), f"0{sig.width}b")
        value = int("".join(fallback if bit == "x" else bit
                            for bit, fallback in zip(bits, default, strict=True)), 2)
        initial.append(replace(sig, init=value))
    checks = model.asserts()
    buses = [bus for check in checks for bus in (check.en, check.a)]
    # Unrelated outputs can use cells outside the simulator's support.
    # Keep those outputs in the waveform with unknown values.
    observable = [all(node.op in sim.SUPPORTED_OPS for node in model.cone([bus]))
                  for _, bus in model.outputs]
    buses += [bus for (_, bus), supported in zip(model.outputs, observable) if supported]
    nodes = model.cone(buses + [sig.next for sig in [*initial, *model.memories] if sig.next])
    observed = replace(model, states=initial, nodes=nodes)
    bits = dict.fromkeys((piece.ref, bit) for bus in buses for piece in bus if piece.ref
                         for bit in range(piece.lo, piece.lo + piece.length))
    names = {ref_bit: str(k) for k, ref_bit in enumerate(bits)}
    state_rows, probes = sim.state_probe_trace(observed, rows, {name: ref_bit
                                                                for ref_bit, name in names.items()})

    def read(bus, cycle: int) -> int:
        value, offset = 0, 0
        for piece in bus:
            if piece.ref is None:
                part = piece.value
            else:
                part = sum(int(probes[names[piece.ref, piece.lo + k]][cycle]) << k
                           for k in range(piece.length))
            value |= part << offset
            offset += piece.length
        return value

    outputs = [[read(bus, n) if supported else None
                for (_, bus), supported in zip(model.outputs, observable)] for n in range(count)]
    # btor.OK delays the property by a step. The final frame's arbitrary input
    # assignment did not cause the bad state, so do not report it as the cause.
    fail_cycle = next((n for n in range(count - 1)
                       if any(read(c.en, n) and not read(c.a, n) for c in checks)), None)
    failing = [] if fail_cycle is None else [
        {"name": c.name, "origin": c.origin} for c in checks
        if read(c.en, fail_cycle) and not read(c.a, fail_cycle)]
    state_rows[0].update({name: value for name, value in state0.items() if name in state_rows[0]})
    mem_signals = memory_signals(model)
    for cycle, row in enumerate(state_rows):
        raw = states.get(cycle, {})
        row.update({sig.name: raw[symbol] for symbol, sig in mem_signals.items() if symbol in raw})
    for sig in mem_signals.values():
        state_rows[0].setdefault(sig.name, format(sig.init, f"0{sig.width}b"))
    return shown, rows, state_rows, outputs, initial, fail_cycle, failing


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
        for mem, index, symbol in btor.memory_words(model):
            field = emit_lean.field_path(names, mem.name, str)
            self.vars[symbol] = (f"(MemInvariant.memWord s.{field} {index})", mem.width)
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


def _memory_cert(model: Model, ns: str, inv_lean: str, defs: list[str], pre: str) -> list[str]:
    paths = emit_lean.field_paths(emit_lean.state_names(model))
    shapes = [f"decide (s.{paths[mem.name]}.size = {mem.size})" for mem in model.memories]
    sized_inv = "invBits s"
    for shape in reversed(shapes):
        sized_inv = f"{shape} && ({sized_inv})"
    sizes = [f"hmem{k}" for k in range(len(shapes))]
    unfold = ", ".join(["invBits", *defs])
    shape_proof = [f"  · model_reduce [{', '.join(defs)}]\n"
                   f"    simpa only [MemInvariant.size_memWrite] using {hyp}" for hyp in sizes]
    premises = "hassm hinv" if pre else "hinv"
    split_shapes = [f"  intro {premises}",
                    "  simp only [inv, Bool.and_eq_true, decide_eq_true_eq] at hinv ⊢",
                    f"  rcases hinv with ⟨{', '.join([*sizes, 'hinv'])}⟩"]
    bit_proof = [f"revert {premises}", f"model_reduce [{unfold}]",
                 "try simp only [cells_bv, Nat.reduceAdd, Nat.reduceLT, Nat.reducePow, Nat.reduceLeDiff, "
                 f"ite_true, ite_false, {', '.join(sizes)}]",
                 f"clear {' '.join(sizes)}", "mem_inv_widths", "inv_decide"]
    return ["/-- The model checker's invariant over registers and memory words. -/",
            "def invBits (s : State) : Bool :=", f"  {inv_lean}", "",
            "/-- The invariant also fixes the length of every model memory. -/",
            "def inv (s : State) : Bool :=", f"  {sized_inv}", "",
            "theorem inv_init : inv init = true := by",
            f"  model_reduce [inv, {unfold}, {ns}.init]", "  decide", "",
            f"theorem inv_step (s : State) (i : Input) : {pre}inv s = true → inv (next s i) = true := by",
            *split_shapes, f"  refine ⟨{', '.join(['?_'] * (len(sizes) + 1))}⟩",
            *shape_proof, "  · " + "\n    ".join(bit_proof), "",
            f"theorem inv_prop (s : State) (i : Input) : {pre}inv s = true → prop s i = true := by",
            *split_shapes, *(f"  {line}" for line in bit_proof), ""]


def emit_cert(model: Model, ns: str, inv_lean: str, defs: list[str], engine: str,
              imports: tuple[str, ...] = ()) -> str:
    unfold = ", ".join(["inv"] + defs)
    pre = "assm s i = true → " if model.assumes() else ""
    lines = ["/-",
             f"  Generated by asiclib from `{model.top}`: an inductive invariant found by "
             f"{'ABC PDR' if engine == ABC_ENGINE else f'pono ({engine})'}, re-proved in Lean. Do not edit.",
             "-/"]
    library = "ASIClib.MemInvariant" if model.memories else "ASIClib.Invariant"
    lines += [f"import {m}" for m in imports] + [f"import {library}", ""]
    lines += ["set_option autoImplicit false", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
              "set_option linter.all false", "", f"namespace {ns}.Inv", "", f"open ASIClib {ns}", ""]
    if model.memories:
        lines += _memory_cert(model, ns, inv_lean, defs, pre)
    else:
        lines += ["/-- The invariant, from the model checker. -/",
                  "def inv (s : State) : Bool :=", f"  {inv_lean}", "",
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
    vcd_path: str | None = None
    testbench_path: str | None = None
    artifact_warnings: list[str] = field(default_factory=list)
    # structured diagnostics for reports (untrusted, like the counterexample itself)
    failing_assertions: list[dict] = field(default_factory=list)  # {"name", "origin"} at fail_cycle
    fail_cycle: int | None = None
    dead_assertions: list[str] = field(default_factory=list)
    unwitnessed_assertions: list[str] = field(default_factory=list)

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
        if self.ok:
            return head
        return "\n".join([head, self.log[-4000:],
                          *vcd.artifact_lines(self.vcd_path, self.testbench_path, self.artifact_warnings)])


def _refutation(model: Model, checker: CheckerResult, work: Path, workdir, timeout: float,
                started: float, design: Design | None, vcd_path: str | Path | None) -> ProveResult:
    result = ProveResult("refuted", checker.engine, None, None, time.monotonic() - started, checker.log)
    try:
        witness_start = time.monotonic()
        result.log = counterexample(model, work, timeout=timeout)
        src = work / "model.btor"
        btor_text = src.read_text(encoding="utf-8")
        remaining = timeout - (time.monotonic() - witness_start)
        if "sat" not in result.log.splitlines() and remaining > 0:
            # The report's usual shallow BMC can miss a refutation seen by IC3.
            deeper = run_bmc(src, "pono", (1 << 31) - 1, remaining)
            if deeper.status == "sat":
                result.log = deeper.log
        inputs, witness_states = parse_witness(btor_text, result.log)
        shown, rows, states, outputs, initial, fail_cycle, result.failing_assertions = _counterexample_trace(
            model, inputs, witness_states)
        result.fail_cycle = fail_cycle
        target = vcd.artifact_dir(workdir, "asiclib-cex-")
        target.mkdir(parents=True, exist_ok=True)
    except Exception as exc:
        result.artifact_warnings.append(f"could not prepare counterexample artifacts: {exc}")
        return result

    try:
        path = Path(vcd_path).resolve() if vcd_path is not None else target / "cex.vcd"
        if path == target / "cex_tb.v":
            raise ValueError("waveform and replay must have different paths")
        path.parent.mkdir(parents=True, exist_ok=True)
        waveform_model = replace(model, states=[*model.states, *memory_signals(model).values()])
        vcd.write_model_vcd(path, waveform_model, shown, states, outputs)
        result.vcd_path = str(path)
    except Exception as exc:
        result.artifact_warnings.append(f"could not write counterexample VCD: {exc}")

    try:
        rtl_initial = {}
        for sig in initial:
            if sig.has_init or sig.aux:
                continue
            if re.fullmatch(r"(?:[A-Za-z_][\w$]*(?:\[\d+\])?\.)*[A-Za-z_][\w$]*", sig.origin):
                rtl_initial[sig.origin] = (sig.width, sig.init)
            else:
                result.artifact_warnings.append(f"replay cannot seed RTL initial state for {sig.name}")
        if fail_cycle is None:
            result.artifact_warnings.append("the simulated witness did not locate an assertion failure cycle")
        else:
            # Keep the failing edge but do not run the extra BTOR2 bad-state frame.
            rows = rows[:fail_cycle + 1]
        path = target / "cex_tb.v"
        replay = difftest.Replay("cex_replay.vcd", assertion_cycle=fail_cycle, initial=rtl_initial)
        difftest.write_replay(path, model, rows, replay, design, formal=True)
        result.testbench_path = str(path)
    except Exception as exc:
        result.artifact_warnings.append(f"could not write counterexample replay: {exc}")
    return result


def prove(model: Model, workdir=None, timeout: float = 600, check_vacuity: bool = True, *,
          design: Design | None = None, vcd_path: str | Path | None = None) -> ProveResult:
    """Find an invariant for `model`'s assertions and check the certificate with Lean."""
    with tempfile.TemporaryDirectory(prefix="asiclib-inv-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        t0 = time.monotonic()
        res = run_checker(model, work, timeout)
        if res.status == "refuted":
            return _refutation(model, res, work, workdir, timeout, t0, design, vcd_path)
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
        # The worker has already imported the umbrella module. A standalone
        # certificate keeps its explicit MemInvariant import.
        library = "ASIClib" if model.memories else "ASIClib.Invariant"
        bundle = [f"import {library}", "import ASIClib.Audit"] + \
            [l for l in mtext.splitlines() if not l.startswith("import ")] + \
            [l for l in cert.splitlines() if not l.startswith("import ")] + ["", audit_cmd]
        text = "\n".join(l for l in mtext.splitlines() if l.startswith("import ")) + "\n" + "\n".join(bundle) + "\n"
        src = work / "InvCheck.lean"
        src.write_text(text, encoding="utf-8")
        vac_summary = ""
        vac = None
        if check_vacuity:
            with ThreadPoolExecutor(max_workers=2) as pool:
                vacuity = pool.submit(audit.check_non_vacuity, model, work, timeout=min(timeout, 60.0))
                lean = pool.submit(lean_worker.check, src, text, module_name="InvCheck", timeout=3600)
                vac = vacuity.result()
                vac_summary = vac.summary
                if not vac.ok:
                    return ProveResult("vacuous", res.engine, res.invariant, None, time.monotonic() - t0,
                                       vac.summary + ("\n" + vac.log if vac.log else ""), vacuity=vac.summary,
                                       dead_assertions=list(vac.dead_assertions),
                                       unwitnessed_assertions=list(vac.unwitnessed_assertions))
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
                           time.monotonic() - t0, log, axioms=axioms, vacuity=vac_summary,
                           dead_assertions=list(vac.dead_assertions) if vac else [],
                           unwitnessed_assertions=list(vac.unwitnessed_assertions) if vac else [])
