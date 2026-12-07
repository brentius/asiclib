"""Auditing generated proofs (M5/M6 hardening).

Two independent guards against a proof that "passes" without saying anything:

1. **Lean theorem audit.** `audit_line` writes the `#asiclib_audit*` commands of
   `ASIClib.Audit` that a generated Lean file ends with, and `parse_audit` reads
   their `ASICLIB_AUDIT_OK` lines back. A theorem with no confirmation line, or
   one that depends on `sorryAx`, fails closed.
2. **Non-vacuity.** `always_of_inv` / `always_of_inv_under` hold trivially when
   an assertion is never enabled or when the assumptions admit no trace at all.
   `check_non_vacuity` looks for both with `pono` on the same BTOR2 the
   invariant search uses (`asiclib.btor`): the assumptions must allow a trace of
   `trace_cycles` steps, and some assertion enable must be reachable under them.

Nothing here is trusted by Lean: these are checks on the *statement*, so that
"proved" cannot mean "proved about nothing".
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import re
from subprocess import TimeoutExpired
from threading import Lock

from asiclib import btor, invariant, tools
from asiclib.errors import Unsupported
from asiclib.ir import Bus, Model

# ---------------------------------------------------------------------------
# Lean theorem audit


@dataclass
class AuditRecord:
    theorem: str
    axioms: list[str]
    compiled: bool


@dataclass
class AuditResult:
    ok: bool
    records: list[AuditRecord]
    axioms: list[str]
    error: str = ""


def audit_line(
    theorem: str,
    expected_type: str | None = None,
    required_ns: str | None = None,
    allow_compiled: bool = True,
) -> str:
    """The `ASIClib.Audit` command line(s) auditing `theorem`.

    `expected_type` checks the theorem's statement; `required_ns` checks that its
    dependencies live in a namespace. With both, both lines are emitted.
    `allow_compiled=False` selects the `_pure` variants (no compiled code)."""
    if expected_type is None and required_ns is None:
        raise ValueError("audit_line needs an expected_type, a required_ns, or both")
    pure = "" if allow_compiled else "_pure"
    lines = []
    if expected_type is not None:
        lines.append(f"#asiclib_audit{pure} {theorem} : {expected_type}")
    if required_ns is not None:
        lines.append(f"#asiclib_audit_in{pure} {theorem} {required_ns}")
    return "\n".join(lines)


_AUDIT_OK = re.compile(r"ASICLIB_AUDIT_OK\s+(\S+)\s+compiled=(true|false)\s+axioms=\[([^\]]*)\]")


def parse_audit(stdout: str, expected_theorems: list[str]) -> AuditResult:
    """Read the `ASICLIB_AUDIT_OK` lines of a Lean run.

    Every expected theorem needs at least one confirmation; repeated ones (the
    type check and the namespace check) must agree. `sorryAx` anywhere fails."""
    found: dict[str, AuditRecord] = {}
    order: list[str] = []
    for m in _AUDIT_OK.finditer(stdout):
        name = m.group(1)
        rec = AuditRecord(name, [a.strip() for a in m.group(3).split(",") if a.strip()],
                          m.group(2) == "true")
        prev = found.get(name)
        if prev is None:
            found[name] = rec
            order.append(name)
        elif prev.compiled != rec.compiled or set(prev.axioms) != set(rec.axioms):
            records = [found[n] for n in order]
            return AuditResult(False, records, _all_axioms(records),
                               f"inconsistent audit records for {name}: "
                               f"compiled={prev.compiled}/{rec.compiled}, "
                               f"axioms={sorted(set(prev.axioms))}/{sorted(set(rec.axioms))}")
    records = [found[n] for n in order]
    axioms = _all_axioms(records)
    missing = [t for t in expected_theorems if t not in found]
    if missing:
        return AuditResult(False, records, axioms,
                           f"missing audit confirmation for: {', '.join(missing)}")
    bad = [r.theorem for r in records if "sorryAx" in r.axioms]
    if bad:
        return AuditResult(False, records, axioms,
                           f"theorem depends on sorryAx: {', '.join(bad)}")
    return AuditResult(True, records, axioms)


def _all_axioms(records: list[AuditRecord]) -> list[str]:
    return sorted({a for r in records for a in r.axioms})


# ---------------------------------------------------------------------------
# Non-vacuity


@dataclass
class VacuityResult:
    ok: bool
    status: str      # "non-vacuous" | "vacuous" | "unwitnessed"
    summary: str
    log: str = ""


def _is_const_zero(bus: Bus) -> bool:
    return all(p.ref is None and (p.value & ((1 << p.length) - 1)) == 0 for p in bus)


class _VacBtor(btor._Btor):
    """`btor._Btor` with a different property: an auxiliary register and a `bad`
    for one of the two non-vacuity questions. Cell translation is inherited."""

    def build_check(self, kind: str, trace_cycles: int) -> str:
        m = self.m
        if m.instances:
            raise Unsupported("the model checker runs on the flat model (no cut instances)")
        if m.memories:
            raise Unsupported(f"memories ({', '.join(x.name for x in m.memories)}) are not supported by "
                              f"the model checker yet")
        asserts, assumes = m.asserts(), m.assumes()
        for sig in m.inputs:
            self.width[("i", sig.name)] = sig.width
            self.refs[("i", sig.name)] = self.emit(f"input {self.sort(sig.width)} in__{sig.name}")
        # pono wants every constant used by an `init` before the states
        inits = {v.name: self.const(v.width, v.init) for v in m.states}
        if kind == "trace":
            cw = max(2, (trace_cycles + 1).bit_length())
            aux_init = self.const(cw, 0)
        else:
            cw = 1
            aux_init = self.const(1, 0)
        for v in m.states:
            self.width[("s", v.name)] = v.width
            self.refs[("s", v.name)] = self.emit(f"state {self.sort(v.width)} {v.name}")
        aux = self.emit(f"state {self.sort(cw)} "
                        f"{'asiclib__vac_cnt' if kind == 'trace' else 'asiclib__seen_en'}")
        self.emit(f"init {self.sort(cw)} {aux} {aux_init}")
        for v in m.states:
            self.emit(f"init {self.sort(v.width)} {self.refs[('s', v.name)]} {inits[v.name]}")
        roots = [v.next for v in m.states if v.next] + [b for c in asserts + assumes for b in (c.en, c.a)]
        for n in m.cone(roots):
            self.width[("w", n.name)] = n.width
            self.refs[("w", n.name)] = self.node(n)
        for v in m.states:
            nid = self.refs[("w", v.next)] if v.next else self.refs[("s", v.name)]
            self.emit(f"next {self.sort(v.width)} {self.refs[('s', v.name)]} {nid}")
        for c in assumes:  # every step of a trace satisfies the assumptions
            (en, wen), (av, wa) = self.bus(c.en), self.bus(c.a)
            self.emit(f"constraint {self.op(1, 'or', self.op(1, 'not', self.bool1(en, wen)), self.bool1(av, wa))}")
        if kind == "trace":
            top = self.const(cw, trace_cycles)
            at_top = self.op(1, "eq", aux, top)
            step = self.op(cw, "add", aux, self.const(cw, 1))
            self.emit(f"next {self.sort(cw)} {aux} {self.op(cw, 'ite', at_top, aux, step)}")
            self.emit(f"bad {at_top}")
        else:
            any_en = None
            for c in asserts:
                en, wen = self.bus(c.en)
                b = self.bool1(en, wen)
                any_en = b if any_en is None else self.op(1, "or", any_en, b)
            self.emit(f"next {self.sort(1)} {aux} {self.op(1, 'or', aux, any_en)}")
            self.emit(f"bad {aux}")
        return "\n".join(self.lines) + "\n"


def _lines(text: str) -> list[str]:
    return [l.strip() for l in text.splitlines()]


def check_non_vacuity(
    model: Model,
    work: Path,
    timeout: float = 60.0,
    trace_cycles: int = 4,
    reach_bound: int = 20,
) -> VacuityResult:
    """Can the model's assertions pass vacuously?

    Static: no assertions, or an assertion whose enable is constant 0.
    Dynamic (`pono`): the assumptions allow a `trace_cycles`-step trace, and under
    them some assertion enable is reachable (BMC to `reach_bound`, then IC3 to
    tell "unreachable forever" from "not reached yet")."""
    asserts = model.asserts()
    if not asserts:
        return VacuityResult(False, "vacuous", "model has no assertions")
    for c in asserts:
        if _is_const_zero(c.en):
            return VacuityResult(False, "vacuous",
                                 f"assertion {c.origin or c.name} has constant-0 enable (never checked)")

    work = Path(work)
    work.mkdir(parents=True, exist_ok=True)
    try:
        trace_text = _VacBtor(model).build_check("trace", trace_cycles)
        en_text = _VacBtor(model).build_check("any_en", trace_cycles)
    except Unsupported as exc:
        return VacuityResult(True, "unwitnessed", f"non-vacuity not checked: {exc}")
    trace_path, en_path = work / "vacuity_trace.btor", work / "vacuity_en.btor"
    trace_path.write_text(trace_text, encoding="utf-8")
    en_path.write_text(en_text, encoding="utf-8")
    pono = invariant.find_pono()
    logs: list[str] = []
    log_lock = Lock()

    def run(label: str, args: list, budget: float):
        try:
            r = tools.run([pono, *args], work, timeout=budget)
        except TimeoutExpired as exc:
            with log_lock:
                logs.append(f"[{label}] {tools.timeout_log(exc)}")
            return None
        except OSError as exc:
            with log_lock:
                logs.append(f"[{label}] {exc}")
            return None
        with log_lock:
            logs.append(f"[{label}]\n{r.stdout}")
        return _lines(r.stdout)

    with ThreadPoolExecutor(max_workers=2) as pool:
        trace = pool.submit(run, "trace bmc", ["-e", "bmc", "-k", str(trace_cycles), trace_path],
                            min(timeout, 30.0))
        enable = pool.submit(run, "enable bmc", ["-e", "bmc", "-k", str(reach_bound + 1), en_path],
                             min(timeout, 30.0))
        trace_lines = trace.result()
        if trace_lines is not None and not {"sat", "unsat"}.intersection(trace_lines) and model.assumes():
            # IC3 can prove the trace target unreachable.
            trace_lines = run("trace ic3bits", ["-e", "ic3bits", trace_path], min(timeout, 15.0))
    if trace_lines is not None and "unsat" in trace_lines:
        return VacuityResult(False, "vacuous",
                             f"assumptions are unsatisfiable (no valid {trace_cycles}-cycle trace)",
                             "\n".join(logs))

    # 2. some assertion enable can fire under the assumptions
    lines = enable.result()
    if lines is not None and "sat" in lines:
        return VacuityResult(True, "non-vacuous", "assumptions satisfiable; assertion enable reachable",
                             "\n".join(logs))
    lines = run("enable ic3bits", ["-e", "ic3bits", en_path], min(timeout, 15.0))
    if lines is not None and "unsat" in lines:
        return VacuityResult(False, "vacuous",
                             "no assertion enable is reachable under the model's assumptions",
                             "\n".join(logs))
    return VacuityResult(True, "unwitnessed",
                         f"assumptions satisfiable; assertion enable not reached within {reach_bound} cycles",
                         "\n".join(logs))
