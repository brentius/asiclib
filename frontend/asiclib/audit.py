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
   `trace_cycles` steps, and every assertion enable must be reachable under them.

Nothing here is trusted by Lean: these are checks on the *statement*, so that
"proved" cannot mean "proved about nothing".
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
import re
from subprocess import TimeoutExpired

from asiclib import btor, invariant, tools
from asiclib.errors import Unsupported
from asiclib.ir import Bus, Model, Piece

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
    dead_assertions: list[str] = field(default_factory=list)
    unwitnessed_assertions: list[str] = field(default_factory=list)


def _is_const_zero(bus: Bus) -> bool:
    return all(p.ref is None and (p.value & ((1 << p.length) - 1)) == 0 for p in bus)


class _VacBtor(btor._Btor):
    """`btor._Btor` with a different property: an auxiliary register and a `bad`
    for one of the two non-vacuity questions. Cell translation is inherited."""

    def build_check(self, trace_cycles: int, enable: tuple[Piece, ...] | None = None) -> str:
        m = self.m
        if m.instances:
            raise Unsupported("the model checker runs on the flat model (no cut instances)")
        if m.memories:
            raise Unsupported(f"memories ({', '.join(x.name for x in m.memories)}) are not supported by "
                              f"the model checker yet")
        assumes = m.assumes()
        for sig in m.inputs:
            self.width[("i", sig.name)] = sig.width
            self.refs[("i", sig.name)] = self.emit(f"input {self.sort(sig.width)} in__{sig.name}")
        # pono wants every constant used by an `init` before the states
        inits = {v.name: self.const(v.width, v.init) for v in m.states}
        cw = max(2, (trace_cycles + 1).bit_length()) if enable is None else 1
        aux_init = self.const(cw, 0)
        for v in m.states:
            self.width[("s", v.name)] = v.width
            self.refs[("s", v.name)] = self.emit(f"state {self.sort(v.width)} {v.name}")
        aux = self.emit(f"state {self.sort(cw)} "
                        f"{'asiclib__vac_cnt' if enable is None else 'asiclib__seen_en'}")
        self.emit(f"init {self.sort(cw)} {aux} {aux_init}")
        for v in m.states:
            self.emit(f"init {self.sort(v.width)} {self.refs[('s', v.name)]} {inits[v.name]}")
        roots = [v.next for v in m.states if v.next] + [b for c in assumes for b in (c.en, c.a)]
        if enable is not None:
            roots.append(list(enable))
        for n in m.cone(roots):
            self.width[("w", n.name)] = n.width
            self.refs[("w", n.name)] = self.node(n)
        for v in m.states:
            nid = self.refs[("w", v.next)] if v.next else self.refs[("s", v.name)]
            self.emit(f"next {self.sort(v.width)} {self.refs[('s', v.name)]} {nid}")
        for c in assumes:  # every step of a trace satisfies the assumptions
            (en, wen), (av, wa) = self.bus(c.en), self.bus(c.a)
            self.emit(f"constraint {self.op(1, 'or', self.op(1, 'not', self.bool1(en, wen)), self.bool1(av, wa))}")
        if enable is None:
            top = self.const(cw, trace_cycles)
            at_top = self.op(1, "eq", aux, top)
            step = self.op(cw, "add", aux, self.const(cw, 1))
            self.emit(f"next {self.sort(cw)} {aux} {self.op(cw, 'ite', at_top, aux, step)}")
            self.emit(f"bad {at_top}")
        else:
            en = self.bool1(*self.bus(list(enable)))
            self.emit(f"next {self.sort(1)} {aux} {self.op(1, 'or', aux, en)}")
            self.emit(f"bad {aux}")
        return "\n".join(self.lines) + "\n"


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
    them every assertion enable is reachable (BMC to `reach_bound`, then IC3
    for enables without a witness). Assertions can share an enable check."""
    asserts = model.asserts()
    if not asserts:
        return VacuityResult(False, "vacuous", "model has no assertions")
    dead = [c.origin or c.name for c in asserts if _is_const_zero(c.en)]
    if dead:
        return VacuityResult(False, "vacuous",
                             f"constant-0 assertion enables: {', '.join(dead)}",
                             dead_assertions=dead)

    labels = [(tuple(c.en), c.origin or c.name) for c in asserts]
    groups: dict[tuple[Piece, ...], list[str]] = {}
    for enable, name in labels:
        groups.setdefault(enable, []).append(name)

    work = Path(work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    trace_path = work / "vacuity_trace.btor"
    try:
        trace_path.write_text(_VacBtor(model).build_check(trace_cycles), encoding="utf-8")
    except Unsupported as exc:
        unwitnessed = [name for _, name in labels]
        return VacuityResult(True, "unwitnessed",
                             f"non-vacuity could not be checked ({exc}): {', '.join(unwitnessed)}",
                             unwitnessed_assertions=unwitnessed)
    pono = invariant.find_pono()

    def run(path: Path, label: str, bound: int | None = None) -> tuple[str, str]:
        if bound is None:
            engine, args, budget = "ic3bits", ["-k", str(invariant.IC3_FRAMES)], min(timeout, 15.0)
        else:
            engine, args, budget = "bmc", ["-k", str(bound)], min(timeout, 30.0)
        heading = f"[{label} {engine}]"
        try:
            result = tools.run([pono, "-e", engine, *args, path], work, timeout=budget)
        except TimeoutExpired as exc:
            return "unknown", f"{heading} {tools.timeout_log(exc)}"
        except OSError as exc:
            return "unknown", f"{heading} {exc}"
        status = next((line.strip() for line in result.stdout.splitlines()
                       if line.strip() in {"sat", "unsat"}), "unknown")
        return status, f"{heading}\n{result.stdout}"

    def check_trace() -> tuple[str, str]:
        status, log = run(trace_path, "trace", trace_cycles)
        if status == "unknown" and model.assumes():
            status, ic3_log = run(trace_path, "trace")
            log += "\n" + ic3_log
        return status, log

    def check_enable(group: tuple[int, tuple[Piece, ...]]) -> tuple[str, str]:
        index, enable = group
        path = work / f"vacuity_en_{index}.btor"
        label = f"enable {index} ({', '.join(groups[enable])})"
        try:
            path.write_text(_VacBtor(model).build_check(trace_cycles, enable), encoding="utf-8")
        except Unsupported as exc:
            return "unknown", f"[{label}] {exc}"
        status, log = run(path, label, reach_bound + 1)
        if status != "sat":
            status, ic3_log = run(path, label)
            log += "\n" + ic3_log
        return status, log

    with ThreadPoolExecutor(max_workers=min(4, 1 + len(groups))) as pool:
        trace = pool.submit(check_trace)
        statuses, enable_logs = zip(*pool.map(check_enable, enumerate(groups, start=1)))
        trace_status, trace_log = trace.result()

    by_enable = dict(zip(groups, statuses))
    dead = [name for enable, name in labels if by_enable[enable] == "unsat"]
    unwitnessed = [name for enable, name in labels if by_enable[enable] == "unknown"]
    log = "\n".join((trace_log, *enable_logs))

    reasons = []
    if trace_status == "unsat":
        reasons.append(f"assumptions are unsatisfiable (no valid {trace_cycles}-cycle trace)")
    if dead:
        reasons.append(f"unreachable assertion enables under the model's assumptions: {', '.join(dead)}")
    if reasons:
        return VacuityResult(False, "vacuous", "; ".join(reasons), log,
                             dead_assertions=dead, unwitnessed_assertions=unwitnessed)

    trace_summary = ("assumptions satisfiable" if trace_status == "sat"
                     else f"no {trace_cycles}-cycle trace was witnessed")
    if unwitnessed:
        return VacuityResult(True, "unwitnessed",
                             f"{trace_summary}; unwitnessed assertion enables: {', '.join(unwitnessed)}",
                             log, unwitnessed_assertions=unwitnessed)
    return VacuityResult(True, "non-vacuous", f"{trace_summary}; all assertion enables reachable", log)
