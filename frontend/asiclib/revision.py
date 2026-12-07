"""Tier-0 equivalence of two revisions or views of a design (M7): revision A
equals revision B, with no spec.

Two `design.toml`s with the same ports (two commits of the RTL, or one RTL
under two configurations such as its synthesis and simulation views) are
each built into a flat model. Their registers are matched by name, with
Yosys's auto-numbering normalised away, and with equal widths; memories by
name, size, width and contents. `abs` maps a state of A to one of B, and the
equivalence is proved register by register as in M3/M5 (`emit_map_equiv`):
`a_eq_b` from the two `init`s, and `a_eq_b_from` from any start state.
Registers of A with no counterpart in B are dropped (dead in B); a register
of B with no counterpart in A is an error.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
import re
import tempfile
import time

from asiclib import audit, emit_lean, parallel_proof
from asiclib.config import Design
from asiclib.cuts import Generated, ProofResult, _map_equiv_parts, add_audit, bundle, check_io
from asiclib.errors import ASIClibError
from asiclib.ir import Model, build
from asiclib.yosys import elaborate


def _key(origin: str) -> str:
    """A register or memory name with Yosys's auto-numbering removed."""
    text = origin.replace("$flatten\\", "")
    text = re.sub(r"(^|\.)\\", r"\1", text)
    text = re.sub(r"\$(\d+)", "$#", text)            # $procdff$123, do_switch$9006
    return re.sub(r"\.cc:\d+:", ".cc:#:", text)       # $auto$proc_rom.cc:155:...


@dataclass
class RegMatch:
    field: str   # B's State field
    path: str
    expr: str    # its value from A's state `s`
    kind: str


def match(a: Model, b: Model) -> list[RegMatch]:
    anames, bnames = emit_lean.state_names(a), emit_lean.state_names(b)
    apaths, bpaths = emit_lean.field_paths(anames), emit_lean.field_paths(bnames)
    akeys: dict[str, tuple[str, object]] = {}
    for v in a.states:
        akeys.setdefault(_key(v.origin) + f"/{v.width}", ("reg", v))
    for m in a.memories:
        akeys.setdefault(_key(m.origin) + f"/mem{m.size}x{m.width}", ("mem", m))
    out, used = [], set()
    for v in b.states:
        k = _key(v.origin) + f"/{v.width}"
        hit = akeys.get(k)
        if hit is None or k in used:
            raise ASIClibError(f"register {v.origin} ({v.width} bits) of B has no counterpart in A")
        used.add(k)
        out.append(RegMatch(v.name, bpaths[v.name],
                            f"s.{apaths[hit[1].name]}", "reg"))
    for m in b.memories:
        k = _key(m.origin) + f"/mem{m.size}x{m.width}"
        hit = akeys.get(k)
        if hit is None or k in used or hit[1].init != m.init:
            raise ASIClibError(f"memory {m.origin} of B has no counterpart in A (name, shape and contents)")
        used.add(k)
        out.append(RegMatch(m.name, bpaths[m.name],
                            f"s.{apaths[hit[1].name]}", "mem"))
    order = {n: k for k, n in enumerate(bnames)}
    return sorted(out, key=lambda r: order[r.field])


def init_matches(a: Model, b: Model, matches: list[RegMatch]) -> bool:
    apaths = emit_lean.field_paths(emit_lean.state_names(a))
    ainit = {f"s.{apaths[v.name]}": v.init for v in a.states}
    binit = {v.name: v.init for v in b.states}
    return all(ainit.get(r.expr) == binit[r.field] for r in matches if r.kind == "reg")


def build_pair(da: Design, db: Design, workdir=None) -> tuple[Model, Model]:
    if da.clock_relations or db.clock_relations:
        raise ASIClibError("clock ratios ([clock] related) are not supported in revision equivalence yet")
    with ThreadPoolExecutor(max_workers=2) as pool:
        net_a = pool.submit(elaborate, replace(da, cuts=[]), Path(workdir) / "a" if workdir else None)
        net_b = pool.submit(elaborate, replace(db, cuts=[]), Path(workdir) / "b" if workdir else None)
        net_a, net_b = net_a.result(), net_b.result()
    a = build(net_a, da)
    b = build(net_b, db, a.name)
    check_io(a, b)
    return a, b


def generate(a: Model, b: Model, ans: str, amod: str | None = None, bmod: str | None = None,
             label_a: str = "A", label_b: str = "B") -> Generated:
    bns, ens = f"{ans}.RevB", f"{ans}.RevEq"
    matches = match(a, b)
    atext, adefs = emit_lean.emit_full(a, ans)
    btext, bdefs = emit_lean.emit_full(b, bns, io_alias=ans, imports=(amod,) if amod else ())
    parts = _map_equiv_parts(
        b, bns, a, ans, [(r.field, r.path, r.expr, r.kind) for r in matches], bdefs, adefs,
        tuple(x for x in (amod, bmod) if x), ens,
        f"{label_a} equals {label_b} ({len(matches)} registers and memories matched by name)",
        ("a_eq_b", "b_eq_a"),
        f"The state of {label_b} for a state of {label_a}: each register by name.",
        f"**{label_a} equals {label_b}**: equal outputs under every stimulus.",
        init_ok=init_matches(a, b, matches), ons=ans)
    return Generated(a, b, atext, btext, parts.single_file(), parts)


def prove(da: Design, db: Design, workdir=None, label_a: str = "A", label_b: str = "B",
          timeout: float = 7200) -> ProofResult:
    from asiclib import lean_worker
    a, b = build_pair(da, db, workdir)
    matches = match(a, b)
    ans = f"RevCheck.{a.name}"
    bns, ens = f"{ans}.RevB", f"{ans}.RevEq"
    g = generate(a, b, ans, label_a=label_a, label_b=label_b)
    checks = [(f"{ens}.a_eq_b_from",
               f"∀ (c0 : {ans}.State), ASIClib.BoundedRefines {ans}.machine c0 {bns}.machine ({ens}.abs c0) ASIClib.noPrem")]
    if init_matches(a, b, matches):
        checks += [
            (f"{ens}.a_eq_b",
             f"ASIClib.BoundedRefines {ans}.machine {ans}.init {bns}.machine {bns}.init ASIClib.noPrem"),
            (f"{ens}.b_eq_a",
             f"ASIClib.BoundedRefines {bns}.machine {bns}.init {ans}.machine {ans}.init ASIClib.noPrem"),
        ]
    audit_lines = [audit.audit_line(thm, expected_type=ty) for thm, ty in checks]
    with tempfile.TemporaryDirectory(prefix="asiclib-rev-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        sharded = g.sharded("RevCheck")
        if sharded is not None:
            base, shards, final = sharded
            ok, dt, log = parallel_proof.run_sharded_lean(
                "RevCheck", base, shards, add_audit(final, audit_lines), work, timeout=timeout)
        else:
            src = work / "RevCheck.lean"
            text = add_audit(bundle(g), audit_lines)
            src.write_text(text, encoding="utf-8")
            t0 = time.monotonic()
            ok, log = lean_worker.check(src, text, module_name="RevCheck", warning_as_error=True,
                                        timeout=timeout, raise_on_timeout=True)
            dt = time.monotonic() - t0
    axioms: list[str] = []
    if ok:
        ar = audit.parse_audit(log, [thm for thm, _ in checks])
        if not ar.ok:
            ok = False
            log = f"{ar.error}\n{log}"
        axioms = ar.axioms
    return ProofResult(ok, len(matches), len(a.outputs), dt, log, "a_eq_b",
                       "registers and memories", axioms=axioms)
