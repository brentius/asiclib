"""Tier-0 equivalence (M5): the RTL model equals the model of its gate-level
netlist.

The netlist is read with the Liberty cells' own meaning (`read_liberty`
behavioural modules: each `function` and `ff` group), flattened, and its
gates coarsened into 1-bit cells (`netlist.coarsen`), so it becomes an
ordinary generated model `Gen.<M>.Netlist` sharing the RTL's `Input` and
`Output`.

Each flop of the netlist is matched to one bit of an RTL register by name.
The names on the flop's output net, or on a net that a chain of inverters or
buffers drives from it, are compared with the RTL nets that carry the
register's bits. An odd number of inverters means synthesis stored the bit
inverted (common for flops that only clear, or only have a `QN` pin). The
state map `abs` then reads `~~~bit`. Matching fails closed: a flop with no
RTL counterpart is an error naming it.

A flop may also hold a *function* of RTL state: synthesis can slide a register
through combinational logic (LibreLane retimes registers across ROM lookups).
If no register bit matches, the same names and the flop's instance name are
looked up against every RTL net bit (`Model.bit_refs`). A candidate must be
input-free (its cone reads no input), and its value over the same random run
must agree (or agree inverted). `generate` then emits that net as a `def` from
the RTL state (`emit_lean.probe_def`) and `abs` reads it; the step lemma is
proved by the same `model_reduce`/`cone_eq` path.

`rtl_eq_netlist_from c0` holds for every RTL start state: started in `abs c0`,
the netlist has the RTL's outputs under every stimulus. When the power-on
states correspond (no inverted flop with a 0 reset-free init, and each
expression at the RTL init equals its flop's init), the file also proves
`rtl_eq_netlist` from the two `init`s.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, replace
from pathlib import Path
import re
import tempfile
import time

from asiclib import emit_lean
from asiclib.config import Design
from asiclib.cuts import Generated, ProofResult, bundle, check_io, emit_map_equiv
from asiclib.errors import ASIClibError
from asiclib.ir import Model, Ref, build
from asiclib.netlist import Netlist
from asiclib.yosys import elaborate, elaborate_netlist

_ANON = re.compile(r"^_\d+_$")


@dataclass
class FlopMatch:
    field: str      # the netlist State field
    path: str
    reg: str        # the RTL register, or the RTL net (expression match)
    bit: int
    inverted: bool
    via: str        # the net name that matched
    net: tuple[str, str, int] | None = None  # an RTL wire bit: (space, name, bit)
    defname: str | None = None               # the Lean def computing `net` from the RTL state
    init: int | None = None                  # `net`'s value at the RTL init (before inversion)


def _names(net: Netlist) -> dict[int, list[tuple[str, int]]]:
    """Net bit -> the public names carrying it, as (name, index)."""
    out: dict[int, list[tuple[str, int]]] = defaultdict(list)
    for name, bits in net.top_module.netnames.items():
        if name.startswith("$") or _ANON.match(name):
            continue
        for k, b in enumerate(bits):
            if isinstance(b, int):
                out[b].append((name, k))
    return out


def _name_forms(name: str, idx: int):
    """(name, bit) and the forms a netlist writer gives a bit of it: a 1-bit net
    `grp[3][0]` is bit 0 of `grp[3]` (and of `grp`'s element 3, which the RTL
    names `grp[3]` when the array became registers)."""
    yield name, idx
    m = re.fullmatch(r"(.*)\[(\d+)\]", name)
    if m and idx == 0:
        yield from _name_forms(m.group(1), int(m.group(2)))


def _scope_forms(name: str, idx: int):
    """`_name_forms`, and the same for the name without a flattened scope prefix
    (`g_grp[3].grp[3]` -> `grp[3]`)."""
    yield from _name_forms(name, idx)
    short = name.rsplit(".", 1)[-1]
    if short != name:
        yield from _name_forms(short, idx)


def _fanout(gate_net: Netlist) -> dict[int, list[tuple[int, bool]]]:
    """Inverters and buffers by input bit (the netlist is coarsened by now)."""
    fanout: dict[int, list[tuple[int, bool]]] = defaultdict(list)
    for c in gate_net.top_module.cells.values():
        if c.type in ("$not", "$pos") and len(c.connections.get("A", ())) == 1:
            a, y = c.connections["A"][0], c.connections["Y"][0]
            if isinstance(a, int) and isinstance(y, int):
                fanout[a].append((y, c.type == "$not"))
    return fanout


def _reached(fanout: dict[int, list[tuple[int, bool]]], start: int) -> list[tuple[int, bool]]:
    """`start` and every net a chain of inverters/buffers drives from it, as
    (bit, inverted). Breadth first, so the name on the flop itself comes first."""
    seen, queue, out = {start}, [(start, False)], []
    while queue:
        bit, inv = queue.pop(0)
        out.append((bit, inv))
        for y, neg in fanout.get(bit, []):
            if y not in seen:
                seen.add(y)
                queue.append((y, inv != neg))
    return out


def _input_dependent(model: Model, ref: tuple[str, str, int]) -> bool:
    """Whether the value behind `ref` depends on an input (`i` refs)."""
    if ref[0] == "i":
        return True
    if ref[0] != "w":
        return False
    for n in model.cone([ref[1]]):
        for a in n.args:
            if isinstance(a, list):
                if any(p.ref is not None and p.ref.space == "i" for p in a):
                    return True
            elif isinstance(a, Ref) and a.space == "i":
                return True
    return False


def _net_candidates(model: Model, gnames: dict, rtl_key_bit: dict,
                    reached: list[tuple[int, bool]], hint: str | None
                    ) -> list[tuple[tuple[str, str, int], bool, str]]:
    """(RTL net bit, inverted, the net name) for names the flop carries, or for
    its instance-name hint. Only nets that are the state or an input-free wire
    are kept: `abs` is a function of the RTL state, with no inputs."""
    out: list[tuple[tuple[str, str, int], bool, str]] = []

    def add(key: tuple[str, int], via: str, inv: bool) -> None:
        bit = rtl_key_bit.get(key)
        if bit is None:
            return
        ref = model.bit_refs.get(bit)
        if ref is None or ref[0] not in ("s", "w") or _input_dependent(model, ref):
            return
        if all(c[0] != ref or c[1] != inv for c in out):
            out.append((ref, inv, via))

    if hint:
        for key in _scope_forms(hint, 0):
            add(key, hint, False)
    for bit, inv in reached:
        for name, idx in gnames.get(bit, []):
            for key in _scope_forms(name, idx):
                add(key, f"{name}[{idx}]", inv)
    return out


def match_flops(rtl: Model, rtl_net: Netlist, gate: Model, gate_net: Netlist,
                design: Design | None = None, workdir=None) -> list[FlopMatch]:
    rtl_names = _names(rtl_net)
    where: dict[tuple[str, int], tuple[str, int]] = {}
    rtl_key_bit: dict[tuple[str, int], int] = {}
    for bit, pairs in rtl_names.items():
        for name, idx in pairs:
            rtl_key_bit.setdefault((name, idx), bit)
    for v in rtl.states:
        for k, b in enumerate(v.q_bits):
            for name, idx in rtl_names.get(b, []):
                where.setdefault((name, idx), (v.name, k))
    gnames = _names(gate_net)
    fanout = _fanout(gate_net)
    names = emit_lean.state_names(gate)
    out, missing = [], []
    for v in gate.states:
        if v.width != 1 or len(v.q_bits) != 1:
            raise ASIClibError(f"netlist register {v.name} is {v.width} bits wide; expected 1-bit flops")
        seen, queue, found = {v.q_bits[0]}, [(v.q_bits[0], False)], None
        while queue and found is None:
            bit, inv = queue.pop(0)
            for name, idx in gnames.get(bit, []):
                for key in _name_forms(name, idx):
                    if key in where:
                        found = (where[key], inv, f"{name}[{idx}]")
                        break
                if found:
                    break
            for y, neg in fanout.get(bit, []):
                if y not in seen:
                    seen.add(y)
                    queue.append((y, inv != neg))
        if found is None:
            missing.append(v)
            continue
        (reg, bit), inv, via = found
        out.append(FlopMatch(v.name, emit_lean.field_path(names, v.name, str), reg, bit, inv, via))
    if missing:
        if design is None:
            v = missing[0]
            seen = sorted({n for b, _ in _reached(fanout, v.q_bits[0]) for n, _ in gnames.get(b, [])})[:8]
            raise ASIClibError(f"netlist flop {v.cell} ({v.name}) matches no RTL register bit by name "
                               f"(names seen: {seen})")
        # the register's name is often on the flop instance only (`u.r[3]$_DFF_P_`)
        hints, net_hints = {}, {}
        for v in missing:
            m = re.match(r"(?:\$flatten\\)?(.+?)\$_[A-Z]+_[A-Z0-9]*_", v.cell)
            if m:
                for key in _name_forms(m.group(1), 0):
                    if key in where:
                        hints[v.name] = where[key]
                        break
                else:
                    net_hints[v.name] = m.group(1)
        out += _match_by_trace(rtl, gate, rtl_key_bit, gnames, fanout, missing, out, design, workdir,
                               hints, net_hints)
    order = {v.name: k for k, v in enumerate(gate.states)}
    return sorted(out, key=lambda m: order[m.field])  # `State` field order, for the ext lemmas


def _match_by_trace(rtl: Model, gate: Model, rtl_key_bit: dict, gnames: dict, fanout: dict, flops,
                    named: list[FlopMatch], design: Design, workdir, hints: dict | None = None,
                    net_hints: dict | None = None) -> list[FlopMatch]:
    """Flops whose true value has no register name (synthesis stored it inverted
    and dropped the inverter, or slid a register through a lookup): match each
    to an RTL register bit, or its complement, or to an input-free RTL wire bit
    (a function of RTL state), with the same value on every cycle of a random
    run with resets. A flop whose instance names its register (`hints`) is
    checked against that bit only, which settles its polarity. This only
    proposes the map; the proof checks it."""
    hints = hints or {}
    net_hints = net_hints or {}
    from asiclib import difftest
    reached = {v.name: _reached(fanout, v.q_bits[0]) for v in flops}
    cands = {v.name: _net_candidates(rtl, gnames, rtl_key_bit, reached[v.name], net_hints.get(v.name))
             for v in flops}
    # one probe per distinct wire bit, printed in the same Lean run as the state
    probe_of: dict[tuple[str, int], str] = {}
    for v in flops:
        for ref, _, _ in cands[v.name]:
            if ref[0] == "w" and (ref[1], ref[2]) not in probe_of:
                probe_of[(ref[1], ref[2])] = f"net_{len(probe_of)}"
    probes = {p: (Ref("w", name), bit) for (name, bit), p in probe_of.items()}
    with tempfile.TemporaryDirectory(prefix="asiclib-sig-") as tmp:
        work = Path(workdir).resolve() / "signatures" if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        rows = difftest.stimulus(rtl, SIG_CYCLES, 1, design.reset, design.reset_active_low)
        rt, values = difftest.state_probe_trace(rtl, rows, work, probes)
        gt = difftest.state_trace(gate, rows, work)
    skip = 3  # power-on states differ (inverted flops); compare after the first reset
    sig = {}
    for v in rtl.states:
        for k in range(v.width):
            sig.setdefault("".join(row[v.name][v.width - 1 - k] for row in rt[skip:]), []).append((v.name, k))
    state_var = {v.name: v for v in rtl.states}
    taken = {(m.reg, m.bit) for m in named if m.net is None}
    names = emit_lean.state_names(gate)
    out = []
    for v in flops:
        mine = "".join(row[v.name] for row in gt[skip:])
        flip = mine.translate(str.maketrans("01", "10"))
        cands_reg = [(r, False) for r in sig.get(mine, [])] + [(r, True) for r in sig.get(flip, [])]
        if v.name in hints:
            hinted = [c for c in cands_reg if c[0] == hints[v.name]]
            if not hinted:
                reg, bit = hints[v.name]
                raise ASIClibError(f"netlist flop {v.cell} ({v.name}) is named after RTL register "
                                   f"{reg} bit {bit}, but its values over {SIG_CYCLES} random cycles "
                                   f"are neither that bit's nor its complement's")
            cands_reg = hinted
        nets = []
        for ref, inv, via in cands[v.name]:
            vals = ([row[ref[1]][state_var[ref[1]].width - 1 - ref[2]] for row in rt]
                    if ref[0] == "s" else values[probe_of[(ref[1], ref[2])]])
            if "".join(vals[skip:]) == (flip if inv else mine):
                nets.append((ref, inv, via, int(vals[0])))
        if not cands_reg and not nets:
            if v.name in hints:
                reg, bit = hints[v.name]
                raise ASIClibError(f"netlist flop {v.cell} ({v.name}) is named after RTL register "
                                   f"{reg} bit {bit}, but its values over {SIG_CYCLES} random cycles "
                                   f"are neither that bit's nor its complement's")
            seen = sorted({n for b, _ in reached[v.name] for n, _ in gnames.get(b, [])})[:8]
            raise ASIClibError(f"netlist flop {v.cell} ({v.name}) matches no RTL register bit by name, "
                               f"nor by its values over {SIG_CYCLES} random cycles"
                               + (f", nor an input-free RTL net of that name (names seen: {seen})"
                                  if not cands[v.name] else ""))
        if cands_reg:
            cands_reg.sort(key=lambda c: (c[0] in taken, c[1]))  # prefer bits not yet matched, then plain
            (reg, bit), inv = cands_reg[0]
            taken.add((reg, bit))
            out.append(FlopMatch(v.name, emit_lean.field_path(names, v.name, str), reg, bit, inv,
                                 f"values over {SIG_CYCLES} cycles"))
            continue
        ref, inv, via, init = nets[0]
        if ref[0] == "s":  # a state bit reached by a name form the register search missed
            var = state_var[ref[1]]
            out.append(FlopMatch(v.name, emit_lean.field_path(names, v.name, str), var.name, ref[2], inv,
                                 via, net=ref, init=(var.init >> ref[2]) & 1))
        else:
            out.append(FlopMatch(v.name, emit_lean.field_path(names, v.name, str), ref[1], ref[2], inv,
                                 via, net=ref, defname=probe_of[(ref[1], ref[2])], init=init))
    return out


SIG_CYCLES = 400


def _expr(rtl: Model, m: FlopMatch) -> str:
    if m.defname:
        base = f"({m.defname} s)"
        return f"(~~~{base})" if m.inverted else base
    names = emit_lean.state_names(rtl)
    width = next(v.width for v in rtl.states if v.name == m.reg)
    base = f"s.{emit_lean.field_path(names, m.reg, str)}"
    if width != 1 or m.bit != 0:
        base = f"(BitVec.extractLsb' {m.bit} 1 {base})"
    return f"(~~~{base})" if m.inverted else base


def init_matches(rtl: Model, gate: Model, matches: list[FlopMatch]) -> bool:
    init = {v.name: v.init for v in rtl.states}
    ginit = {v.name: v.init for v in gate.states}

    def value(m: FlopMatch) -> int:
        # an expression match carries its value on the RTL init (from the
        # value trace); a register bit reads it from the register's init
        return m.init if m.init is not None else (init[m.reg] >> m.bit) & 1

    return all(value(m) ^ int(m.inverted) == ginit[m.field] for m in matches)


def build_pair(design: Design, name: str | None = None, workdir=None):
    # memory read registers stay flip-flops, as in a netlist whose ROMs became logic
    rtl_net = elaborate(replace(design, cuts=[]), workdir, read_dff=False)
    rtl = build(rtl_net, design, name)
    gate_net = elaborate_netlist(design, workdir)
    gate = build(gate_net, design, rtl.name)
    if gate.memories:
        raise ASIClibError("the netlist has memories; macros must be declared as blackboxes")
    check_io(rtl, gate)
    return rtl, rtl_net, gate, gate_net


def generate(rtl: Model, rtl_net: Netlist, gate: Model, gate_net: Netlist, rns: str,
             manifest_name: str = "", rmod: str | None = None, gmod: str | None = None,
             matches: list[FlopMatch] | None = None) -> Generated:
    """The RTL model, the netlist model and the equivalence (`rtl_eq_netlist`)."""
    gns, ens = f"{rns}.Netlist", f"{rns}.NetlistEq"
    if matches is None:
        matches = match_flops(rtl, rtl_net, gate, gate_net)
    rtext, rdefs = emit_lean.emit_full(rtl, rns, manifest_name)
    gtext, gdefs = emit_lean.emit_full(gate, gns, manifest_name, io_alias=rns,
                                       imports=(rmod,) if rmod else ())
    # a flop holding a function of RTL state: one def per net bit, in the proof's namespace
    prelude: list[str] = []
    unfold: list[str] = []
    seen: set[str] = set()
    for m in matches:
        if not m.defname or m.net is None or m.defname in seen:
            continue
        seen.add(m.defname)
        lines, defs = emit_lean.probe_def(rtl, m.defname, Ref(m.net[0], m.net[1]), m.net[2],
                                          state_ty=f"{rns}.State")
        prelude += lines
        unfold += [f"{ens}.{d}" for d in defs]
    inv = sum(m.inverted for m in matches)
    exprs = sum(m.defname is not None for m in matches)
    etext = emit_map_equiv(
        gate, gns, rtl, rns, [(m.field, m.path, _expr(rtl, m), "reg") for m in matches], gdefs, rdefs,
        tuple(x for x in (rmod, gmod) if x), ens,
        f"the RTL equals its gate-level netlist ({len(matches)} flops, {inv} stored inverted, "
        f"{exprs} holding a function of RTL state)",
        ("rtl_eq_netlist", "netlist_eq_rtl"),
        "The netlist state of an RTL state: each flop is one RTL register bit (inverted where "
        "synthesis stored it so), or an input-free RTL net, a function of the state.",
        "**The RTL equals its gate-level netlist**: equal outputs under every stimulus, from power-on.",
        init_ok=init_matches(rtl, gate, matches), ons=rns, prelude=prelude,
        unfold_extra=tuple(unfold))
    return Generated(rtl, gate, rtext, gtext, etext)


def prove(design: Design, workdir=None, matches: list[FlopMatch] | None = None
          ) -> tuple[list[FlopMatch], ProofResult]:
    from asiclib import tools
    from asiclib.difftest import REPO
    rtl, rtl_net, gate, gate_net = build_pair(design, None, workdir)
    if matches is None:
        matches = match_flops(rtl, rtl_net, gate, gate_net, design, workdir)
    g = generate(rtl, rtl_net, gate, gate_net, f"GlCheck.{rtl.name}", matches=matches)
    with tempfile.TemporaryDirectory(prefix="asiclib-gl-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        src = work / "GlCheck.lean"
        src.write_text(bundle(g), encoding="utf-8")
        t0 = time.monotonic()
        result = tools.run([tools.require("lake"), "env", "lean", src], REPO, timeout=7200)
        dt = time.monotonic() - t0
    ok = result.returncode == 0 and "error" not in result.stdout
    return matches, ProofResult(ok, len(matches), len(rtl.outputs), dt, result.stdout, "rtl_eq_netlist",
                                "flops")
