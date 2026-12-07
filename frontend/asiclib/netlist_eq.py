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

Synthesis also breaks the all-states step lemma in two ways that hold only on
reachable states:

- **Merged duplicate registers.** The RTL has two identical registers (reset
  synchronisers, say) and synthesis merged each pair into one flop. `abs` maps
  the merged flop to one copy, but the netlist logic it drives belongs to the
  other copy. Matching proposes equalities between register bits that hold on
  the whole value trace (`invariant_candidates`); greedy Houdini with Lean as
  the oracle keeps the inductive ones, and the emitted proof states every step
  lemma under `inv s = true` and derives `rtl_eq_netlist` from `init` with
  `BoundedRefines.ofInv`.
- **FSM re-encoding.** LibreLane's `FSM_RECODE` turns a binary state into
  one-hot flops that keep the RTL bit names (`st[0]`, ...), so a name match
  points at a *decoder* `st == k`, not at bit 0. The value trace rejects the
  name match and the flop is matched to the decoder; `abs` reads a `def` for
  `R == k`.

The step or output lemma can also fail on an unreachable register *value*:
synthesis simplifies logic using values the RTL never reaches (`st = 7` in a
five-state FSM, a walking-zero shift register). `invariant_candidates` therefore
proposes `R ∈ V` value sets from a rich reachable-value trace (and the
decoder/one-hot/constant-bit shapes synthesis exploits), alongside the
register-correspondence equalities. All of them go through the same greedy
Houdini loop, so Lean rejects a wrong one. The search can also prove the map's
step and output lemmas in small Lean files and turn the `bv_decide`
counterexamples (`s.part1.u_host_st = 7#3`) back into value-set candidates for
exactly the registers the trace missed.

Every proposed match, name matches included, is checked against the value
trace before Lean (`check_matches`); a wrong state map fails the run.

`rtl_eq_netlist_from c0` holds for every RTL start state satisfying the
invariant: started in `abs c0`, the netlist has the RTL's outputs under every
stimulus. When the power-on states correspond (no inverted flop with a 0
reset-free init, and each expression at the RTL init equals its flop's init),
the file also proves `rtl_eq_netlist` from the two `init`s.
"""

from __future__ import annotations

from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from dataclasses import dataclass, field, replace
import os
from pathlib import Path
import re
from subprocess import CompletedProcess, TimeoutExpired
import tempfile
import time
from typing import Callable

from asiclib import audit, cuts, cutpoints, emit_lean, parallel_proof, smt_cec
from asiclib.config import Design
from asiclib.cuts import Generated, ProofResult, add_audit, bundle, check_io
from asiclib.errors import ASIClibError, Unsupported
from asiclib.ir import Model, Ref, build
from asiclib.netlist import Netlist
from asiclib.yosys import elaborate, elaborate_netlist

_ANON = re.compile(r"^_\d+_$")


def _domain_of(model: Model, var) -> str:
    """A register's clock domain (empty in a one-clock model)."""
    return (getattr(var, "clock", None) or "")


def _domain(model: Model, name: str) -> str:
    mapping = getattr(model, "_domain_map", None)
    if mapping is None:
        mapping = {v.name: _domain_of(model, v) for v in model.states}
        model._domain_map = mapping
    return mapping.get(name, "")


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
    decoder: tuple[str, int] | None = None   # an RTL register and a value: the flop holds `reg == k`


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
    seen, queue, out = {start}, deque([(start, False)]), []
    while queue:
        bit, inv = queue.popleft()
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
                    reached: list[tuple[int, bool]], hint: str | None, domain: str = ""
                    ) -> list[tuple[tuple[str, str, int], bool, str]]:
    """(RTL net bit, inverted, the net name) for names the flop carries, or for
    its instance-name hint. Only nets that are the state or an input-free wire
    are kept: `abs` is a function of the RTL state, with no inputs. A wire whose
    cone reads another clock domain is not a candidate for this flop."""
    out: list[tuple[tuple[str, str, int], bool, str]] = []

    def in_domain(ref: tuple[str, str, int]) -> bool:
        if ref[0] == "s":
            return _domain(model, ref[1]) == domain
        if ref[0] != "w":
            return False
        for n in model.cone([ref[1]]):
            for a in n.args:
                for p in (a if isinstance(a, list) else [a]):
                    if isinstance(p, Ref) and p.space == "s" and _domain(model, p.name) != domain:
                        return False
        return True

    def add(key: tuple[str, int], via: str, inv: bool) -> None:
        bit = rtl_key_bit.get(key)
        if bit is None:
            return
        ref = model.bit_refs.get(bit)
        if ref is None or ref[0] not in ("s", "w") or _input_dependent(model, ref) \
                or not in_domain(ref):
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


def _flip(bits: str) -> str:
    return bits.translate(str.maketrans("01", "10"))


def _bit_values(rt: list[dict[str, str]], reg: str, bit: int,
                widths: dict[str, int]) -> list[str]:
    """One register bit, per cycle, as `"0"`/`"1"` (the trace prints MSB first)."""
    return [row[reg][widths[reg] - 1 - bit] for row in rt]


def _base_name(name: str) -> str:
    """`u_host.st[3]` -> `u_host.st`: the net a bit name was cut from."""
    m = re.fullmatch(r"(.*)\[\d+\]", name)
    return m.group(1) if m else name


def _register_names(rtl_names: dict[int, list[tuple[str, int]]], bit_reg: dict[int, str]
                    ) -> dict[str, str]:
    """RTL net name -> the register (`State` field) that carries it. Includes the
    unqualified name, so `u_host.st[3]` reaches `u_host.st` through the scope
    form too."""
    out: dict[str, str] = {}
    for bit, pairs in rtl_names.items():
        reg = bit_reg.get(bit)
        if reg is None:
            continue
        for name, _ in pairs:
            out.setdefault(name, reg)
            out.setdefault(name.rsplit(".", 1)[-1], reg)
    return out


@dataclass
class Traces:
    """The RTL state trace, the netlist flop trace and any probed RTL nets, over
    the same input sequence."""
    rt: list[dict[str, str]]
    gt: list[dict[str, str]]
    probes: dict[str, list[str]] = field(default_factory=dict)
    skip: int = 3  # power-on states differ (inverted flops); compare after the first reset
    rows: list[list[int]] | None = None


def _run_traces(rtl: Model, gate: Model, probes: dict[str, tuple[Ref, int]],
                design: Design, workdir, *, previous: Traces | None = None) -> Traces:
    from asiclib import difftest
    with tempfile.TemporaryDirectory(prefix="asiclib-sig-") as tmp:
        work = Path(workdir).resolve() / "signatures" if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        gt = None
        if previous is not None and previous.rows is not None:
            rows, gt = previous.rows, previous.gt
        elif design.netlist_stimulus is None:
            rows = difftest.stimulus(rtl, SIG_CYCLES, 1, design.reset, design.reset_active_low)
        else:
            try:
                rows = difftest.read_stimulus(rtl, design.netlist_stimulus)
            except (OSError, ValueError) as exc:
                raise ASIClibError(f"{design.netlist_stimulus}: {exc}") from exc
            if len(rows) <= Traces.skip:
                raise ASIClibError(f"{design.netlist_stimulus}: netlist matching needs more than "
                                   f"{Traces.skip} cycles")
        rt, values = difftest.state_probe_trace(rtl, rows, work, probes,
                                                timeout=NETLIST_TRACE_TIMEOUT)
        if gt is None:
            gt = difftest.state_trace(gate, rows, work, timeout=NETLIST_TRACE_TIMEOUT)
    return Traces(rt, gt, values, rows=rows)


def _match_values(m: FlopMatch, tra: Traces, widths: dict[str, int]) -> list[str]:
    """The RTL-side value of a match, per cycle (before `inverted`). Empty when
    it is a probed RTL net the run did not print."""
    if m.decoder is not None:
        reg, k = m.decoder
        return ["1" if int(row[reg], 2) == k else "0" for row in tra.rt]
    if m.net is not None and m.net[0] == "w":
        return tra.probes.get(m.defname or "") or []
    if m.net is not None:
        return _bit_values(tra.rt, m.net[1], m.net[2], widths)
    return _bit_values(tra.rt, m.reg, m.bit, widths)


def _agrees(m: FlopMatch, tra: Traces, widths: dict[str, int]) -> bool:
    """Whether the match's RTL value equals its flop on every traced cycle. A
    cheap, fail-closed pre-check: it is exactly the netlist flop's next against
    the RTL's next once `abs` maps the traced RTL state to the traced netlist
    state, which holds when every proposed match agrees cycle by cycle."""
    vals = _match_values(m, tra, widths)
    if not vals:
        return True  # a probed net this run did not print: Lean decides
    if m.inverted:
        vals = [_flip(v) for v in vals]
    return all(vals[n] == row[m.field] for n, row in enumerate(tra.gt) if n >= tra.skip)


def match_flops(rtl: Model, rtl_net: Netlist, gate: Model, gate_net: Netlist,
                design: Design | None = None, workdir=None,
                cache: dict | None = None) -> list[FlopMatch]:
    """Propose one RTL value per netlist flop, fail closed.

    Names propose first (the net on the flop's output, through inverters and
    buffers, against the RTL nets that carry register bits). A name match whose
    values disagree on the random or configured input trace is unresolved
    again, like a flop with no name. Unresolved flops are matched to a register
    bit by its value trace (or its complement), to an input-free RTL net, or to
    a decoder `R == k` of a register `R` that the name points at (LibreLane's
    `FSM_RECODE` turns a binary state into one-hot flops that keep the RTL bit
    names). `cache` keeps the run for the invariant search (`generate`)."""
    cache = cache if cache is not None else {}
    rtl_names = _names(rtl_net)
    where: dict[tuple[str, int], tuple[str, int]] = {}
    rtl_key_bit: dict[tuple[str, int], int] = {}
    bit_reg: dict[int, str] = {}
    for bit, pairs in rtl_names.items():
        for name, idx in pairs:
            rtl_key_bit.setdefault((name, idx), bit)
    for v in rtl.states:
        for k, b in enumerate(v.q_bits):
            bit_reg.setdefault(b, v.name)
            for name, idx in rtl_names.get(b, []):
                where.setdefault((name, idx), (v.name, k))
    reg_of_name = _register_names(rtl_names, bit_reg)
    widths = {v.name: v.width for v in rtl.states}
    gnames = _names(gate_net)
    fanout = _fanout(gate_net)
    gpaths = emit_lean.field_paths(emit_lean.state_names(gate))
    named, unresolved = [], []
    for v in gate.states:
        if v.width != 1 or len(v.q_bits) != 1:
            raise ASIClibError(f"netlist register {v.name} is {v.width} bits wide; expected 1-bit flops")
        seen, queue, found = {v.q_bits[0]}, deque([(v.q_bits[0], False)]), None
        while queue and found is None:
            bit, inv = queue.popleft()
            for name, idx in gnames.get(bit, []):
                for key in _name_forms(name, idx):
                    if key in where:
                        reg, rbit = where[key]
                        if _domain(rtl, reg) == _domain_of(gate, v):
                            found = ((reg, rbit), inv, f"{name}[{idx}]")
                            break
                if found:
                    break
            for y, neg in fanout.get(bit, []):
                if y not in seen:
                    seen.add(y)
                    queue.append((y, inv != neg))
        if found is None:
            unresolved.append(v)
            continue
        (reg, bit), inv, via = found
        named.append(FlopMatch(v.name, gpaths[v.name], reg, bit, inv, via))
    if design is None:
        if unresolved:
            v = unresolved[0]
            seen = sorted({n for b, _ in _reached(fanout, v.q_bits[0]) for n, _ in gnames.get(b, [])})[:8]
            raise ASIClibError(f"netlist flop {v.cell} ({v.name}) matches no RTL register bit by name "
                               f"(names seen: {seen})")
        order = {v.name: k for k, v in enumerate(gate.states)}
        return sorted(named, key=lambda m: order[m.field])  # `State` field order, for the ext lemmas
    # the value trace decides
    tra = cache.get("traces")
    if tra is None:
        tra = _run_traces(rtl, gate, {}, design, workdir)
        cache["traces"] = tra
    kept, failed = [], []
    for m in named:
        (kept if _agrees(m, tra, widths) else failed).append(m)
    # the register's name is often on the flop instance only (`u.r[3]$_DFF_P_`)
    hints, net_hints = {}, {}
    for v in unresolved:
        m = re.match(r"(?:\$flatten\\)?(.+?)\$_[A-Z]+_[A-Z0-9]*_", v.cell)
        if m:
            for key in _name_forms(m.group(1), 0):
                if key in where:
                    hints[v.name] = where[key]
                    break
            else:
                net_hints[v.name] = m.group(1)
    out = kept
    if unresolved or failed:
        failed_fields = {m.field for m in failed}
        flops = unresolved + [v for v in gate.states if v.name in failed_fields]
        out += _match_by_trace(rtl, gate, rtl_key_bit, reg_of_name, gnames, fanout, flops,
                               design, workdir, hints, net_hints, cache, failed,
                               {(m.reg, m.bit) for m in kept if m.net is None})
        tra = cache["traces"]
    order = {v.name: k for k, v in enumerate(gate.states)}
    out.sort(key=lambda m: order[m.field])
    return out


def check_matches(matches: list[FlopMatch], rtl: Model, cache: dict) -> list[FlopMatch]:
    """The proposed matches that disagree with the value trace, which is exactly
    the netlist flop's next against the RTL's next on the traced states (when
    every match agrees, `abs` maps each traced RTL state to the traced netlist
    state). A fail-closed pre-check before Lean: a non-empty result fails the
    run; a match that is wrong in a way the trace cannot see is still caught by
    the proof."""
    tra = (cache or {}).get("traces")
    if tra is None:
        return []
    widths = {v.name: v.width for v in rtl.states}
    return [m for m in matches if not _agrees(m, tra, widths)]


def _decoder_options(vals: list[int], mine: str, flip: str, skip: int) -> list[tuple[int, bool]]:
    """`(k, inverted)` such that `R == k`, over the traced cycles, is `mine`."""
    out = []
    for k in sorted(set(vals)):
        s = "".join("1" if vals[n] == k else "0" for n in range(skip, len(vals)))
        if s == mine:
            out.append((k, False))
        elif s == flip:
            out.append((k, True))
    return out


def _search_decoder(reg_vals: dict[str, list[int]], mine: str, flip: str,
                    skip: int, domain_ok=lambda reg: True) -> tuple[str, int, bool] | None:
    """A register `R` and value `k` whose decoder traces exactly like an unnamed
    flop: `mine` is 1 only where `R` takes `k`."""
    ones = [n for n, c in enumerate(mine) if c == "1"]
    if not ones:
        return None
    for reg, vals in reg_vals.items():
        if not domain_ok(reg):
            continue
        k = vals[ones[0] + skip]
        if any(vals[n + skip] != k for n in ones[1:]):
            continue
        s = "".join("1" if vals[n] == k else "0" for n in range(skip, len(vals)))
        if s == mine:
            return reg, k, False
        if s == flip:
            return reg, k, True
    return None


def _match_by_trace(rtl: Model, gate: Model, rtl_key_bit: dict, reg_of_name: dict, gnames: dict,
                    fanout: dict, flops, design: Design, workdir, hints: dict | None = None,
                    net_hints: dict | None = None, cache: dict | None = None,
                    named_failed: list[FlopMatch] = (), taken: set | None = None) -> list[FlopMatch]:
    """Flops whose true value has no register name (synthesis stored it inverted
    and dropped the inverter, slid a register through a lookup, or re-encoded a
    state machine): match each to an RTL register bit, or its complement, to an
    input-free RTL wire bit, or to a decoder `R == k` of a register its name
    points at, with the same value on every cycle of a random run with resets.
    A name hint from the flop instance (`hints`) is tried first and settles the
    polarity, but the values still decide: a hint whose values disagree falls
    through to the other candidates. A trace-confirmed named wire takes
    precedence over a register bit selected by its trace alone. This only
    proposes the map; the proof checks it."""
    hints, net_hints = hints or {}, net_hints or {}
    cache = cache if cache is not None else {}
    reached = {v.name: _reached(fanout, v.q_bits[0]) for v in flops}
    cands = {v.name: _net_candidates(rtl, gnames, rtl_key_bit, reached[v.name], net_hints.get(v.name),
                                     _domain_of(gate, v))
             for v in flops}
    # one probe per distinct wire bit, printed in the same Lean run as the state
    probe_of: dict[tuple[str, int], str] = {}
    for v in flops:
        for ref, _, _ in cands[v.name]:
            if ref[0] == "w" and (ref[1], ref[2]) not in probe_of:
                probe_of[(ref[1], ref[2])] = f"net_{len(probe_of)}"
    probes = {p: (Ref("w", name), bit) for (name, bit), p in probe_of.items()}
    if probes:
        tra = _run_traces(rtl, gate, probes, design, workdir, previous=cache["traces"])
        cache["traces"] = tra
    else:
        tra = cache["traces"]
    widths = {v.name: v.width for v in rtl.states}
    inits = {v.name: v.init for v in rtl.states}
    skip = tra.skip
    cycles = len(tra.gt) - skip
    sig: dict[str, list[tuple[str, int]]] = {}
    for v in rtl.states:
        for k in range(v.width):
            s = "".join(row[v.name][v.width - 1 - k] for row in tra.rt[skip:])
            sig.setdefault(s, []).append((v.name, k))
    reg_vals = {v.name: [int(row[v.name], 2) for row in tra.rt] for v in rtl.states if v.width > 1}
    failed_via = {m.field: m.via for m in named_failed}
    taken = set(taken or ())
    gpaths = emit_lean.field_paths(emit_lean.state_names(gate))
    failed_map = {m.field: m for m in named_failed}
    out = []
    for v in flops:
        mine = "".join(row[v.name] for row in tra.gt[skip:])
        flip = _flip(mine)
        dom = _domain_of(gate, v)
        hint = hints.get(v.name)
        if hint is not None and _domain(rtl, hint[0]) != dom:
            hint = None
        # a register's name on the flop instance settles its polarity
        if hint is not None:
            reg, bit = hint
            vals = "".join(_bit_values(tra.rt, reg, bit, widths)[skip:])
            if vals in (mine, flip):
                inv = vals == flip
                taken.add((reg, bit))
                out.append(FlopMatch(v.name, gpaths[v.name], reg, bit, inv,
                                     f"values over {cycles} cycles"))
                continue
        # a decoder `R == k`, for a register the flop's name points at
        bases: list[str] = []
        if v.name in failed_via:
            bases.append(_base_name(failed_via[v.name]))
        for bit, _inv in reached[v.name]:
            for name, _idx in gnames.get(bit, []):
                bases.append(_base_name(name))
        if v.name in net_hints:
            bases.append(_base_name(net_hints[v.name]))
        decs: list[tuple[str, int, bool]] = []
        for base in bases:
            reg = reg_of_name.get(base) or reg_of_name.get(base.rsplit(".", 1)[-1])
            if reg is None or widths[reg] <= 1 or reg not in reg_vals or _domain(rtl, reg) != dom:
                continue
            for k, inv in _decoder_options(reg_vals[reg], mine, flip, skip):
                if (reg, k, inv) not in decs:
                    decs.append((reg, k, inv))
        if decs:
            decs.sort(key=lambda d: d[2])
            reg, k, inv = decs[0]
            out.append(FlopMatch(v.name, gpaths[v.name], reg, 0, inv,
                                 f"decoder {reg} == {k} over {cycles} cycles", decoder=(reg, k),
                                 init=int(inits[reg] == k)))
            continue
        # An input-free RTL net with the flop's name and values outranks an
        # unrelated register with the same trace, especially on idle cycles.
        nets = []
        for ref, inv, via in cands[v.name]:
            vals = ([row[ref[1]][widths[ref[1]] - 1 - ref[2]] for row in tra.rt]
                    if ref[0] == "s" else tra.probes[probe_of[(ref[1], ref[2])]])
            if "".join(vals[skip:]) == (flip if inv else mine):
                nets.append((ref, inv, via, int(vals[0])))
        if nets:
            ref, inv, via, init = nets[0]
            if ref[0] == "s":  # a state bit reached by a name form the register search missed
                taken.add((ref[1], ref[2]))
                out.append(FlopMatch(v.name, gpaths[v.name], ref[1], ref[2],
                                     inv, via, net=ref, init=(inits[ref[1]] >> ref[2]) & 1))
            else:
                out.append(FlopMatch(v.name, gpaths[v.name], ref[1], ref[2],
                                     inv, via, net=ref, defname=probe_of[(ref[1], ref[2])], init=init))
            continue
        # a register bit (or its complement) with the flop's values
        regs = [(r, False) for r in sig.get(mine, [])] + [(r, True) for r in sig.get(flip, [])]
        regs = [c for c in regs if _domain(rtl, c[0][0]) == dom]
        free = [c for c in regs if c[0] not in taken]
        regs = free or regs
        if regs:
            regs.sort(key=lambda c: c[1])  # plain before inverted
            (reg, bit), inv = regs[0]
            taken.add((reg, bit))
            out.append(FlopMatch(v.name, gpaths[v.name], reg, bit, inv,
                                 f"values over {cycles} cycles"))
            continue
        # an unnamed decoder: `mine` is 1 exactly where a register takes one value
        found = _search_decoder(reg_vals, mine, flip, skip, lambda reg: _domain(rtl, reg) == dom)
        if found is not None:
            reg, k, inv = found
            out.append(FlopMatch(v.name, gpaths[v.name], reg, 0, inv,
                                 f"decoder {reg} == {k} over {cycles} cycles", decoder=(reg, k),
                                 init=int(inits[reg] == k)))
            continue
        # a name match whose values disagree keeps its name: the values may be
        # off because the netlist really is different (a mutated design), and
        # the Lean proof, not matching, is the authority. `check_matches` fails
        # the run before Lean.
        fallback = failed_map.get(v.name)
        if fallback is not None:
            out.append(fallback)
            continue
        if hint is not None:
            reg, bit = hint
            raise ASIClibError(f"netlist flop {v.cell} ({v.name}) is named after RTL register "
                               f"{reg} bit {bit}, but its values over {cycles} cycles "
                               f"are neither that bit's nor its complement's, nor a decoder of it")
        seen = sorted({n for b, _ in reached[v.name] for n, _ in gnames.get(b, [])})[:8]
        raise ASIClibError(f"netlist flop {v.cell} ({v.name}) matches no RTL register bit by name, "
                           f"nor by its values over {cycles} cycles"
                           + (f", nor an input-free RTL net of that name (names seen: {seen})"
                              if not cands[v.name] else ""))
    return out


SIG_CYCLES = 400


def _expr(rtl: Model, m: FlopMatch, paths: dict[str, str] | None = None,
          widths: dict[str, int] | None = None) -> str:
    if m.defname:
        base = f"({m.defname} s)"
        return f"(~~~{base})" if m.inverted else base
    if paths is None:
        paths = emit_lean.field_paths(emit_lean.state_names(rtl))
    if widths is None:
        widths = {v.name: v.width for v in rtl.states}
    width = widths[m.reg]
    base = f"s.{paths[m.reg]}"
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


# ---------------------------------------------------------------------------
# The invariant: what synthesis merged or re-encoded holds on reachable states


def _knob(name: str, default: int) -> int:
    """A tuning knob, overridable from the environment (and by tests)."""
    try:
        return int(os.environ.get(f"ASICLIB_{name}", default))
    except ValueError:
        return default


MAX_INVARIANT_CANDIDATES = _knob("MAX_INVARIANT_CANDIDATES", 128)
NETLIST_TRACE_TIMEOUT = _knob("NETLIST_TRACE_TIMEOUT", 1800)
MAX_PARTNERS = _knob("MAX_PARTNERS", 4)
# Value-set invariants: a register whose reachable values the trace shows as a
# proper subset of its width's values. The width bound keeps the Lean terms
# small (an 8-bit register has 256 possible values); the cardinality bound keeps
# a candidate a short disjunction. Synthesis only preserves reachable values, so
# a register can be constrained this way even though its `abs` image is a plain
# bit: the netlist's next logic may use a don't-care simplification.
VALUE_SETS_ENABLED = bool(_knob("VALUE_SETS", 1))
VALUE_SET_MAX_WIDTH = _knob("VALUE_SET_MAX_WIDTH", 8)
VALUE_SET_GUIDED_WIDTH = _knob("VALUE_SET_GUIDED_WIDTH", 16)
VALUE_SET_MAX_CARD = _knob("VALUE_SET_MAX_CARD", 24)
MAX_VALUE_CANDIDATES = _knob("MAX_VALUE_CANDIDATES", 48)
MAX_ONE_BIT_CANDIDATES = _knob("MAX_ONE_BIT_CANDIDATES", 8)
VALUE_SET_RUNS = _knob("VALUE_SET_RUNS", 3)
VALUE_SET_CYCLES = _knob("VALUE_SET_CYCLES", 500)
MAX_SEARCH_ROUNDS = _knob("INVARIANT_ROUNDS", 3)
MAX_GUIDED_PER_ROUND = _knob("MAX_GUIDED_PER_ROUND", 32)
PROBE_WORKERS = _knob("PROBE_WORKERS", 3)
PROBE_TIMEOUT = _knob("PROBE_TIMEOUT", 1800)
MAX_PROBE_GROUPS = _knob("MAX_PROBE_GROUPS", 0)  # zero checks every group
# Probe the equivalence obligations even with no candidate at all. The guidance
# tests turn this on to exercise counterexample-guided discovery from scratch.
PROBE_EMPTY = bool(_knob("PROBE_EMPTY", 0))
# Houdini and the equivalence probes on an external SMT solver (Bitwuzla, Z3 or
# Yices) when one is installed; Lean stays the final checker. Off, or with no
# solver, or on an encoding the solver path does not support, the Lean probes run.
EXTERNAL_SMT = bool(_knob("EXTERNAL_SMT", 1))
# SMT-confirmed cutpoints inside large gate cones (`cutpoints`), applied in the
# emitted step and output lemmas.
CUTPOINTS_ENABLED = bool(_knob("CUTPOINTS", 1))


@dataclass
class Candidate:
    """One conjunct of the reachable-state invariant: a Bool function of the
    RTL state, proposed from traces and proved (or dropped) by Lean."""
    desc: str
    text: Callable[[str], str]
    same_scope: bool = False
    kind: str = "equality"      # equality | value | bit-const | at-most-one | constant
    reg: str | None = None      # the register it constrains, when it is one
    regs: frozenset[str] = frozenset()   # every RTL register it reads
    # the same constraint in SMT-LIB, given a map from register name to its term
    smt: Callable[[Callable[[str], str]], str] | None = None

    def __iter__(self):
        """`(desc, text)`, so the old tuple-style consumers still work."""
        return iter((self.desc, self.text))


def _conjunction(cands: list[Candidate]) -> str:
    return " &&\n    ".join(c.text("s") for c in cands)


def _rtl_paths(rtl: Model) -> dict[str, str]:
    """Every `State` field's access path, computed once per model."""
    return emit_lean.field_paths(emit_lean.state_names(rtl))


def _register_path(rtl: Model, reg: str, paths: dict[str, str] | None = None) -> str:
    return (paths if paths is not None else _rtl_paths(rtl))[reg]


def _valueset_candidate(rtl: Model, reg: str, vals, width: int, kind: str = "value",
                        paths: dict[str, str] | None = None) -> Candidate:
    """`R ∈ vals`, as a disjunction of BitVec equalities `bv_decide` handles."""
    path = _register_path(rtl, reg, paths)
    vals = tuple(sorted(set(int(v) for v in vals)))

    def text(state: str, path=path, vals=vals, width=width) -> str:
        return "(" + " || ".join(f"({state}).{path} == {v}#{width}" for v in vals) + ")"

    def smt(st: Callable[[str], str], reg=reg, vals=vals, width=width) -> str:
        if len(vals) == 1:
            return f"(= {st(reg)} (_ bv{vals[0]} {width}))"
        return "(or " + " ".join(f"(= {st(reg)} (_ bv{v} {width}))" for v in vals) + ")"

    return Candidate(f"{reg} in {{{','.join(str(v) for v in vals)}}}", text, False, kind, reg,
                     frozenset({reg}), smt)


def _constant_bit_candidate(rtl: Model, reg: str, values: set[int],
                            width: int, paths: dict[str, str] | None = None) -> Candidate | None:
    """The bits of a register that never change in the trace: one subcube
    candidate, e.g. for a wide field with unused high bits."""
    path = _register_path(rtl, reg, paths)
    consts = []
    for k in range(width):
        bits = {(v >> k) & 1 for v in values}
        if len(bits) == 1:
            consts.append((k, bits.pop()))
    if not consts:
        return None
    if len(consts) == width:
        value = sum(b << k for k, b in consts)
        return _valueset_candidate(rtl, reg, [value], width, kind="constant")

    def text(state: str, path=path, width=width, consts=tuple(consts)) -> str:
        terms = [f"({_bit_term(state, path, width, k)} == {b}#1)" for k, b in consts]
        return "(" + " && ".join(terms) + ")"

    def smt(st: Callable[[str], str], reg=reg, consts=tuple(consts)) -> str:
        terms = [f"(= ((_ extract {k} {k}) {st(reg)}) (_ bv{b} 1))" for k, b in consts]
        return terms[0] if len(terms) == 1 else "(and " + " ".join(terms) + ")"

    spec = ",".join(f"{k}={b}" for k, b in consts)
    return Candidate(f"{reg} bits {{{spec}}} constant", text, False, "bit-const", reg,
                     frozenset({reg}), smt)


def _at_most_one_candidate(rtl: Model, reg: str, values: set[int],
                           width: int, paths: dict[str, str] | None = None) -> Candidate | None:
    """`R` is zero or one-hot: the strongest cheap structural value set for a
    ring/one-hot register. Lean still decides whether it is inductive."""
    if width < 2 or width > VALUE_SET_GUIDED_WIDTH or not values:
        return None
    if not all(v == 0 or (v & (v - 1)) == 0 for v in values):
        return None
    vals = sorted({0} | {1 << k for k in range(width)})
    if len(values) >= 1 << width:
        return None
    return _valueset_candidate(rtl, reg, vals, width, kind="at-most-one", paths=paths)


def _covered_bits(rtl: Model, matches: list[FlopMatch]) -> set[tuple[str, int]]:
    """The RTL register bits `abs` reads: directly, through a probed net's cone,
    or every bit of the register a decoder is over."""
    widths = {v.name: v.width for v in rtl.states}
    out: set[tuple[str, int]] = set()
    for m in matches:
        if m.decoder is not None:
            reg = m.decoder[0]
            out |= {(reg, k) for k in range(widths[reg])}
        elif m.net is not None:
            if m.net[0] == "s":
                out.add((m.net[1], m.net[2]))
                continue
            for n in rtl.cone([m.net[1]]):
                for a in n.args:
                    for p in (a if isinstance(a, list) else [a]):
                        if isinstance(p, Ref) and p.space == "s":
                            out |= {(p.name, k) for k in range(widths[p.name])}
        else:
            out.add((m.reg, m.bit))
    return out


def _bit_term(state: str, path: str, width: int, bit: int) -> str:
    base = f"({state}).{path}"
    return base if width == 1 and bit == 0 else f"(BitVec.extractLsb' {bit} 1 {base})"


def _next_keys(rtl: Model, tra: Traces) -> dict[str, object]:
    """A structural key per register: the cone of its next value, with every
    state reference replaced by that register's value trace. Duplicated logic
    (two copies of a reset synchroniser) gets one key, so the equality between
    the copies is `a == b` with identical next cones, while an accidental
    trace match to an unrelated bit does not."""
    widths = {v.name: v.width for v in rtl.states}
    vsig = {v.name: "".join(row[v.name] for row in tra.rt[tra.skip:]) for v in rtl.states}
    memo: dict[str, object] = {}

    def piece(p) -> object:
        if p.ref is None:
            return ("lit", p.length, p.value)
        if p.ref.space == "s":
            return ("s", vsig.get(p.ref.name, p.ref.name), p.lo, p.length)
        if p.ref.space == "i":
            return ("i", p.ref.name, p.lo, p.length)
        return ("w", name(p.ref.name), p.lo, p.length)

    def name(n: str) -> object:
        if n in memo:
            return memo[n]
        node = rtl.node(n)
        args: list[object] = []
        for a in node.args:
            if isinstance(a, list):
                args.append(("bus", tuple(piece(p) for p in a)))
            elif isinstance(a, str):
                args.append(("w", name(a)))
            elif isinstance(a, Ref):
                args.append(("r", a.space, vsig.get(a.name, a.name) if a.space == "s" else a.name))
            elif isinstance(a, bool):
                args.append(("b", a))
            elif isinstance(a, int):
                args.append(("n", a))
            else:
                args.append(("o", repr(a)))
        key = (node.op, node.width, tuple(args))
        memo[n] = key
        return key

    return {v.name: name(v.next) if v.next else None for v in rtl.states}


def _decoder_value_sets(matches: list[FlopMatch]) -> dict[str, set[int]]:
    """Per RTL register, the values its netlist decoders cover. LibreLane's
    `FSM_RECODE` turns a binary state into one-hot flops `R == k`; if the RTL
    reaches only those values, `R ∈ {k}` is the reachable-state invariant the
    all-states step lemma is missing."""
    out: dict[str, set[int]] = {}
    for m in matches:
        if m.decoder is not None:
            out.setdefault(m.decoder[0], set()).add(m.decoder[1])
    return out


def invariant_candidates(rtl: Model, matches: list[FlopMatch], tra: Traces,
                         values: dict[str, set[int]] | None = None) -> list[Candidate]:
    """Candidate reachable-state constraints, in priority order.

    Three families, all proposed from data and all proved (or dropped) by Lean:

    * **Value sets.** A register whose traced reachable values are a proper
      subset of its width's values: `R ∈ V`, as a disjunction of BitVec
      equalities, `abs` still reads whichever bit the netlist matched.
    * **Structural sets.** The values a register's netlist decoders cover, an
      at-most-one (zero/one-hot) ring, and bits that never change (one subcube
      per wide register). These are the cheap shapes synthesis exploits.
    * **Register bit equalities.** The old duplicate-register candidates: a bit
      outside `abs`'s image equal to (or the complement of) one inside it.

    `values` is the rich reachable-value corpus (`_rich_values`); when absent,
    only the structural families and the single run in `tra` are used."""
    widths = {v.name: v.width for v in rtl.states}
    paths = _rtl_paths(rtl)
    skip = tra.skip
    sig: dict[str, list[tuple[str, int]]] = {}
    for v in rtl.states:
        for k in range(v.width):
            s = "".join(row[v.name][v.width - 1 - k] for row in tra.rt[skip:])
            sig.setdefault(s, []).append((v.name, k))
    covered = _covered_bits(rtl, matches)
    keys = _next_keys(rtl, tra)
    cands: list[Candidate] = []

    # 1. FSM re-encoding: the values the netlist's decoders cover. The trace
    # can miss a state whose decoder the netlist implements implicitly (the
    # one-hot recode need not spend a flop on every value), and the decoders can
    # miss a state the trace saw; the union is the reachable set both agree on,
    # and Lean decides whether it is inductive.
    known = set()
    if VALUE_SETS_ENABLED:
        for reg, decoded in sorted(_decoder_value_sets(matches).items()):
            width = widths[reg]
            reach = (values or {}).get(reg) or set()
            for vals, kind in ((decoded | reach, "decoder"), (decoded, "decoder"),
                               (reach, "value")):
                if 0 < len(vals) < 1 << width:
                    c = _valueset_candidate(rtl, reg, vals, width, kind, paths)
                    if c.desc not in known:
                        cands.append(c)
                        known.add(c.desc)

    # 2. Value sets from the rich trace, plus the cheap structural shapes.
    if VALUE_SETS_ENABLED and values:
        vcands: list[Candidate] = []
        const1: list[Candidate] = []
        for v in rtl.states:
            width = v.width
            reach = values.get(v.name) or set()
            if not reach or len(reach) >= 1 << width:
                continue
            if width == 1:
                # a constant bit; a huge configuration-latch bank would drown
                # the real candidates, so these have their own small budget
                if len(reach) == 1:
                    c = _valueset_candidate(rtl, v.name, reach, 1, "constant", paths)
                    if c.desc not in known:
                        const1.append(c)
                        known.add(c.desc)
                continue
            if width <= VALUE_SET_MAX_WIDTH and len(reach) <= VALUE_SET_MAX_CARD:
                c = _valueset_candidate(rtl, v.name, reach, width, "value", paths)
                if c.desc not in known:
                    vcands.append(c)
                    known.add(c.desc)
            oh = _at_most_one_candidate(rtl, v.name, reach, width, paths)
            if oh is not None and oh.desc not in known:
                vcands.append(oh)
                known.add(oh.desc)
            if width > VALUE_SET_MAX_WIDTH:
                bc = _constant_bit_candidate(rtl, v.name, reach, width, paths)
                if bc is not None and bc.desc not in known:
                    vcands.append(bc)
                    known.add(bc.desc)
        # the most restrictive first: few reachable values out of many
        vcands.sort(key=lambda c: (len(values.get(c.reg) or ()), widths[c.reg]))
        const1.sort(key=lambda c: ((c.reg, 0) not in covered, c.desc))
        cands += vcands[:MAX_VALUE_CANDIDATES]
        cands += const1[:MAX_ONE_BIT_CANDIDATES]

    # 3. Register bit equalities (merged duplicate registers), one per bit that
    # `abs` does not read, against a bit it does.
    eqs: list[Candidate] = []
    for v in rtl.states:
        dom = _domain(rtl, v.name)
        for k in range(v.width):
            if (v.name, k) in covered:
                continue
            s = "".join(row[v.name][v.width - 1 - k] for row in tra.rt[skip:])
            pool = [c for c in sig.get(s, []) if c in covered and _domain(rtl, c[0]) == dom]
            inverted = False
            if not pool:
                pool = [c for c in sig.get(_flip(s), []) if c in covered and _domain(rtl, c[0]) == dom]
                inverted = True
            if not pool:
                continue
            me = v.name.rsplit(".", 1)[-1]
            # identical next-cone logic first (the duplicate-register case), then
            # the same leaf name, then register order
            pool.sort(key=lambda c: (keys.get(v.name) != keys.get(c[0]),
                                     c[0].rsplit(".", 1)[-1] != me, c))
            # several partners may share the trace (every constant-1 bit does);
            # Houdini keeps the inductive ones, so propose a few, not one
            for b in pool[:MAX_PARTNERS]:
                a = (v.name, k)
                pa, pb = paths[a[0]], paths[b[0]]
                wa, wb = widths[a[0]], widths[b[0]]

                def text(state: str, pa=pa, pb=pb, wa=wa, wb=wb, a=a, b=b,
                         inverted=inverted) -> str:
                    x = _bit_term(state, pa, wa, a[1])
                    y = _bit_term(state, pb, wb, b[1])
                    return f"({x} {'!=' if inverted else '=='} {y})"

                def smt(st: Callable[[str], str], a=a, b=b, inverted=inverted) -> str:
                    lhs = f"((_ extract {a[1]} {a[1]}) {st(a[0])})"
                    rhs = f"((_ extract {b[1]} {b[1]}) {st(b[0])})"
                    return f"(not (= {lhs} {rhs}))" if inverted else f"(= {lhs} {rhs})"

                desc = f"{a[0]}[{a[1]}] {'!=' if inverted else '=='} {b[0]}[{b[1]}]"
                eqs.append(Candidate(desc, text, me == b[0].rsplit(".", 1)[-1],
                                     "equality", v.name, frozenset({a[0], b[0]}), smt))
    # duplicate instance scopes first (the same leaf name), then register order
    eqs.sort(key=lambda c: not c.same_scope)
    cands += eqs[:MAX_INVARIANT_CANDIDATES]
    return cands


def _rich_values(rtl: Model, design: Design, workdir,
                 cache: dict) -> tuple[dict[str, set[int]] | None, list[str]]:
    """Reachable values of every RTL register over several long, seeded runs.

    The matching trace may miss rare states (a walking-zero register visits
    nine values), so this also runs
    `VALUE_SET_RUNS` long segments in one Lean execution. The result is only
    used to propose candidates: a value the run missed makes the candidate fail
    Houdini, never the proof."""
    if not VALUE_SETS_ENABLED:
        return None, []
    if "values" in cache:
        return cache["values"], []
    from asiclib import difftest
    trace = cache["traces"].rt
    notes: list[str] = []
    with tempfile.TemporaryDirectory(prefix="asiclib-values-") as tmp:
        work = Path(workdir).resolve() / "values" if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        rows: list[list[int]] = []
        for seed in range(1, VALUE_SET_RUNS + 1):
            rows += difftest.stimulus(rtl, VALUE_SET_CYCLES, seed, design.reset,
                                      design.reset_active_low)
        try:
            trace = trace + difftest.state_trace(rtl, rows, work, timeout=NETLIST_TRACE_TIMEOUT)
        except (ASIClibError, OSError, TimeoutExpired) as exc:
            notes.append(f"additional value trace unavailable ({exc}); using the matching trace")
    # every printed state lies on a run from `init`, so every one is reachable
    values = {v.name: {int(row[v.name], 2) for row in trace} for v in rtl.states}
    cache["values"] = values
    return values, notes


def _error_lines(text: str) -> set[int]:
    return {int(m.group(1)) for m in re.finditer(r":(\d+):\d+: error", text)}


_ASSIGN = re.compile(
    r"^\s*s\.([A-Za-z_][A-Za-z0-9_.\[\]']*)\s*=\s*(-?\d+)#(\d+)\s*$", re.M)
_ASSIGN_BOOL = re.compile(
    r"^\s*s\.([A-Za-z_][A-Za-z0-9_.\[\]']*)\s*=\s*(true|false)\s*$", re.M)


def counterexamples(text: str) -> dict[str, set[int]]:
    """Collect every assigned value per RTL register across the Lean diagnostics."""
    out: dict[str, set[int]] = defaultdict(set)
    for m in _ASSIGN.finditer(text):
        width = int(m.group(3))
        out[m.group(1)].add(int(m.group(2)) % (1 << width))
    for m in _ASSIGN_BOOL.finditer(text):
        out[m.group(1)].add(1 if m.group(2) == "true" else 0)
    return dict(out)


def _houdini(rns: str, model_text: str, rdefs: list[str],
             cands: list[Candidate], workdir, ns: str,
             timeout: float = 7200, base: tuple[Candidate, ...] = ()) -> list[Candidate]:
    """Greedy Houdini, with Lean as the oracle: assume the conjunction of the
    kept candidates and all remaining ones, prove each remaining candidate's
    step (and its value at `init`) separately, drop the ones that fail, repeat.
    A candidate is only removed because Lean rejected it.

    `base` are candidates already kept by an earlier round. They stay in the
    assumption (so the invariant only grows across rounds: a step lemma is
    easier under more assumptions) and their init/step obligations are re-proved
    in the emitted file, which is the final authority."""
    from asiclib import lean_worker
    base = list(base)
    alive = list(cands)
    if not alive:
        return []
    work = Path(workdir).resolve() / "invariant"
    work.mkdir(parents=True, exist_ok=True)
    src = work / "Houdini.lean"
    imports: list[str] = []
    for line in model_text.splitlines():
        if line.startswith("import ") and line not in imports:
            imports.append(line)
    body = [line for line in model_text.splitlines() if not line.startswith("import ")]
    unfold = ", ".join(["inv"] + rdefs)
    for _round in range(len(cands) + 2):
        conj = _conjunction(base + alive)
        lines = ["/- asiclib: greedy Houdini over reachable-state candidates. Do not edit. -/"]
        lines += imports + ["import ASIClib.Invariant", ""]
        lines += ["set_option autoImplicit false", "set_option maxRecDepth 100000",
                  "set_option maxHeartbeats 0", "set_option linter.all false", ""]
        lines += body
        lines += [f"namespace {ns}.Houdini", "", f"open ASIClib {rns}", "",
                  "/-- The candidates still assumed: a conjunction of Bool constraints. -/",
                  f"def inv (s : {rns}.State) : Bool :=", f"  {conj}", ""]
        lines += ["theorem inv_init : inv " + rns + ".init = true := by",
                  f"  model_reduce [{unfold}, {rns}.init]", "  inv_decide", ""]
        for k, cand in enumerate(alive):
            lines += [f"theorem conj{k}_init : {cand.text(f'{rns}.init')} = true := by",
                      f"  model_reduce [{unfold}, {rns}.init]", "  inv_decide", ""]
            lines += [f"theorem conj{k}_step (s : {rns}.State) (i : {rns}.Input) :",
                      f"    inv s = true → {cand.text(f'({rns}.next s i)')} = true := by",
                      f"  model_reduce [{unfold}]", "  inv_decide", ""]
        lines += [f"end {ns}.Houdini", ""]
        text = "\n".join(lines)
        src.write_text(text, encoding="utf-8")
        # a Lean error names its line; map it back to the candidate whose theorem
        # block holds it (the conjunction body spans several lines, so count the
        # text, not the list)
        written = text.split("\n")
        blocks: dict[int, list[tuple[int, int]]] = {}
        for j, ln in enumerate(written):
            if ln.startswith("theorem conj"):
                k = int(re.match(r"theorem conj(\d+)_", ln).group(1))
                blocks.setdefault(k, []).append((j + 1, j + 4))
        try:
            ok, output = lean_worker.check(src, text, module_name="Houdini", timeout=timeout,
                                           raise_on_timeout=True)
        except (OSError, TimeoutExpired) as exc:
            src.with_suffix(".log").write_text(str(exc), encoding="utf-8")
            return []
        src.with_suffix(".log").write_text(output, encoding="utf-8")
        if ok:
            return alive
        errors = _error_lines(output)
        bad = {k for k, rs in blocks.items() for a, b in rs for ln in errors if a <= ln <= b}
        if not bad:
            return []  # failure outside a candidate (parse error, unknown name)
        alive = [c for k, c in enumerate(alive) if k not in bad]
        if not alive:
            return []
    return []


def _group_chunks(matches: list[FlopMatch]) -> list[tuple[int, list[FlopMatch]]]:
    """The same groups the emitted proof proves its step lemmas in."""
    from asiclib.cuts import GROUP, GROUP_ABOVE
    group = GROUP if len(matches) > GROUP_ABOVE else 1
    return [(g0 // group, matches[g0:g0 + group]) for g0 in range(0, len(matches), group)]


_PROBE_OPTIONS = ["set_option autoImplicit false", "set_option maxRecDepth 100000",
                  "set_option maxHeartbeats 0", "set_option linter.all false", ""]


def _probe_model(rtl: Model, matches: list[FlopMatch], rtext: str, gtext: str,
                 prelude: list[str], rns: str, gns: str, probe_ns: str) -> list[str]:
    """Both models and their state map, shared by all refinement rounds."""
    imports: list[str] = []
    body: list[str] = []
    for text in (rtext, gtext):
        for line in text.splitlines():
            if line.startswith("import "):
                if line not in imports:
                    imports.append(line)
            else:
                body.append(line)
    lines = ["/- asiclib: shared model for reachable-state proof probes. Do not edit. -/"]
    lines += imports + ["import ASIClib.Invariant", ""]
    lines += _PROBE_OPTIONS
    lines += body
    lines += [f"namespace {probe_ns}", "", "open ASIClib", ""]
    lines += list(prelude)
    paths = _rtl_paths(rtl)
    widths = {v.name: v.width for v in rtl.states}
    lines += [f"def abs (s : {rns}.State) : {gns}.State :=",
              emit_lean._record([(m.field, _expr(rtl, m, paths, widths)) for m in matches],
                                f"{gns}.State"), ""]
    return lines + [f"end {probe_ns}", ""]


def _probe_lemma(eqs: list[str], name: str, rns: str, gns: str,
                unfold: str) -> list[str]:
    """A batch of the equivalence obligations `emit_map_equiv` checks under `inv`."""
    pre = "inv s = true → "
    # Unroll priority muxes and keep the SAT diagnostic from failed equalities.
    closer = "first | with_reducible rfl | inv_decide"
    if len(eqs) == 1:
        return [f"theorem {name} (s : {rns}.State) (i : {gns}.Input) :",
                f"    {pre}{eqs[0]} := by", f"  model_reduce [{unfold}]", "  intro h",
                f"  {closer}", ""]
    return [f"theorem {name} (s : {rns}.State) (i : {gns}.Input) :",
            f"    {pre}" + " ∧\n    ".join(eqs) + " := by", f"  model_reduce [{unfold}]",
            "  intro h", "  refine ⟨" + ", ".join("?_" for _ in eqs) + "⟩",
            f"  all_goals {closer}", ""]


def _probe_obligations(rtl: Model, matches: list[FlopMatch], rtext: str, gtext: str,
                       rdefs: list[str], gdefs: list[str], prelude: list[str],
                       unfold_extra: tuple[str, ...], inv_body: str, rns: str, gns: str,
                       ns: str, workdir, round_index: int,
                       timeout: float = 7200) -> tuple[list[str], dict[str, set[int]], list[str]]:
    """Check the step and output obligations under `inv` in small Lean files.

    Returns `(failing group files, counterexample assignments, report lines)`.
    Assignments from `bv_decide`, including potentially spurious ones, only
    guide candidate selection. The final proof checks every obligation."""
    from asiclib import lean_worker, tools
    work = Path(workdir).resolve() / "invariant"
    work.mkdir(parents=True, exist_ok=True)
    probe_ns = f"{rns}.Probe"
    # Decoder definitions live in the probe namespace rather than the bundle's.
    extra = [f"{probe_ns}.{n[len(ns) + 1:]}" if n.startswith(ns + ".") else n
             for n in unfold_extra]
    unfold = ", ".join(["abs", "inv"] + list(rdefs) + list(gdefs) + extra)
    chunks = _group_chunks(matches)
    skipped = max(0, len(chunks) - MAX_PROBE_GROUPS) if MAX_PROBE_GROUPS > 0 else 0
    if skipped:
        chunks = chunks[:MAX_PROBE_GROUPS]
    groups: list[tuple[str, list[str]]] = []
    outputs = [s.name for s, _ in rtl.outputs]
    if outputs:
        out_map = emit_lean.field_paths(outputs)
        eqs = [f"({rns}.out s i).{out_map[name]} = ({gns}.out (abs s) i).{out_map[name]}"
               for name in outputs]
        groups.append(("outputs", eqs))
    for index, chunk in chunks:
        eqs = [f"(abs ({rns}.next s i)).{m.path} = ({gns}.next (abs s) i).{m.path}"
               for m in chunk]
        groups.append((str(index), eqs))
    if not groups:
        return [], {}, []

    lean_root = tools.lean_root()
    use_worker = lean_worker.available(lean_root)
    prefix: list = []
    env_path = ""
    if not use_worker:
        if tools.is_run_patched():
            prefix = [tools.require("lake"), "env", "lean"]
        else:
            prefix, env_path = tools.lean_env(lean_root)
            prefix = list(prefix)
    module = "ASIClibNetlistProbeModel"
    model_src = work / f"{module}.lean"
    model_text = ""
    if round_index == 0 or use_worker or not model_src.is_file():
        model_text = (model_src.read_text(encoding="utf-8")
                      if round_index > 0 and model_src.is_file()
                      else "\n".join(_probe_model(rtl, matches, rtext, gtext, prelude, rns, gns, probe_ns)))
    lean_path = os.pathsep.join(filter(None, [str(work), env_path, os.environ.get("LEAN_PATH")]))
    if round_index == 0 and not use_worker:
        model_src.write_text(model_text, encoding="utf-8")
        try:
            compiled = tools.run([*prefix, "-R", work,
                                  "-o", model_src.with_suffix(".olean"), model_src],
                                 lean_root, timeout=timeout,
                                 env_overrides={"LEAN_PATH": lean_path})
            compiled_ok, compiled_out = compiled.returncode == 0, compiled.stdout
        except (OSError, TimeoutExpired) as exc:
            return [model_src.name], {}, [f"{model_src.name}: {exc}"]
        model_src.with_suffix(".log").write_text(compiled_out, encoding="utf-8")
        if not compiled_ok:
            return [model_src.name], {}, [f"{model_src.name}: compilation failed; see its log"]

    header = [f"import {module}", ""] + _PROBE_OPTIONS + [
        f"namespace {probe_ns}", "", "open ASIClib", "",
        f"def inv (s : {rns}.State) : Bool :=", f"  {inv_body}", "",
    ]
    files: list[Path] = []
    texts: dict[Path, str] = {}
    for group, eqs in groups:
        src = work / f"Probe{round_index}_{group}.lean"
        # Lean emits diagnostics after each theorem. Smaller batches retain
        # completed counterexamples even if a later obligation times out.
        lines = list(header)
        batch_size = 8
        for start in range(0, len(eqs), batch_size):
            batch = eqs[start:start + batch_size]
            lines += _probe_lemma(batch, f"probe{group}_{start}", rns, gns, unfold)
        texts[src] = "\n".join(lines + [f"end {probe_ns}", ""])
        src.write_text(texts[src], encoding="utf-8")
        files.append(src)

    results: list[tuple[Path, CompletedProcess]] | None = None
    if use_worker:
        if round_index == 0:
            model_src.write_text(model_text, encoding="utf-8")
        n_batches = min(max(1, PROBE_WORKERS), len(files))
        batches = [files[b::n_batches] for b in range(n_batches)]

        def run_batch(item: tuple[int, list[Path]]):
            bidx, batch_files = item
            base_step = {
                "file": str(model_src),
                "source": model_text,
                "module_name": module,
                "warning_as_error": False,
                "olean_out": str(model_src.with_suffix(".olean"))
                if round_index == 0 and bidx == 0 else None,
            }
            children = [{
                "file": str(src),
                "source": texts[src],
                "module_name": src.stem,
                "warning_as_error": False,
                "olean_out": None,
            } for src in batch_files]
            batch_timeout = min(timeout, PROBE_TIMEOUT * max(1, len(batch_files)))
            command = ["asiclib-worker", f"batch{bidx}"]
            try:
                fan = lean_worker.check_fanout(base_step, children, timeout=batch_timeout, root=lean_root)
            except TimeoutExpired as exc:
                output = exc.stdout or ""
                if isinstance(output, bytes):
                    output = output.decode("utf-8", errors="replace")
                msg = f"{output}\n{exc}"
                return True, "", [(src, CompletedProcess(command, 1, msg)) for src in batch_files]
            except OSError as exc:
                return True, "", [(src, CompletedProcess(command, 1, str(exc))) for src in batch_files]
            if fan is None:
                return None
            base_ok, base_out, child_results = fan
            out_pairs = [(src, CompletedProcess(command, 0 if ok else 1, out))
                         for src, (ok, out) in zip(batch_files, child_results)]
            return base_ok, base_out, out_pairs

        with ThreadPoolExecutor(max_workers=n_batches) as pool:
            batch_outs = list(pool.map(run_batch, enumerate(batches)))
        if all(b is not None for b in batch_outs):
            if round_index == 0:
                model_src.with_suffix(".log").write_text(batch_outs[0][1], encoding="utf-8")
            for base_ok, base_out, _ in batch_outs:
                if not base_ok:
                    model_src.with_suffix(".log").write_text(base_out, encoding="utf-8")
                    return [model_src.name], {}, [f"{model_src.name}: compilation failed; see its log"]
            by_file: dict[Path, CompletedProcess] = {}
            for _, _, pairs in batch_outs:
                for src, res in pairs:
                    src.with_suffix(".log").write_text(res.stdout, encoding="utf-8")
                    by_file[src] = res
            results = [(src, by_file[src]) for src in files]

    if results is None:
        if not prefix:
            if tools.is_run_patched():
                prefix = [tools.require("lake"), "env", "lean"]
            else:
                prefix, env_path = tools.lean_env(lean_root)
                prefix = list(prefix)
                lean_path = os.pathsep.join(filter(None, [str(work), env_path, os.environ.get("LEAN_PATH")]))
        if round_index == 0 and use_worker and not model_src.with_suffix(".olean").is_file():
            model_src.write_text(model_text, encoding="utf-8")
            compiled = tools.run([*prefix, "-R", work,
                                  "-o", model_src.with_suffix(".olean"), model_src],
                                 lean_root, timeout=timeout,
                                 env_overrides={"LEAN_PATH": lean_path})
            model_src.with_suffix(".log").write_text(compiled.stdout, encoding="utf-8")
            if compiled.returncode != 0:
                return [model_src.name], {}, [f"{model_src.name}: compilation failed; see its log"]

        def one(src: Path):
            command = [*prefix, src]
            try:
                result = tools.run(command, lean_root,
                                   timeout=min(timeout, PROBE_TIMEOUT),
                                   env_overrides={"LEAN_PATH": lean_path})
            except TimeoutExpired as exc:
                output = exc.stdout or ""
                if isinstance(output, bytes):
                    output = output.decode("utf-8", errors="replace")
                result = CompletedProcess(command, 1, f"{output}\n{exc}")
            except OSError as exc:
                result = CompletedProcess(command, 1, str(exc))
            src.with_suffix(".log").write_text(result.stdout, encoding="utf-8")
            return src, result

        with ThreadPoolExecutor(max_workers=max(1, PROBE_WORKERS)) as pool:
            results = list(pool.map(one, files))
    failing, report = [], []
    cex: dict[str, set[int]] = defaultdict(set)
    if skipped:
        report.append(f"probe limit: {skipped} groups left to the final bundle")
    for src, res in results:
        if res.returncode == 0 and "error" not in res.stdout:
            continue
        failing.append(src.name)
        found = counterexamples(res.stdout)
        for path, assigned in found.items():
            cex[path].update(assigned)
        first = next((ln.strip() for ln in res.stdout.splitlines()
                      if ": error" in ln or "timed out" in ln), res.stdout.strip())
        report.append(f"{src.name}: FAILED ({sum(map(len, found.values()))} RTL register value(s) in "
                      f"counterexamples) {first[:160]}")
    return failing, dict(cex), report


def _state_paths(rtl: Model, paths: dict[str, str] | None = None) -> dict[str, str]:
    paths = paths if paths is not None else _rtl_paths(rtl)
    return {paths[v.name]: v.name for v in rtl.states}


def _guidance_candidates(rtl: Model, cex: dict[str, set[int]],
                         values: dict[str, set[int]] | None,
                         known: set[str]) -> list[Candidate]:
    """Value-set candidates for the registers a failed equivalence obligation's
    counterexample assigns a value the trace never saw, and registers sharing
    their leaf name (the other lanes of a replicated unit)."""
    if not VALUE_SETS_ENABLED or not cex or not values:
        return []
    fpaths = _rtl_paths(rtl)
    paths = _state_paths(rtl, fpaths)
    by_name = {v.name: v for v in rtl.states}
    by_suffix: dict[str, list] = defaultdict(list)
    for v in rtl.states:
        by_suffix[v.name.rsplit("__", 1)[-1]].append(v)
    out: list[Candidate] = []
    seen = set(known)

    def add(v, assigned: set[int] | None) -> None:
        if len(out) >= MAX_GUIDED_PER_ROUND:
            return
        width = v.width
        reach = values.get(v.name) or set()
        if not reach or len(reach) >= 1 << width:
            return
        if assigned is not None and assigned <= reach:
            return  # a value set cannot exclude any of the observed assignments
        new: list[Candidate] = []
        if width <= VALUE_SET_GUIDED_WIDTH and len(reach) <= VALUE_SET_MAX_CARD:
            new.append(_valueset_candidate(rtl, v.name, reach, width, "value", fpaths))
        if width > VALUE_SET_MAX_WIDTH:
            bc = _constant_bit_candidate(rtl, v.name, reach, width, fpaths)
            if bc is not None:
                new.append(bc)
        for c in new:
            if c.desc not in seen and len(out) < MAX_GUIDED_PER_ROUND:
                seen.add(c.desc)
                out.append(c)

    for path, assigned in cex.items():
        reg = paths.get(path)
        if reg is None:
            continue
        add(by_name[reg], assigned)
        for v in by_suffix.get(reg.rsplit("__", 1)[-1], []):
            if v.name != reg:
                add(v, None)
    return out


def _needs_guidance(rtl: Model, matches: list[FlopMatch],
                    values: dict[str, set[int]] | None) -> bool:
    """Whether there is a register whose reachable set is proper but too wide
    for a proactive candidate (9..`VALUE_SET_GUIDED_WIDTH` bits). Then the
    equivalence probes are worth running even with no candidate yet."""
    if not VALUE_SETS_ENABLED or not values:
        return False
    covered = {reg for reg, _ in _covered_bits(rtl, matches)}
    return any(v.name in covered and VALUE_SET_MAX_WIDTH < v.width <= VALUE_SET_GUIDED_WIDTH
               and 0 < len(values.get(v.name, ())) <= VALUE_SET_MAX_CARD for v in rtl.states)


def _search_invariant(rtl: Model, matches: list[FlopMatch], tra: Traces,
                      values: dict[str, set[int]] | None, rtext: str, gtext: str,
                      rdefs: list[str], gdefs: list[str], prelude: list[str],
                      unfold_extra: tuple[str, ...], rns: str, gns: str, ns: str,
                      workdir, probe: bool, timeout: float = 7200,
                      gate: Model | None = None, cache: dict | None = None
                      ) -> tuple[list[Candidate], list[str]]:
    """Propose, Houdini-filter, then probe the equivalence obligations and feed
    their counterexamples back as value-set candidates. Bounded by
    `MAX_SEARCH_ROUNDS`; every candidate is still Lean-proved.

    With `gate` and an SMT solver installed (`EXTERNAL_SMT`), Houdini and the
    probes run on the solver; a model or candidate the SMT encoding does not
    support falls back to the Lean files. With `cache`, the SMT probe records
    the obligations that hold with no invariant at all
    (`cache["needed_inv_clauses"]`, key -> `[]`)."""
    cands = invariant_candidates(rtl, matches, tra, values)
    base: list[Candidate] = []
    tested: set[str] = set()
    report: list[str] = []
    probe = probe and VALUE_SETS_ENABLED and (
        bool(cands) or PROBE_EMPTY or _needs_guidance(rtl, matches, values))
    solver_info = smt_cec.find_smt_solver() if (EXTERNAL_SMT and gate is not None) else None
    use_smt = solver_info is not None
    lean_round = 0  # the Lean probes name their files by round; the shared model is built in round 0

    def smt_ok(items: list[Candidate]) -> bool:
        return use_smt and all(callable(getattr(c, "smt", None)) for c in items)

    def fall_back(what: str, exc: BaseException) -> None:
        nonlocal use_smt
        use_smt = False
        report.append(f"{what} on {solver_info[0]} unavailable ({exc}); using Lean")

    for rnd in range(MAX_SEARCH_ROUNDS + 1):
        fresh = [c for c in cands if c.desc not in tested]
        if fresh:
            alive = None
            engine = "Lean"
            if smt_ok(base + fresh):
                try:
                    alive = smt_cec.smt_houdini(rtl, fresh, base=tuple(base), timeout=timeout)
                    engine = solver_info[0]
                except (Unsupported, ASIClibError, OSError) as exc:
                    fall_back("Houdini", exc)
            if alive is None:
                alive = _houdini(rns, rtext, rdefs, fresh, workdir, ns,
                                 timeout=timeout, base=tuple(base))
            tested |= {c.desc for c in fresh}
            base += [c for c in alive if c.desc not in {b.desc for b in base}]
            where = "on the RTL model" if engine == "Lean" else f"on the RTL model ({engine})"
            report.append(f"round {rnd}: {len(fresh)} candidate(s) {where}, "
                          f"{len(alive)} kept; invariant now {len(base)} constraint(s)")
        if not probe or rnd >= MAX_SEARCH_ROUNDS:
            break
        result = None
        if smt_ok(base):
            try:
                failing, cex, logs, needed = smt_cec.smt_probe_obligations(
                    rtl, gate, matches, base=tuple(base), timeout=timeout)
                result = (failing, cex, logs)
                if cache is not None:
                    cache["needed_inv_clauses"] = needed
                tag = f"round {rnd} ({solver_info[0]})"
            except (Unsupported, ASIClibError, OSError) as exc:
                fall_back("equivalence probes", exc)
        if result is None:
            result = _probe_obligations(
                rtl, matches, rtext, gtext, rdefs, gdefs, prelude, unfold_extra,
                _conjunction(base) or "true", rns, gns, ns, workdir, lean_round, timeout)
            lean_round += 1
            tag = f"round {rnd}"
        failing, cex, logs = result
        report.append(f"{tag}: {len(failing)} equivalence probe(s) failed; "
                      f"{sum(map(len, cex.values()))} RTL register value(s) in counterexamples")
        report += logs
        if not failing:
            break
        new = _guidance_candidates(rtl, cex, values, tested)
        report.append(f"{tag}: {len(new)} counterexample-guided candidate(s)")
        if not new:
            break
        cands += new
    return base, report


def _flop_defs(rtl: Model, matches: list[FlopMatch], rns: str,
               ens: str) -> tuple[list[str], list[str]]:
    """One Lean definition per flop holding a function of RTL state (a decoder
    `R == k`, or a probed net), plus the names a proof must unfold."""
    prelude: list[str] = []
    unfold: list[str] = []
    seen: set[str] = set()
    paths = _rtl_paths(rtl)
    widths = {v.name: v.width for v in rtl.states}
    for m in matches:
        if m.decoder is not None:
            if not m.defname:
                reg, k = m.decoder
                width = widths[reg]
                path = paths[reg]
                m.defname = f"dec_{len(seen)}"
                prelude += [f"/-- The decoder `{reg} == {k}`: a one-hot flop left by an FSM "
                            f"re-encoding. -/",
                            f"def {m.defname} (s : {rns}.State) : BitVec 1 :=",
                            f"  (ASIClib.Cells.ofBool 1 (s.{path} == {k}#{width}))", ""]
                unfold += [f"{ens}.{m.defname}"]
            seen.add(m.defname)
            continue
        if not m.defname or m.net is None or m.defname in seen:
            continue
        seen.add(m.defname)
        lines, defs = emit_lean.probe_def(rtl, m.defname, Ref(m.net[0], m.net[1]), m.net[2],
                                          state_ty=f"{rns}.State")
        prelude += lines
        unfold += [f"{ens}.{d}" for d in defs]
    return prelude, unfold


def build_pair(design: Design, name: str | None = None, workdir=None):
    if design.clock_relations:
        raise ASIClibError("clock ratios ([clock] related) are not supported in netlist equivalence yet")
    # memory read registers stay flip-flops, as in a netlist whose ROMs became logic
    # the two elaborations write distinct files (design.json/elaborate.* vs netlist.*)
    with ThreadPoolExecutor(max_workers=2) as pool:
        rtl_f = pool.submit(elaborate, replace(design, cuts=[]), workdir, read_dff=False)
        gate_f = pool.submit(elaborate_netlist, design, workdir)
        rtl_net, gate_net = rtl_f.result(), gate_f.result()
    rtl = build(rtl_net, design, name)
    gate = build(gate_net, design, rtl.name)
    if gate.memories:
        raise ASIClibError("the netlist has memories; macros must be declared as blackboxes")
    check_io(rtl, gate)
    return rtl, rtl_net, gate, gate_net


def _cutpoint_reg_support(rtl: Model, gate: Model, matches: list[FlopMatch],
                          cps) -> dict[int, frozenset[str]]:
    """Per cutpoint, the RTL registers its two sides read: the RTL net's cone and
    the gate net's cone, a gate flop standing for the registers its match reads
    (the same reading as `cutpoints.compute_cone_reg_support`)."""
    empty: frozenset[str] = frozenset()
    rtl_support = cutpoints._node_support(rtl, lambda s: frozenset({s}))

    def match_regs(m: FlopMatch) -> frozenset[str]:
        if m.decoder is not None:
            return frozenset({m.decoder[0]})
        if m.net is not None:
            if m.net[0] == "w" and m.net[1] in rtl_support:
                return rtl_support[m.net[1]]
            if m.net[0] == "s":
                return frozenset({m.net[1]})
        return frozenset({m.reg})

    abs_regs = {m.field: match_regs(m) for m in matches}
    gate_support = cutpoints._node_support(gate, lambda s: abs_regs.get(s, empty))
    return {cp.index: rtl_support.get(cp.rtl_node, empty) | gate_support.get(cp.gate_node, empty)
            for cp in cps}


def _cutpoint_plan(rtl: Model, gate: Model, matches: list[FlopMatch], tra: Traces,
                   invariants: list[Candidate], clause_regs: list[frozenset[str]],
                   rns: str, gns: str, ens: str, unfold_base: list[str]):
    """Propose cutpoints from the value trace, confirm them (and pick the ones each
    target cone can use) with the SMT solver, and emit the kept ones.

    Returns `(lines, defs, cone_cutpoints, report)`, or None when no cutpoint is
    worth emitting. Only cutpoints a target uses, and the cutpoints their lemmas
    depend on, are emitted; Lean re-proves every one."""
    cps, wgroups, per_cone = cutpoints.propose_cutpoints(rtl, gate, matches, tra)
    if not cps or not per_cone:
        return None
    _, safe = smt_cec.smt_verify_cutpoints(rtl, gate, matches, cps, base=invariants,
                                           target_cones=per_cone, word_groups=wgroups)
    by_index = {cp.index: cp for cp in cps}
    used: set[int] = set()
    todo = [k for ks in safe.values() for k in ks]
    while todo:
        k = todo.pop()
        if k not in used:
            used.add(k)
            todo.extend(by_index[k].deps)
    kept_cps = [cp for cp in cps if cp.index in used]
    if not kept_cps:
        return None
    kept_ids = {cp.index for cp in kept_cps}
    kept_wgroups = [g for g in wgroups if set(g.bit_cutpoints).issubset(kept_ids)]
    inv_clauses_by_cp: dict[int, list[int]] = {}
    if invariants:
        support = _cutpoint_reg_support(rtl, gate, matches, kept_cps)
        inv_clauses_by_cp = {k: cuts.filter_inv_clauses(regs, clause_regs)
                             for k, regs in support.items()}
    lines, defs, cp_info, word_def = cutpoints.emit_cutpoint_section(
        rtl, gate, rns, gns, ens, kept_cps, kept_wgroups, unfold_base,
        inv_present=bool(invariants), inv_clauses_by_cp=inv_clauses_by_cp)
    harg = " h" if invariants else ""
    cone_cutpoints: dict[str, tuple[list[str], list[str], list[str]]] = {}
    for key, indices in safe.items():
        if not indices:
            continue
        calls = [f"{cp_info[k][0]} s i{harg}" for k in indices]
        chosen = set(indices)
        words = [f"{word_def[g.rtl_node]} s i" for g in kept_wgroups
                 if set(g.bit_cutpoints) <= chosen]
        cone_cutpoints[key] = (calls, list(unfold_base), words)
    if not cone_cutpoints:
        return None
    report = f"cutpoints: {len(kept_cps)} confirmed across {len(cone_cutpoints)} cone(s)"
    return lines, defs, cone_cutpoints, report


def generate(rtl: Model, rtl_net: Netlist, gate: Model, gate_net: Netlist, rns: str,
             manifest_name: str = "", rmod: str | None = None, gmod: str | None = None,
             matches: list[FlopMatch] | None = None, design: Design | None = None,
             workdir=None, cache: dict | None = None, search_steps: bool = False) -> Generated:
    """The RTL model, the netlist model and the equivalence (`rtl_eq_netlist`).

    With `search_steps`, the invariant search checks step and output
    obligations and uses the counterexamples to propose value-set candidates.
    `prove` enables it. The invariant is emitted clause by clause, and each
    step/output lemma only receives the clauses its cone's registers reach
    (none at all where the SMT probe showed the obligation holds without the
    invariant). Large cones get SMT-confirmed cutpoints (`CUTPOINTS_ENABLED`)."""
    gns, ens = f"{rns}.Netlist", f"{rns}.NetlistEq"
    if matches is None:
        matches = match_flops(rtl, rtl_net, gate, gate_net, design, workdir, cache)
    cache = cache if cache is not None else {}
    rtext, rdefs = emit_lean.emit_full(rtl, rns, manifest_name)
    gtext, gdefs = emit_lean.emit_full(gate, gns, manifest_name, io_alias=rns,
                                       imports=(rmod,) if rmod else ())
    prelude, unfold = _flop_defs(rtl, matches, rns, ens)
    invariants: list[Candidate] = []
    traced = design is not None and cache.get("traces") is not None
    if traced:
        values, trace_notes = _rich_values(rtl, design, workdir, cache)
        with (nullcontext(workdir) if workdir else tempfile.TemporaryDirectory(
                prefix="asiclib-invariant-")) as invariant_work:
            invariants, report = _search_invariant(
                rtl, matches, cache["traces"], values, rtext, gtext, rdefs, gdefs,
                prelude, tuple(unfold), rns, gns, ens, invariant_work, search_steps,
                gate=gate, cache=cache)
        cache["invariant_report"] = trace_notes + report
    inv_count = len(invariants)
    all_regs = frozenset(v.name for v in rtl.states)
    clause_regs = [c.regs or all_regs for c in invariants]
    reg_support = cutpoints.compute_cone_reg_support(rtl, gate, matches)
    inv_clauses = None
    cone_inv_clauses: dict[str, list[int]] | None = None
    if invariants:
        inv_clauses = [(c.text("s"), c.text(f"({rns}.next s i)"), regs)
                       for c, regs in zip(invariants, clause_regs)]
        needed_map = cache.get("needed_inv_clauses") or {}
        cone_inv_clauses = {}
        for key, regs in reg_support.items():
            if needed_map.get(key) == []:
                cone_inv_clauses[key] = []  # the solver proved it with no invariant
            else:
                cone_inv_clauses[key] = cuts.filter_inv_clauses(regs, clause_regs)

    cp_lines: list[str] = []
    cp_defs: list[str] = []
    cone_cutpoints: dict[str, tuple[list[str], list[str], list[str]]] = {}
    if CUTPOINTS_ENABLED and traced and smt_cec.find_smt_solver() is not None:
        unfold_base = ["abs"] + list(rdefs) + list(gdefs) + list(unfold)
        try:
            plan = _cutpoint_plan(rtl, gate, matches, cache["traces"], invariants, clause_regs,
                                  rns, gns, ens, unfold_base)
        except (Unsupported, ASIClibError, OSError) as exc:
            plan = None
            cache.setdefault("invariant_report", []).append(f"cutpoints: skipped ({exc})")
        if plan is not None:
            cp_lines, cp_defs, cone_cutpoints, cp_report = plan
            cache.setdefault("invariant_report", []).append(cp_report)

    rpaths = _rtl_paths(rtl)
    rwidths = {v.name: v.width for v in rtl.states}
    flipped = sum(m.inverted for m in matches)
    exprs = sum(m.defname is not None for m in matches)
    noun = "constraint" if inv_count == 1 else "constraints"
    inv_note = (f"; {inv_count} register {noun} hold on reachable states" if invariants else "")
    parts = cuts._map_equiv_parts(
        gate, gns, rtl, rns, [(m.field, m.path, _expr(rtl, m, rpaths, rwidths), "reg") for m in matches], gdefs, rdefs,
        tuple(x for x in (rmod, gmod) if x), ens,
        f"the RTL equals its gate-level netlist ({len(matches)} flops, {flipped} stored inverted, "
        f"{exprs} holding a function of RTL state{inv_note})",
        ("rtl_eq_netlist", "netlist_eq_rtl"),
        "The netlist state of an RTL state: each flop is one RTL register bit (inverted where "
        "synthesis stored it so), an input-free RTL net, or a decoder of an RTL register (a "
        "re-encoded FSM); a function of the state.",
        "**The RTL equals its gate-level netlist**: equal outputs under every stimulus, from power-on.",
        init_ok=init_matches(rtl, gate, matches), ons=rns, prelude=prelude,
        unfold_extra=tuple(unfold), inv=_conjunction(invariants) if invariants else None,
        inv_doc=(f"The {inv_count} RTL register {noun} that synthesis's merging and re-encoding "
                 f"needs (they hold on reachable states, not on every state). Lean re-proves them "
                 f"inductive in `inv_init`/`inv_step` below.") if invariants else "",
        inv_clauses=inv_clauses, cone_inv_clauses=cone_inv_clauses, cone_reg_support=reg_support,
        cutpoints_prelude=cp_lines, cutpoints_unfold=tuple(cp_defs),
        cone_cutpoints=cone_cutpoints or None)
    return Generated(rtl, gate, rtext, gtext, parts.single_file(), parts)


def prove(design: Design, workdir=None, matches: list[FlopMatch] | None = None
          ) -> tuple[list[FlopMatch], ProofResult]:
    from asiclib import lean_worker
    rtl, rtl_net, gate, gate_net = build_pair(design, None, workdir)
    cache: dict = {}
    if matches is None:
        matches = match_flops(rtl, rtl_net, gate, gate_net, design, workdir, cache)
    if "traces" not in cache:
        cache["traces"] = _run_traces(rtl, gate, {}, design, workdir)
    bad = check_matches(matches, rtl, cache)
    if bad:
        m = bad[0]
        traced = len(cache["traces"].rt)
        msg = (f"{len(bad)} netlist flop(s) disagree with their proposed RTL value over {traced} "
               f"cycles (the value trace pre-check), e.g. {m.field} vs {m.reg}"
               + (f" bit {m.bit}" if m.net is None and m.decoder is None else "")
               + ": the proposed state map disagrees on the trace")
        return matches, ProofResult(False, len(matches), len(rtl.outputs), 0.0, msg, "rtl_eq_netlist",
                                    "flops")
    rns = f"GlCheck.{rtl.name}"
    gns, ens = f"{rns}.Netlist", f"{rns}.NetlistEq"
    g = generate(rtl, rtl_net, gate, gate_net, rns, matches=matches,
                 design=design, workdir=workdir, cache=cache, search_steps=True)
    init_ok = init_matches(rtl, gate, matches)
    has_inv = "\ndef inv (" in g.eq_text
    from_pre = f"{ens}.inv c0 = true → " if has_inv else ""
    checks = [(f"{ens}.rtl_eq_netlist_from",
               f"∀ (c0 : {rns}.State), {from_pre}ASIClib.BoundedRefines {rns}.machine c0 {gns}.machine ({ens}.abs c0) ASIClib.noPrem")]
    if init_ok:
        checks += [
            (f"{ens}.rtl_eq_netlist",
             f"ASIClib.BoundedRefines {rns}.machine {rns}.init {gns}.machine {gns}.init ASIClib.noPrem"),
            (f"{ens}.netlist_eq_rtl",
             f"ASIClib.BoundedRefines {gns}.machine {gns}.init {rns}.machine {rns}.init ASIClib.noPrem"),
        ]
    audit_lines = [audit.audit_line(thm, expected_type=ty) for thm, ty in checks]
    with tempfile.TemporaryDirectory(prefix="asiclib-gl-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        sharded = g.sharded("GlCheck")
        if sharded is not None:
            base, shards, final = sharded
            ok, dt, log = parallel_proof.run_sharded_lean(
                "GlCheck", base, shards, add_audit(final, audit_lines), work, timeout=7200)
        else:
            src = work / "GlCheck.lean"
            text = add_audit(bundle(g), audit_lines)
            src.write_text(text, encoding="utf-8")
            t0 = time.monotonic()
            ok, log = lean_worker.check(src, text, module_name="GlCheck", warning_as_error=True,
                                        timeout=7200, raise_on_timeout=True)
            dt = time.monotonic() - t0
    axioms: list[str] = []
    if ok:
        ar = audit.parse_audit(log, [thm for thm, _ in checks])
        if not ar.ok:
            ok = False
            log = f"{ar.error}\n{log}"
        axioms = ar.axioms
    report = cache.get("invariant_report") or []
    notes = "\n".join(f"  invariant: {line}" for line in report)
    label = "rtl_eq_netlist" if init_ok else "rtl_eq_netlist_from"
    return matches, ProofResult(ok, len(matches), len(rtl.outputs), dt, log, label,
                                "flops", notes=notes, axioms=axioms)
