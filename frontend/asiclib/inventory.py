"""What a design is made of, against what ASIClib can (or will) model.

The inventory is the first thing to run on a new design. It lists every cell
kind after the normalising elaboration, the registers, memories, clock
domains and blackboxes, and classifies each cell kind by the milestone that
covers it. A design is "ready" when nothing lands in a later bucket: `asiclib gen`
then models all of it.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field

from asiclib.netlist import Module, Netlist

# Word-level combinational cells: Lean semantics in `ASIClib.Cells`.
COMBINATIONAL = frozenset("""
$not $pos $neg $and $or $xor $xnor
$reduce_and $reduce_or $reduce_xor $reduce_xnor $reduce_bool
$logic_not $logic_and $logic_or
$shl $shr $sshl $sshr $shift $shiftx
$lt $le $eq $ne $eqx $nex $ge $gt
$add $sub $mul $div $mod $divfloor $modfloor $pow
$mux $pmux $bmux $demux $bwmux $concat $slice $lut $sop
""".split())

# Edge-triggered flip-flops, with level-sensitive asynchronous controls: reset
# (`$adff`), per-bit set/clear (`$dffsr`, `$dffsre`) and load (`$aldff`, `$aldffe`).
REGISTERS = frozenset({"$dff", "$adff", "$dffsr", "$dffsre", "$aldff", "$aldffe"})

# Level-sensitive latches (`$dlatch`, `$adlatch`): a register in the clock-event
# model, on a gated clock or as a general transparent latch (M6). Set/reset
# latches (`$dlatchsr`, and `$sr` with no enable) are general latches only.
LATCHES = frozenset({"$dlatch", "$adlatch", "$dlatchsr", "$sr"})

# Word-level memories (`$mem_v2`; `$mem` needs `memory_collect`).
MEMORIES = frozenset({"$mem_v2", "$mem"})

# Embedded assertions and formal-only cells: the tier-1 property source.
FORMAL = frozenset("""
$assert $assume $cover $live $fair $check
$anyconst $anyseq $allconst $allseq $anyinit $initstate
""".split())

# Need a later milestone: global-clock flops, FSM cells, ...
LATER = {
    "$ff": "global-clock flop (formal designs)",
    "$fsm": "extracted FSM (do not run fsm passes)",
    "$tribuf": "tri-state buffer (4-state mode)",
    "$print": "simulation print (ignored by the model)",
}

# Fine-grained gate cells (`$_AND_`, `$_DFF_P_`, ...) appear in gate-level
# netlists: the equivalence-checking milestone.
GATE_PREFIX = "$_"


def classify(kind: str) -> str:
    if kind in COMBINATIONAL:
        return "combinational"
    if kind in REGISTERS or kind in LATCHES:
        return "register"
    if kind in MEMORIES:
        return "memory"
    if kind in FORMAL:
        return "formal"
    if kind.startswith(GATE_PREFIX):
        return "gate"
    if kind in LATER:
        return "later"
    if kind.startswith("$"):
        return "unknown"
    return "instance"


@dataclass
class ModuleReport:
    name: str
    inputs: dict[str, int]
    outputs: dict[str, int]
    inouts: dict[str, int]
    cells: Counter
    register_bits: int
    registers: int
    memories: list[tuple[str, int, int]]
    clocks: list[tuple]
    async_resets: list[tuple]
    instances: dict[str, str]
    issues: list[str] = field(default_factory=list)
    gated_latches: Counter = field(default_factory=Counter)
    declared_blackboxes: dict[str, int] = field(default_factory=dict)  # `[blackboxes]` kind -> instances
    issue_origins: dict[str, str] = field(default_factory=dict)  # issue -> first offending cell's Yosys `src`


def _module_report(netlist: Netlist, module: Module, gates: dict | None = None,
                   declared_bits: set | None = None) -> ModuleReport:
    cells = Counter(cell.type for cell in module.cells.values())
    gates = gates or {}
    declared_bits = declared_bits or set()
    # a gated clock is its gate's input clock, with an enable (M6)
    root = {}
    for cell in module.cells.values():
        spec = gates.get(cell.type)
        if spec and spec["gated"] in cell.connections and spec["clock"] in cell.connections:
            root[cell.connections[spec["gated"]]] = cell.connections[spec["clock"]]
    clocks, resets = [], []
    register_bits = registers = 0
    memories = []
    instances = {}
    issues = []
    origins: dict[str, str] = {}
    gated_latches: Counter = Counter()
    for cell in module.cells.values():
        before = len(issues)
        try:
            kind = "instance" if cell.type in netlist.modules else classify(cell.type)
            if kind == "register":
                registers += 1
                register_bits += len(cell.connections.get("Q", ()))
                if cell.type in LATCHES:
                    if cell.connections.get("EN") in root:
                        if cell.type == "$dlatchsr":
                            issues.append(f"{cell.type}: set/reset latch on a gated clock")
                        elif cell.param("EN_POLARITY"):
                            gated_latches[cell.type] += 1
                        else:
                            issues.append(f"{cell.type}: latch transparent while a gated clock is low")
                    elif len(declared_bits) > 1:
                        issues.append(f"{cell.type}: general level-sensitive latch in a multi-clock design")
                    continue
                clk = cell.connections.get("CLK")
                clock = (root.get(clk, clk), cell.param("CLK_POLARITY"))
                if clock not in clocks:
                    clocks.append(clock)
                async_pins = {"$adff": ("ARST",), "$dffsr": ("SET", "CLR"), "$dffsre": ("SET", "CLR"),
                              "$aldff": ("ALOAD",), "$aldffe": ("ALOAD",)}.get(cell.type, ())
                for pin in async_pins:  # each distinct (net, polarity) asynchronous control
                    arst = (cell.connections.get(pin), cell.param(f"{pin}_POLARITY"))
                    if arst not in resets:
                        resets.append(arst)
            elif kind == "memory":
                memories.append((cell.name, cell.param("SIZE"), cell.param("WIDTH")))
            elif kind == "instance":
                target = netlist.modules.get(cell.type)
                instances[cell.name] = cell.type
                if target is None:
                    issues.append(f"instance {cell.name} of undefined module {cell.type}")
            elif kind == "later":
                issues.append(f"{cell.type}: {LATER[cell.type]}")
            elif kind == "unknown":
                issues.append(f"{cell.type}: unknown internal cell")
        finally:  # also after `continue`: remember where each new issue comes from
            src = str(cell.attributes.get("src", "")).split("|")[0]
            for issue in issues[before:]:
                if src:
                    origins.setdefault(issue, src)
    if len(clocks) > 1 and not all(len(c[0]) == 1 and c[0][0] in declared_bits for c in clocks):
        issues.append(f"{len(clocks)} clock domains (clock net, polarity); the model handles one")
    widths = lambda d: {p.name: p.width for p in module.ports.values() if p.direction == d}
    return ModuleReport(module.name, widths("input"), widths("output"), widths("inout"), cells,
                        register_bits, registers, memories, clocks, resets, instances,
                        sorted(set(issues)), gated_latches, issue_origins=origins)


@dataclass
class Inventory:
    top: str
    digest: str
    modules: list[ModuleReport]

    @property
    def issues(self) -> list[str]:
        return [f"{m.name}: {issue}" for m in self.modules for issue in m.issues]

    def issues_with_origins(self) -> list[str]:
        """`issues`, each followed by the Yosys `src` of its first offending cell when known."""
        return [f"{m.name}: {issue}" + (f" ({m.issue_origins[issue]})" if issue in m.issue_origins else "")
                for m in self.modules for issue in m.issues]

    @property
    def declared_blackboxes(self) -> dict[str, int]:
        """Instances of each declared `[blackboxes]` module, over every module."""
        total: Counter = Counter()
        for m in self.modules:
            total.update(m.declared_blackboxes)
        return dict(sorted(total.items()))

    def by_status(self) -> dict[str, Counter]:
        out: dict[str, Counter] = {}
        for report in self.modules:
            for kind, count in report.cells.items():
                gated = report.gated_latches.get(kind, 0)
                if gated:
                    out.setdefault("register", Counter())[f"{kind} (gated clock)"] += gated
                if count > gated:
                    out.setdefault(classify(kind), Counter())[kind] += count - gated
        return out

    def to_json(self) -> dict:
        return {
            "top": self.top,
            "source_sha256": self.digest,
            "issues": self.issues,
            "modules": [{
                "name": m.name, "inputs": m.inputs, "outputs": m.outputs, "inouts": m.inouts,
                "cells": dict(sorted(m.cells.items())), "registers": m.registers,
                "register_bits": m.register_bits,
                "memories": [{"cell": c, "words": s, "width": w} for c, s, w in m.memories],
                "clock_domains": len(m.clocks), "async_resets": len(m.async_resets),
                "instances": m.instances, "issues": m.issues,
                "declared_blackboxes": dict(sorted(m.declared_blackboxes.items())),
            } for m in self.modules],
        }

    def render(self) -> str:
        lines = [f"design {self.top}  (sources sha256 {self.digest[:16]}...)"]
        for m in self.modules:
            bits = lambda d: sum(d.values())
            lines.append("")
            lines.append(f"module {m.name}")
            lines.append(f"  ports: {len(m.inputs)} in ({bits(m.inputs)} bits), "
                         f"{len(m.outputs)} out ({bits(m.outputs)} bits), {len(m.inouts)} inout")
            lines.append(f"  registers: {m.registers} cells, {m.register_bits} bits; "
                         f"clock domains: {len(m.clocks)}; async resets: {len(m.async_resets)}")
            for cell, words, width in m.memories:
                lines.append(f"  memory {cell}: {words} x {width}")
            for mod, n in sorted(Counter(m.instances.values()).items()):
                lines.append(f"  instances of {mod}: {n}")
            for mod, n in sorted(m.declared_blackboxes.items()):
                lines.append(f"  declared blackbox {mod}: x{n} (outputs free, inputs observed)")
        lines.append("")
        lines.append("cell kinds by status:")
        for status, counter in sorted(self.by_status().items()):
            listed = ", ".join(f"{k} x{n}" for k, n in sorted(counter.items()))
            lines.append(f"  {status:13} {listed}")
        lines.append("")
        if self.issues:
            lines.append("not yet modelled (`asiclib gen` would reject):")
            lines += [f"  - {issue}" for issue in self.issues]
        else:
            lines.append("ready: every cell kind is modelled (`asiclib gen`)")
        return "\n".join(lines)


def inventory(netlist: Netlist, design=None) -> Inventory:
    """Report the top module and every non-blackbox module it still instantiates.
    With `design`, its clock gates count as such (not as blackboxes)."""
    gates = design.clock_gates if design is not None else {}
    declared = list(design.clock_ports) if design is not None else []
    seen, order = set(), []

    def visit(name: str) -> None:
        if name in seen or name not in netlist.modules:
            return
        seen.add(name)
        module = netlist.modules[name]
        order.append(module)
        for cell in module.cells.values():
            if not cell.internal:
                visit(cell.type)

    visit(netlist.top)
    top_ports = netlist.top_module.ports
    declared_bits = {top_ports[name].bits[0] for name in declared
                     if name in top_ports and len(top_ports[name].bits) == 1}
    reports = [_module_report(netlist, m, gates,
                              declared_bits if m.name == netlist.top_module.name else set())
               for m in order if not m.blackbox]
    declared_bbs = set(design.blackboxes) if design is not None else set()
    blackboxes = {m.name for m in order if m.blackbox} - set(gates)
    undeclared = blackboxes - declared_bbs
    for report in reports:
        counts = Counter(t for t in report.instances.values() if t in undeclared)
        report.issues = sorted(set(report.issues) | {
            f"blackbox {name} x{n}: needs a declared contract" for name, n in counts.items()})
        report.declared_blackboxes = dict(sorted(Counter(
            t for t in report.instances.values() if t in blackboxes and t in declared_bbs).items()))
    return Inventory(netlist.top, netlist.digest, reports)
