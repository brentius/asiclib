"""The bit-level IR between a Yosys netlist and an emitted model.

`build(netlist, design)` turns the top module of a normalised netlist into a
`Model`: inputs, outputs, state (registers and memories), and a list of
word-level nodes in dependency order. Every bus a node reads is a `Bus`: a
list of pieces, each a slice of one named signal or a constant, so arbitrary
bit slicing and concatenation in the netlist become explicit wiring.

The builder fails closed: anything it cannot model exactly is an error
naming the cell or net, never a silent approximation. The only freedoms it
takes are Yosys's own `x` values, each recorded in `Model.xsites`.

Cycle-level semantics (recorded in `Model.assumptions`):

* one clock edge per step; inputs are applied after the edge and held;
* an asynchronous reset is sampled with the inputs: while asserted the
  register reads as its reset value, and the next edge keeps that value
  (Yosys's `async2sync` transform);
* registers without an `init` attribute start at 0;
* asynchronous set/clear (`$dffsr`, per bit, clear over set) and load
  (`$aldff`, AD while ALOAD) act like that reset: level-sensitive, on the
  visible value and on the value the next edge keeps. They are lowered onto
  `or`/`and`/`not`/`mux` nodes, so no backend has a cell of its own for them;
* set/reset latches (`$dlatchsr`, and `$sr` without an enable) are general
  latches reading `((en ? D : q) | set) & ~clr` per bit.

With several declared clock domains (M6), one step is one instant at which any
subset of the clocks has a rising edge. Each clock gets a free 1-bit input
`tick_<clk>`: a register of that domain takes its next value when the tick is
true and holds otherwise. A single-clock design keeps exactly the old model,
with no tick input.

A declared clock ratio (`[clock] related`, M6) constrains two clocks' ticks by
an auxiliary phase counter and an assumption: the free-tick semantics stays the
default, and a clock in no relation keeps its free tick.

A level-sensitive latch (`$dlatch`/`$adlatch`) whose enable is a clock gate is
the gated-clock register of M6 part 2; whose enable is anything else is a
general latch. Its output is transparent while enabled, and its stored next
value accounts for settling just after the clock edge.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field, replace
import keyword
import re

from asiclib.config import Design, resolve_clock_relations
from asiclib.errors import ASIClibError, Unsupported
from asiclib.netlist import Bit, Cell, Module, Netlist, coarsen

# ---------------------------------------------------------------------------
# IR data


@dataclass(frozen=True)
class Ref:
    """A named signal: `space` is "i" (input), "s" (state) or "w" (node)."""
    space: str
    name: str


@dataclass(frozen=True)
class Piece:
    """`length` bits: a slice `[lo, lo+length)` of `ref`, or the constant `value`."""
    length: int
    ref: Ref | None = None
    lo: int = 0
    value: int = 0


Bus = list  # list[Piece], least significant piece first


@dataclass
class Signal:
    name: str
    width: int
    origin: str  # the netlist name, for the manifest


@dataclass
class StateVar(Signal):
    init: int = 0
    next: str | None = None  # node name computing the next value
    cell: str = ""           # the netlist cell (read-port registers: `<memory cell>#rd<k>`)
    q_bits: tuple = ()       # the register's output net bits (for netlist matching)
    clock: str | None = None  # clock domain name, in a multi-clock model
    aux: bool = False         # auxiliary state added by the model (a clock-ratio counter)
    has_init: bool = False    # the source gives a power-on value (Verilog `initial`/`init` attribute)


@dataclass
class Memory:
    name: str
    origin: str
    size: int
    width: int
    offset: int
    init: list[int]
    next: str | None = None
    cell: str = ""
    write_clocks: list[str] = field(default_factory=list)  # one per write port, multi-clock models


@dataclass
class Check:
    """An embedded assertion (`$check`/`$assert`): `a` must hold whenever `en` does."""
    name: str
    flavor: str          # "assert" | "assume" | "cover"
    en: Bus
    a: Bus
    origin: str
    internal: bool = False  # from a flattened submodule


@dataclass
class Instance:
    """An instance of a cut module: its own model, called from the parent's step."""
    name: str            # the parent's State field
    origin: str          # the instance name in the netlist
    model: "Model"
    inp: str = ""        # node building the instance's Input record
    outp: str = ""       # node computing its Output record
    next: str | None = None  # node computing its next State


@dataclass
class Node:
    name: str
    width: int          # 0 for memory- and record-valued nodes
    op: str             # a Cells function, "bus", "arst", "memRead", "memWrite";
                        # for cut instances "cutIn", "cutOut", "cutNext", "field"
    args: list          # Bus | str | int | bool | Ref | Instance, by op
    origin: str = ""
    ty: str | None = None  # the Lean type of a record-valued node (cut instances)

    def refs(self) -> set[str]:
        out = set()
        for arg in self.args:
            if isinstance(arg, list):
                out |= {p.ref.name for p in arg if p.ref and p.ref.space == "w"}
            elif isinstance(arg, Ref) and arg.space == "w":
                out.add(arg.name)
        return out


@dataclass
class Model:
    name: str
    top: str
    digest: str
    script: str
    clock: str | None
    inputs: list[Signal]
    outputs: list[tuple[Signal, Bus]]
    states: list[StateVar]
    memories: list[Memory]
    nodes: list[Node]                     # dependency order
    xsites: list[str] = field(default_factory=list)
    assumptions: list[str] = field(default_factory=list)
    negedge: bool = False                 # registers trigger on the falling clock edge
    blackboxes: dict[str, list[str]] = field(default_factory=dict)  # kind -> instance order
    instances: list[Instance] = field(default_factory=list)
    checks: list[Check] = field(default_factory=list)
    clocks: list[str] = field(default_factory=list)       # clock domain names, in order
    tick_fields: dict[str, str] = field(default_factory=dict)  # domain -> `Input` field (multi-clock)
    # netlist bit -> (space, name, bit) of the signal carrying it. Netlist
    # equivalence uses it to find the model value behind a named RTL net bit
    # (a wire may be an arbitrary combinational function of state).
    bit_refs: dict = field(default_factory=dict)
    clock_relations: list[dict] = field(default_factory=list)
    # Registers with level-sensitive asynchronous set/clear or load (`$dffsr`,
    # `$aldff`): `(state name, visible value bus, [(control bus, active level)],
    # per_bit)`. A bit's override is active where any control bus bit is at its
    # active level (bit 0 of each when not `per_bit`). Not part of the semantics:
    # `difftest.stimulus` uses it to avoid event-driven simulation races (see
    # `_Builder._note_level_async`).
    async_watch: list[tuple] = field(default_factory=list)

    def asserts(self) -> list[Check]:
        """What must be proved. A flattened submodule's `assume` is a claim about
        its environment, the rest of the design: an obligation, not a premise."""
        return [c for c in self.checks
                if c.flavor == "assert" or (c.flavor == "assume" and c.internal)]

    def assumes(self) -> list[Check]:
        """The premises: the top module's own `assume`s (about its inputs)."""
        return [c for c in self.checks if c.flavor == "assume" and not c.internal]

    def node(self, name: str) -> Node:
        return self._index[name]

    def __post_init__(self):
        self._index = {n.name: n for n in self.nodes}
        self._pos = {n.name: i for i, n in enumerate(self.nodes)}

    def cone(self, roots: list) -> list[Node]:
        """The nodes `roots` (buses or node names) depend on, in dependency order."""
        need, stack = set(), []
        for root in roots:
            if isinstance(root, str):
                stack.append(root)
            else:
                stack += [p.ref.name for p in root if p.ref and p.ref.space == "w"]
        while stack:
            name = stack.pop()
            if name in need:
                continue
            need.add(name)
            stack += self._index[name].refs()
        nodes = self.nodes
        if len(need) * 8 < len(nodes):
            # a small cone: sort its positions rather than scan every node
            pos = getattr(self, "_pos", None)
            if pos is not None and len(pos) == len(nodes):
                at = [pos.get(name, -1) for name in need]
                # (a stale index, from `nodes` changed in place, falls back to the scan)
                if all(0 <= i < len(nodes) and nodes[i].name == name for i, name in zip(at, need)):
                    return [nodes[i] for i in sorted(at)]
        return [n for n in nodes if n.name in need]

    def moore(self) -> bool:
        """No output depends combinationally on an input."""
        buses = [b for _, b in self.outputs]
        for n in self.cone(buses):
            for a in n.args:
                if isinstance(a, list) and any(p.ref is not None and p.ref.space == "i" for p in a):
                    return False
                if isinstance(a, Ref) and a.space == "i":
                    return False
        return not any(p.ref is not None and p.ref.space == "i" for b in buses for p in b)

    def submodels(self) -> list["Model"]:
        """Every cut model below this one, each once, leaves first."""
        out: list[Model] = []
        for inst in self.instances:
            for m in inst.model.submodels() + [inst.model]:
                if all(m is not o for o in out):
                    out.append(m)
        return out


# ---------------------------------------------------------------------------
# Names

LEAN_KEYWORDS = frozenset("""
abbrev at axiom by calc class decreasing_by def deriving do else end example extends for fun
have if import in inductive infix instance let local macro match mut namespace notation open
partial private protected return section set_option show structure syntax termination_by
then theorem this universe unsafe variable where with from Type Prop Sort true false
next out init step obs machine system Input State Output
""".split())


def sanitize(name: str) -> str:
    text = name.lstrip("\\")
    text = re.sub(r"[^A-Za-z0-9_]", "_", text).strip("_") or "x"
    if text[0].isdigit():
        text = "n_" + text
    if text in LEAN_KEYWORDS or keyword.iskeyword(text):
        text += "_"
    return text


class Names:
    def __init__(self):
        self.used: set[str] = set()

    def fresh(self, name: str) -> str:
        base = sanitize(name)
        out, k = base, 1
        while out in self.used:
            k += 1
            out = f"{base}_{k}"
        self.used.add(out)
        return out


# ---------------------------------------------------------------------------
# Cell kinds

UNARY = {"$not": "not", "$pos": "pos", "$neg": "neg"}
BINARY = {"$and": "and", "$or": "or", "$xor": "xor", "$xnor": "xnor",
          "$add": "add", "$sub": "sub", "$mul": "mul",
          "$lt": "lt", "$le": "le", "$gt": "gt", "$ge": "ge",
          "$eq": "eq", "$ne": "ne", "$eqx": "eq", "$nex": "ne"}
SHIFTS = {"$shl": "shl", "$sshl": "sshl", "$shr": "shr", "$sshr": "sshr"}
REDUCE = {"$reduce_and": "reduceAnd", "$reduce_or": "reduceOr", "$reduce_xor": "reduceXor",
          "$reduce_xnor": "reduceXnor", "$reduce_bool": "reduceBool", "$logic_not": "logicNot"}
LOGIC2 = {"$logic_and": "logicAnd", "$logic_or": "logicOr"}
DIVMOD = {"$div": "div", "$mod": "mod", "$divfloor": "divfloor", "$modfloor": "modfloor"}
OTHER = {"$shift", "$shiftx", "$mux", "$bwmux", "$pmux", "$bmux", "$demux", "$pow", "$lut", "$sop"}
ALIASES = {"$concat", "$slice"}
IGNORED = {"$print", "$check", "$assert", "$assume", "$cover", "$live", "$fair"}
CHECKS = {"$check", "$assert", "$assume", "$cover"}
# Edge-triggered flip-flops. The asynchronous controls of `$adff` (ARST),
# `$dffsr`/`$dffsre` (per-bit SET/CLR) and `$aldff`/`$aldffe` (ALOAD/AD) are
# level-sensitive in the model, Yosys's `async2sync` semantics: see `register`.
FLOPS = ("$dff", "$adff", "$dffsr", "$dffsre", "$aldff", "$aldffe")
# Level-sensitive latches: `$sr` is a set/reset latch with no enable.
LATCH_CELLS = ("$dlatch", "$adlatch", "$dlatchsr", "$sr")


def _where(cell: Cell) -> str:
    src = cell.attributes.get("src", "")
    src = src.split("/")[-1].split("\\")[-1] if src else ""
    return f"{cell.type} {cell.name}" + (f" ({src})" if src else "")


def _bits_value(text: str, what: str, xsites: list[str]) -> int:
    """A Yosys constant string (MSB first, may contain x/z) as an int, x→0."""
    if any(c not in "01" for c in text):
        xsites.append(f"{what}: undefined bits in {text!r} taken as 0")
    return int("".join("1" if c == "1" else "0" for c in text) or "0", 2)


# ---------------------------------------------------------------------------
# Builder


class _Builder:
    def __init__(self, netlist: Netlist, design: Design | None, name: str,
                 module: str | None = None, cache: dict | None = None,
                 multiclock: bool = False):
        self.net = netlist
        self.mod: Module = netlist.modules[module] if module else netlist.top_module
        self.is_top = module is None or module == netlist.top
        self.design = design
        self.name = name
        self.multiclock = multiclock
        # cut models built so far, by module; shared by the whole hierarchy
        self.cache: dict[str, Model] = cache if cache is not None else {}
        self.instances: list[Instance] = []
        self.checks: list[Check] = []
        # Separate pools: fields of different structures may share a name;
        # `let` names must avoid the binders `s` and `i`.
        self.in_names, self.st_names, self.out_names, self.names = Names(), Names(), Names(), Names()
        self.names.used |= {"s", "i"}
        self.driver: dict[int, tuple[Ref, int]] = {}
        self.alias: dict[int, Bit] = {}
        self._resolved: dict[int, tuple[Ref, int] | str] = {}  # alias bit -> its resolution
        self.nodes: dict[str, Node] = {}
        self.pending: list[tuple[str, Cell]] = []  # combinational nodes to fill
        self.inputs: list[Signal] = []
        self.outputs: list[tuple[Signal, Bus]] = []
        self.states: list[StateVar] = []
        self.general_latches: list[StateVar] = []
        self.memories: list[Memory] = []
        self.tick_fields: dict[str, str] = {}
        self.xsites: list[str] = []
        self.assumptions: list[str] = []
        self.wire_count = 0
        self.deferred: list = []
        self.async_watch: list[tuple] = []

    # -- driving ------------------------------------------------------------

    def drive(self, bits, ref: Ref, what: str) -> None:
        for k, bit in enumerate(bits):
            if isinstance(bit, str):
                raise ASIClibError(f"{what} drives the constant bit {bit!r}")
            if bit in self.driver or bit in self.alias:
                raise ASIClibError(f"net bit {bit} has more than one driver ({what})")
            self.driver[bit] = (ref, k)

    def resolve(self, bit: Bit, seen=()) -> tuple[Ref, int] | str:
        if isinstance(bit, str):
            return bit
        driver, alias = self.driver, self.alias
        if bit in driver:
            return driver[bit]
        if bit not in alias:
            return self._undriven(bit)
        # Follow `$concat`/`$slice` aliases iteratively, caching every alias bit
        # on the path once it reaches a driver or a constant (path compression).
        # A driver or alias is never replaced, so a cached result stays right. An
        # undriven end is not cached: each read records its x-choice, as before.
        cache = self._resolved
        path: list[int] = []
        visited = set(seen)
        while True:
            hit = cache.get(bit)
            if hit is not None:
                result = hit
                break
            if bit in visited:
                raise ASIClibError(f"combinational loop through $concat/$slice at net bit {bit}")
            visited.add(bit)
            path.append(bit)
            bit = alias[bit]
            if isinstance(bit, str):
                result = bit
                break
            if bit in driver:
                result = driver[bit]
                break
            if bit not in alias:
                return self._undriven(bit)
        for b in path:
            cache[b] = result
        return result

    def _undriven(self, bit: int) -> str:
        # an undriven net is `x` in Yosys (e.g. the leftover bits of a flip-flop that
        # `memory_dff` merged into a read port): an x-choice, recorded like the others
        self.xsites.append(f"net bit {bit} ({self.netname(bit)}) is undriven: taken as 0")
        return "x"

    def netname(self, bit: int) -> str:
        """A readable name for a net bit (for messages), public names preferred."""
        if getattr(self, "_bit_names", None) is None:
            index: dict = {}
            for name, bits in self.mod.netnames.items():
                for k, b in enumerate(bits):
                    if isinstance(b, int) and (b not in index or (index[b].startswith("$")
                                                                  and not name.startswith("$"))):
                        index[b] = f"{name}[{k}]" if len(bits) > 1 else name
            self._bit_names = index
        return self._bit_names.get(bit, f"bit {bit}")

    def bus(self, bits, what: str) -> Bus:
        pieces: list[Piece] = []
        xbits = 0
        for bit in bits:
            r = self.resolve(bit)
            if isinstance(r, str):
                if r == "z":
                    raise Unsupported(f"{what}: high-impedance constant (z)")
                if r == "x":
                    xbits += 1
                v = 1 if r == "1" else 0
                last = pieces[-1] if pieces else None
                if last and last.ref is None:
                    pieces[-1] = Piece(last.length + 1, None, 0, last.value | (v << last.length))
                else:
                    pieces.append(Piece(1, None, 0, v))
            else:
                ref, k = r
                last = pieces[-1] if pieces else None
                if last and last.ref == ref and last.lo + last.length == k:
                    pieces[-1] = Piece(last.length + 1, ref, last.lo)
                else:
                    pieces.append(Piece(1, ref, k))
        if xbits:
            self.xsites.append(f"{what}: constant x taken as 0" + (f" ({xbits} bits)" if xbits > 1 else ""))
        return pieces

    def node(self, name: str, width: int, op: str, args: list, origin: str = "",
             ty: str | None = None) -> Node:
        n = Node(name, width, op, args, origin, ty)
        self.nodes[name] = n
        return n

    def fresh_wire(self, hint: str = "w") -> str:
        self.wire_count += 1
        return self.names.fresh(f"{hint}{self.wire_count}")

    # -- structure ------------------------------------------------------------

    def _by_bits(self) -> dict:
        """Net names by their exact bit tuple, public names first (built once)."""
        if getattr(self, "_names_by_bits", None) is None:
            index: dict[tuple, list[str]] = {}
            for name, nbits in sorted(self.mod.netnames.items(), key=lambda kv: kv[0].startswith("$")):
                index.setdefault(tuple(nbits), []).append(name)
            self._names_by_bits = index
        return self._names_by_bits

    def public_name(self, bits) -> str | None:
        names = self._by_bits().get(tuple(bits))
        return None if not names or names[0].startswith("$") else names[0]

    def _clocked_roots(self) -> dict[int, str]:
        """Root clock bit -> a description of one clocked element using it."""
        found: dict[int, str] = {}

        def add(bit, what: str) -> None:
            if isinstance(bit, str):
                raise Unsupported(f"{what}: clock pin is a constant")
            found.setdefault(self.root_clock(bit), what)

        for c in self.mod.cells.values():
            if c.type in FLOPS:
                add(c.connections["CLK"][0], _where(c))
            elif c.type in self.cuts:
                sub = self.cuts[c.type]
                for name in sub.clocks or ([sub.clock] if sub.clock else []):
                    bits = c.connections.get(name, ())
                    if len(bits) != 1:
                        raise Unsupported(f"instance {c.name}: clock pin {name} is not driven by one net")
                    add(bits[0], _where(c))
            elif c.type == "$mem_v2":
                for port, enable in (("WR_CLK", "WR_CLK_ENABLE"), ("RD_CLK", "RD_CLK_ENABLE")):
                    for j, bit in enumerate(c.connections[port]):
                        if (c.param(enable) >> j) & 1:
                            add(bit, _where(c))
        for gbit, (root, _, gname) in self.gates.items():
            add(root, f"clock gate {gname}")
        return found

    def resolve_clocks(self) -> list[tuple[str, int]]:
        """The clock domains, in order, as `(name, net bit)`.

        A single-clock design infers its one clock, as before. Several clocks
        must be declared with `[clock] ports`: every clocked element's clock
        (through a declared clock gate) must then be one of them. A cut module
        is its own model, so it infers its clock ports."""
        found = self._clocked_roots()
        declared = list(self.design.clock_ports) if self.design and self.is_top else []
        if declared:
            out = []
            for name in declared:
                port = self.mod.ports.get(name)
                if port is None or port.width != 1 or port.direction != "input":
                    raise ASIClibError(f"clock {name!r} is not a 1-bit input port of {self.mod.name}")
                out.append((name, port.bits[0]))
            bits = {bit for _, bit in out}
            for root, what in found.items():
                if root not in bits:
                    raise Unsupported(
                        f"{what}: clocked by {self.netname(root)!r}, which is not a declared clock "
                        f"({', '.join(declared)}); add it to [clock] ports")
            return out
        if self.multiclock and not self.is_top and len(found) > 1:
            # a cut module with several clock ports: each must be a port
            out = []
            for bit in sorted(found, key=lambda b: self.netname(b)):
                port = next((p for p in self.mod.ports.values()
                             if p.direction == "input" and p.bits == (bit,)), None)
                if port is None:
                    raise Unsupported(f"{found[bit]}: clocked by {self.netname(bit)!r}, which is not "
                                      f"an input port of cut module {self.mod.name}")
                out.append((port.name, bit))
            return out
        if len(found) > 1:
            raise Unsupported(f"{len(found)} clock nets ({sorted(self.netname(b) for b in found)}); "
                              f"declare them with [clock] ports to model several clock domains")
        if not found:
            return []
        bit = next(iter(found))
        port = next((p for p in self.mod.ports.values()
                     if p.direction == "input" and p.bits == (bit,)), None)
        return [(port.name if port else self.netname(bit), bit)]

    def build(self):
        mod = self.mod
        coarsen(mod)  # gate-level cells (from `read_liberty`) as 1-bit word-level cells
        for p in mod.ports.values():
            if p.direction == "inout":
                raise Unsupported(f"inout port {p.name}")
        # cut modules first: their clocks and edges join this module's
        self.cuts: dict[str, Model] = {}
        for c in mod.cells.values():
            target = self.net.modules.get(c.type)
            if target is not None and not target.blackbox and c.type not in self.cuts:
                if not _kept(target):
                    raise Unsupported(f"instance {c.name} of {c.type} was not flattened "
                                      f"(only cut modules and declared blackboxes may remain)")
                self.cuts[c.type] = self.cut_model(target)
        self.collect_gates()
        clocks = self.resolve_clocks()
        self.clocks = [name for name, _ in clocks]
        self.clock_relations = []
        if self.is_top and self.design is not None and self.design.clock_relations:
            self.clock_relations = resolve_clock_relations(
                self.mod.name, {"related": self.design.clock_relations}, self.clocks)
        self.domain_bits = {bit: name for name, bit in clocks}
        self._clk_bit = clocks[0][1] if clocks else None
        self.clock_bits = {bit for _, bit in clocks}
        for gbit, (root, _, gname) in self.gates.items():
            if root not in self.domain_bits:
                raise Unsupported(f"clock gate {gname} is not on a declared clock")
        self.clock_name = None
        polarity = set()  # every clocked element, registers and memory ports alike
        edge_users: dict[int, str] = {}  # polarity -> the first element using it (for the message)
        for c in mod.cells.values():
            if c.type in FLOPS:
                polarity.add(c.param("CLK_POLARITY"))
                edge_users.setdefault(c.param("CLK_POLARITY"), _where(c))
            elif c.type == "$mem_v2":
                for port in ("RD", "WR"):
                    for j in range(c.param(f"{port}_PORTS")):
                        if (c.param(f"{port}_CLK_ENABLE") >> j) & 1:
                            polarity.add((c.param(f"{port}_CLK_POLARITY") >> j) & 1)
                            edge_users.setdefault((c.param(f"{port}_CLK_POLARITY") >> j) & 1,
                                                  f"{_where(c)} {port} port {j}")
            elif c.type in self.cuts and self.cuts[c.type].clock is not None:
                polarity.add(0 if self.cuts[c.type].negedge else 1)
                edge_users.setdefault(0 if self.cuts[c.type].negedge else 1, f"instance {c.name}")
        if len(polarity) > 1:
            raise Unsupported(
                f"registers or memory ports on both clock edges ({edge_users.get(1)} on the rising "
                f"edge, {edge_users.get(0)} on the falling edge); the model has one active edge per "
                f"step, so a design must be clocked on a single edge")
        self.edge = 0 if polarity == {0} else 1
        if polarity == {0}:
            if self.multiclock:
                raise Unsupported("multiple clock domains are modelled on rising edges only")
            self.assumptions.append("everything is negative-edge triggered; a step is one falling edge")

        # inputs
        for p in mod.ports.values():
            if p.direction != "input":
                continue
            if len(p.bits) == 1 and p.bits[0] in self.clock_bits:
                if self.clock_name is None:
                    self.clock_name = p.name
                continue
            sig = Signal(self.in_names.fresh(p.name), p.width, p.name)
            self.inputs.append(sig)
            self.drive(p.bits, Ref("i", sig.name), f"input {p.name}")
        if self.multiclock and clocks:
            for name, _ in clocks:
                sig = Signal(self.in_names.fresh(f"tick_{name}"), 1, f"tick_{name}")
                self.inputs.append(sig)
                self.tick_fields[name] = sig.name
            self.assumptions.append(
                "one step is one instant at which any subset of the clocks rises; `tick_<clk>` is a free "
                "input, a register of that domain takes its next value when it is true and holds otherwise")
        self.setup_clock_ratios()

        # blackbox instances: outputs become free inputs, inputs extra outputs.
        # All instances of one module share one wide field per pin (instance k
        # at slice k * width), so thousands of instances stay a few fields.
        self.bb_outputs = []
        clocked_bbs: set[str] = set()
        groups: dict[str, list[Cell]] = defaultdict(list)
        for c in mod.cells.values():
            if c.internal or c.type in self.cuts or c.name in self.gate_cells:
                continue
            target = self.net.modules.get(c.type)
            if target is None or not target.blackbox:
                raise Unsupported(f"instance {c.name} of {c.type} was not flattened "
                                  f"(only declared blackboxes may remain)")
            groups[c.type].append(c)
        for kind, insts in groups.items():
            for port in sorted(insts[0].connections):
                d = insts[0].port_directions.get(port)
                if len({len(c.connections.get(port, ())) for c in insts}) != 1:
                    raise Unsupported(f"blackbox {kind}.{port}: instances differ in width")
                if (d == "input" and any(bit in self.clock_bits
                                         for c in insts for bit in c.connections[port])):
                    if any(len(c.connections[port]) != 1 or c.connections[port][0] not in self.clock_bits
                           for c in insts):
                        raise Unsupported(f"blackbox {kind}.{port} mixes a clock with data")
                    clocked_bbs.add(kind)
                    continue
                bits = tuple(bit for c in insts for bit in c.connections[port])
                origin = f"{kind}.{port} (x{len(insts)})"
                if d == "output":
                    sig = Signal(self.in_names.fresh(f"{kind}_{port}"), len(bits), origin)
                    self.inputs.append(sig)
                    self.drive(bits, Ref("i", sig.name), f"blackbox output {kind}.{port}")
                elif d == "input":
                    self.bb_outputs.append((f"{kind}_{port}", origin, bits))
                else:
                    raise Unsupported(f"blackbox {kind}.{port}: direction {d}")
            self.assumptions.append(
                f"blackbox {kind} x{len(insts)}: outputs are free inputs, inputs are observed as "
                f"outputs; one field per pin, instance k at slice k*width (order in the manifest)"
                + ("; its clock pin is not observed" if kind in clocked_bbs else ""))
        self.blackbox_order = {kind: [c.name for c in insts] for kind, insts in groups.items()}

        # registers and memories
        reg_cells = [c for c in mod.cells.values() if c.type in FLOPS]
        self.reg_of: dict[Ref, StateVar] = {}   # a register's read value (its `s` field or arst wire)
        for c in reg_cells:
            self.register(c)
        for c in mod.cells.values():   # after the registers: a latch reads their next values
            if c.type in LATCH_CELLS:
                self.latch(c)
        for c in mod.cells.values():
            if c.type == "$mem_v2":
                self.memory(c)
            elif c.type == "$mem":
                raise Unsupported(f"{_where(c)}: run `memory_collect` (expected $mem_v2)")
        for c in mod.cells.values():
            if c.type in self.cuts:
                self.instance(c, self.cuts[c.type])

        # combinational cells: claim outputs first, fill arguments after
        for c in mod.cells.values():
            if (not c.internal or c.type in self.cuts
                    or c.type in FLOPS or c.type in LATCH_CELLS or c.type == "$mem_v2"
                    or (c.type in IGNORED and c.type not in CHECKS)):
                continue
            if c.type in ALIASES:
                self.alias_cell(c)
                continue
            if c.type in CHECKS:
                self.check(c)
                continue
            known = (c.type in UNARY or c.type in BINARY or c.type in SHIFTS or c.type in REDUCE
                     or c.type in LOGIC2 or c.type in DIVMOD or c.type in OTHER)
            if not known:
                raise Unsupported(f"{_where(c)}: cell kind {c.type} is not modelled")
            name = self.fresh_wire()
            y = c.connections["Y"]
            self.drive(y, Ref("w", name), _where(c))
            self.pending.append((name, c))

        # the clocks are not data
        clock_bits = self.clock_bits
        for c in mod.cells.values():
            if c.type in self.cuts:
                sub = self.cuts[c.type]
                clock_ports = set(sub.clocks or ([sub.clock] if sub.clock else []))
                for port, bits in c.connections.items():
                    if any(b in clock_bits for b in bits) and port not in clock_ports                             and c.port_directions.get(port) == "input":
                        raise Unsupported(f"a clock is used as data by instance {c.name} port {port}")
                continue
            if not c.internal:
                continue  # blackbox and clock gate pins: handled above
            for port, bits in c.connections.items():
                if any(b in clock_bits for b in bits) and not (
                        port == "CLK" or (c.type == "$mem_v2" and port in ("WR_CLK", "RD_CLK"))
                        or (c.type in CHECKS and port == "TRG")):
                    if c.port_directions.get(port, "input") == "input":
                        raise Unsupported(f"a clock is used as data by {_where(c)} port {port}")
        for p in mod.ports.values():
            if p.direction == "output" and any(b in clock_bits for b in p.bits):
                raise Unsupported(f"a clock drives output {p.name}")
        if self.gates:
            self.check_gated_clock_uses()

        for name, c in self.pending:
            self.comb(name, c)
        for fill in self.deferred:
            fill()
        self.settle_general_latches()

        # outputs
        for p in mod.ports.values():
            if p.direction == "output":
                sig = Signal(self.out_names.fresh(p.name), p.width, p.name)
                self.outputs.append((sig, self.bus(p.bits, f"output {p.name}")))
        for name, origin, bits in self.bb_outputs:
            sig = Signal(self.out_names.fresh(name), len(bits), origin)
            self.outputs.append((sig, self.bus(bits, f"blackbox input {origin}")))

        self.assumptions.insert(0, ("one step is one instant at which any subset of the clocks rises; "
                                     "inputs are read before the edges")
                                if self.multiclock else
                                "one clock edge per step; inputs change only just after an edge")
        model = Model(self.name, mod.name, self.net.digest, self.net.script, self.clock_name,
                      self.inputs, self.outputs, self.states, self.memories, self.order(),
                      self.xsites, self.assumptions, polarity == {0}, self.blackbox_order,
                      self.instances, self.checks,
                      clocks=self.clocks, tick_fields=dict(self.tick_fields),
                      clock_relations=self.clock_relations, async_watch=self.async_watch)
        # Every net bit that resolves to a model signal, for netlist matching
        # (`$concat`/`$slice` aliases are followed).
        refs = {}
        for bit in set(self.driver) | set(self.alias):
            r = self.resolve(bit)
            if not isinstance(r, str):
                refs[bit] = (r[0].space, r[0].name, r[1])
        model.bit_refs = refs
        return model

    def check_gated_clock_uses(self) -> None:
        """A gated clock may only clock flip-flops and latches. One pass over the
        ports and cells; with several violations, the one reported is the first
        in (gate, ports then cells) order, as a per-gate scan would find it."""
        order = {gbit: k for k, gbit in enumerate(self.gates)}
        first = None  # (sort key, message)
        for pk, p in enumerate(self.mod.ports.values()):
            if p.direction != "output":
                continue
            for b in p.bits:
                k = order.get(b)
                if k is not None and (first is None or (k, 0, pk) < first[0]):
                    first = ((k, 0, pk), f"the gated clock of {self.gates[b][2]} drives output {p.name}")
        for ck, c in enumerate(self.mod.cells.values()):
            for qk, (port, bits) in enumerate(c.connections.items()):
                if ((c.type in FLOPS and port == "CLK")
                        or (c.type in LATCH_CELLS and port == "EN")
                        or c.port_directions.get(port, "input") != "input"):
                    continue
                for b in bits:
                    k = order.get(b)
                    if k is not None and (first is None or (k, 1, ck, qk) < first[0]):
                        first = ((k, 1, ck, qk),
                                 f"the gated clock of {self.gates[b][2]} is used by {_where(c)} port {port} "
                                 f"(only flip-flop clocks are modelled)")
        if first is not None:
            raise Unsupported(first[1])

    # -- embedded checks ----------------------------------------------------------

    def check(self, c: Cell) -> None:
        """`$check` (or the older `$assert`/`$assume`/`$cover`): a condition on the
        current cycle. A clocked check (`TRG` on the clock, at the model's edge)
        samples the values just before the edge: the same state and inputs."""
        trigger_tick: Bus | None = None
        if c.type == "$check":
            flavor = str(c.parameters.get("FLAVOR", "assert"))
            if c.param("TRG_WIDTH") > 0:
                trg = c.connections.get("TRG", ())
                pol = str(c.parameters.get("TRG_POLARITY", "1"))
                if self.multiclock:
                    root = self.root_clock(trg[0]) if len(trg) == 1 and not isinstance(trg[0], str) else None
                    domain = self.domain_bits.get(root) if root is not None else None
                    if (c.param("TRG_ENABLE") != 1 or domain is None or int(pol or "1") != 1):
                        raise Unsupported(f"{_where(c)}: a check triggered other than by a declared "
                                          f"clock's rising edge")
                    trigger_tick = self.tick(domain)
                elif (c.param("TRG_ENABLE") != 1 or len(trg) != 1 or trg[0] != self._clk_bit
                        or int(pol or "1") != self.edge):
                    raise Unsupported(f"{_where(c)}: a check triggered other than by the clock edge")
        else:
            flavor = c.type[1:]
        if flavor not in ("assert", "assume", "cover"):
            raise Unsupported(f"{_where(c)}: check flavor {flavor}")
        name = self.names.fresh(f"chk{len(self.checks)}")
        internal = (c.name.startswith("$flatten\\") or " " in str(c.attributes.get("hdlname", ""))
                    or "|" in str(c.attributes.get("src", "")))
        wrapped = getattr(self.design, "wrapped", None) if self.design is not None else None
        prefix = "$flatten" + chr(92) + str(wrapped) + "."
        if wrapped and c.name.startswith(prefix):
            # the design under a generated monitor: its own checks are top-level checks
            internal = c.name[len(prefix):].startswith(chr(92))
        chk = Check(name, flavor, [], [], _where(c), internal)
        self.checks.append(chk)

        def fill(c=c, chk=chk, trigger_tick=trigger_tick):
            en = self.bus(c.connections["EN"], _where(c) + " EN")
            if trigger_tick is not None:
                w = self.fresh_wire("ct")
                self.node(w, 1, "and", [False, 1, en, trigger_tick], _where(c))
                en = [Piece(1, Ref("w", w), 0)]
            chk.en = en
            chk.a = self.bus(c.connections["A"], _where(c) + " A")
        self.deferred.append(fill)

    # -- cuts -------------------------------------------------------------------

    def cut_model(self, target: Module) -> Model:
        if target.name in self.cache:
            return self.cache[target.name]
        base = (str(target.attributes.get("hdlname", "")) or target.name).lstrip("\\")
        taken = {m.name for m in self.cache.values()} | {self.name}
        name, k = model_name(base), 1
        while name in taken or name in LEAN_KEYWORDS:
            k += 1
            name = f"{model_name(base)}{k}"
        sub = _Builder(self.net, self.design, name, target.name, self.cache,
                       multiclock=self.multiclock).build()
        self.names.used.add(name)  # `let` names must not shadow the sub-namespace
        if sub.blackboxes:
            raise Unsupported(f"cut module {target.name} contains blackboxes "
                              f"({sorted(sub.blackboxes)}); declare them in the parent instead")
        self.cache[target.name] = sub
        return sub

    def _instance_tick(self, c: Cell, sub: Model, domain: str, what: str) -> Bus:
        """The parent's tick input for the cut clock connected to `domain`."""
        bits = c.connections.get(domain, ())
        if len(bits) != 1 or isinstance(bits[0], str):
            raise Unsupported(f"{what}: clock port {domain} is not driven by one net")
        root = self.root_clock(bits[0])
        name = self.domain_bits.get(root)
        if name is None:
            raise Unsupported(f"{what}: clock port {domain} is on {self.netname(root)!r}, "
                              f"which is not a declared clock")
        field = self.tick_fields.get(name)
        if field is None:
            raise Unsupported(f"{what}: no tick input for clock {name!r}")
        return [Piece(1, Ref("i", field), 0)]

    def instance(self, c: Cell, sub: Model) -> None:
        name = self.st_names.fresh(c.name)
        inst = Instance(name, c.name, sub)
        self.instances.append(inst)
        w = f"instance {c.name} ({sub.top})"
        out_node = self.names.fresh(f"{name}_out")
        inst.outp = out_node
        for sig, _ in sub.outputs:
            bits = c.connections.get(sig.origin)
            if not bits:
                continue  # unconnected
            if len(bits) != sig.width:
                raise ASIClibError(f"{w}: port {sig.origin} has {len(bits)} bits, expected {sig.width}")
            f = self.names.fresh(f"{name}_{sig.name}")
            self.drive(bits, Ref("w", f), f"{w} output {sig.origin}")
            self.node(f, sig.width, "field", [Ref("w", out_node), sig.name], w)
        inst.inp = self.names.fresh(f"{name}_in")
        ticks = {field: domain for domain, field in sub.tick_fields.items()}

        def fill(c=c, inst=inst, sub=sub, ticks=ticks):
            buses = []
            for sig in sub.inputs:
                if sig.name in ticks:
                    buses.append(self._instance_tick(c, sub, ticks[sig.name], w))
                    continue
                bits = c.connections.get(sig.origin)
                if not bits:
                    self.xsites.append(f"{w}: unconnected input {sig.origin} taken as 0")
                    buses.append([Piece(sig.width, None, 0, 0)])
                    continue
                if len(bits) != sig.width:
                    raise ASIClibError(f"{w}: port {sig.origin} has {len(bits)} bits, expected {sig.width}")
                buses.append(self.bus(bits, f"{w} input {sig.origin}"))
            self.node(inst.inp, 0, "cutIn", [inst, *buses], w, f"{sub.name}.Input")
            st = Ref("s", inst.name)
            args = [inst, st] if sub.moore() else [inst, st, Ref("w", inst.inp)]
            self.node(inst.outp, 0, "cutOut", args, w, f"{sub.name}.Output")
            nxt = self.fresh_wire("n")
            self.node(nxt, 0, "cutNext", [inst, st, Ref("w", inst.inp)], w, f"{sub.name}.State")
            inst.next = nxt
        self.deferred.append(fill)
        self.xsites += [f"{c.name}: {x}" for x in sub.xsites]
        self.assumptions += [f"{c.name}: {a}" for a in sub.assumptions
                             if not a.startswith(("one clock edge per step", "one step is one instant"))]

    def register(self, c: Cell) -> None:
        q, width = c.connections["Q"], c.param("WIDTH")
        origin = self.public_name(q) or c.name
        name = self.st_names.fresh(origin)
        init = self.init_of(q, origin)
        domain = self.clock_domain(c.connections["CLK"][0], _where(c))
        var = StateVar(name, width, origin, init, cell=c.name, q_bits=tuple(q), clock=domain,
                       has_init=self.has_init(q))
        self.states.append(var)
        gate = self.gates.get(c.connections["CLK"][0])
        if gate and not c.param("CLK_POLARITY"):
            raise Unsupported(f"{_where(c)}: a falling-edge flip-flop on the gated clock of {gate[2]}")

        def data(c=c, var=var, gate=gate) -> Bus:
            """D, or (on a gated clock) D when the gate's enable is high, else the stored
            value. A clock enable (`$dffsre`, `$aldffe`) holds the stored value likewise."""
            d = self.bus(c.connections["D"], _where(c) + " D")
            stored = [Piece(var.width, Ref("s", var.name), 0)]
            if "EN" in c.connections:
                en = self._level(c, "EN", 1, True)
                w = self.fresh_wire("ce")
                self.node(w, var.width, "mux", [stored, d, en], _where(c))
                d = [Piece(var.width, Ref("w", w), 0)]
            if not gate:
                return d
            w = self.fresh_wire("ce")
            self.node(w, var.width, "mux", [stored, d, self.gate_enable(c.connections["CLK"][0])], _where(c))
            return [Piece(var.width, Ref("w", w), 0)]

        if c.type == "$dff":
            self.reg_of[Ref("s", name)] = var
            self.drive(q, Ref("s", name), _where(c))
            def fill(c=c, var=var):
                nxt = self.fresh_wire("n")
                self.node(nxt, var.width, "bus", [self.hold_on_tick(var, data(), _where(c))], _where(c))
                var.next = nxt
        elif c.type in ("$dffsr", "$dffsre", "$aldff", "$aldffe"):
            # The visible value and the next value apply the same asynchronous
            # controls, sampled with the inputs, to the stored value and to the
            # (ticked) data: per bit, `$dffsr` gives clear over set over the value
            # (simlib's priority), `$aldff` gives AD while ALOAD is asserted.
            eff = self.names.fresh(f"q_{name}")
            self.reg_of[Ref("w", eff)] = var
            self.drive(q, Ref("w", eff), _where(c))
            def fill(c=c, var=var, eff=eff):
                stored = [Piece(var.width, Ref("s", var.name), 0)]
                held = self.hold_on_tick(var, data(), _where(c))
                nxt = self.fresh_wire("n")
                visible = [Piece(var.width, Ref("w", eff), 0)]
                if c.type in ("$dffsr", "$dffsre"):
                    set_ = self._level(c, "SET", var.width, True)
                    keep = self._level(c, "CLR", var.width, False)
                    self._set_clear(eff, var.width, stored, set_, keep, _where(c))
                    self._set_clear(nxt, var.width, held, set_, keep, _where(c))
                    self.async_watch.append((var.name, visible, [(set_, 1), (keep, 0)], True))
                else:
                    load = self._level(c, "ALOAD", 1, True)
                    ad = self.bus(c.connections["AD"], _where(c) + " AD")
                    self.node(eff, var.width, "mux", [stored, ad, load], _where(c))
                    self.node(nxt, var.width, "mux", [held, ad, load], _where(c))
                    self.async_watch.append((var.name, visible, [(load, 1)], False))
                var.next = nxt
            self._note_level_async()
        else:
            eff = self.names.fresh(f"q_{name}")
            self.reg_of[Ref("w", eff)] = var
            self.drive(q, Ref("w", eff), _where(c))
            pol = bool(c.param("ARST_POLARITY"))
            rv = _bits_value(c.parameters["ARST_VALUE"], f"{_where(c)} ARST_VALUE", self.xsites)
            def fill(c=c, var=var, eff=eff, pol=pol, rv=rv):
                rst = self.bus(c.connections["ARST"], _where(c) + " ARST")
                self.node(eff, var.width, "arst", [pol, rst, Piece(var.width, None, 0, rv),
                                                   [Piece(var.width, Ref("s", var.name), 0)]], _where(c))
                nxt = self.fresh_wire("n")
                held = self.hold_on_tick(var, data(), _where(c))
                self.node(nxt, var.width, "arst", [pol, rst, Piece(var.width, None, 0, rv), held], _where(c))
                var.next = nxt
        self.deferred.append(fill)

    def _level(self, c: Cell, port: str, width: int, asserted: bool) -> Bus:
        """Pin `port` of `c` as a bus that is 1 where the pin is asserted (`asserted`)
        or deasserted (not `asserted`), by the cell's `<port>_POLARITY`."""
        bus = self.bus(c.connections[port], f"{_where(c)} {port}")
        if len(c.connections[port]) != width:
            raise ASIClibError(f"{_where(c)}: {port} has {len(c.connections[port])} bits, expected {width}")
        if bool(c.param(f"{port}_POLARITY")) == asserted:
            return bus
        w = self.fresh_wire("ap")
        self.node(w, width, "not", [False, width, bus], f"{_where(c)} {port}")
        return [Piece(width, Ref("w", w), 0)]

    def _set_clear(self, name: str, width: int, value: Bus, set_: Bus, keep: Bus, what: str) -> None:
        """Node `name` = `(value | set) & keep`, `keep` being the deasserted clear:
        per bit, clear over set over `value` (simlib's `$dffsr`/`$dlatchsr`/`$sr`)."""
        o = self.fresh_wire("sr")
        self.node(o, width, "or", [False, width, value, set_], what)
        self.node(name, width, "and", [False, width, [Piece(width, Ref("w", o), 0)], keep], what)

    def _note_level_async(self) -> None:
        note = ("asynchronous set/clear (`$dffsr`) and load (`$aldff`) are level-sensitive, sampled with "
                "the inputs like an asynchronous reset: while asserted they set the visible value and the "
                "value kept by the next step (an event-driven RTL simulation keeps the old value when a "
                "control is released while another stays asserted, or when AD changes during a load)")
        if note not in self.assumptions:
            self.assumptions.append(note)

    # -- latches on gated clocks ------------------------------------------------------

    def next_bus(self, bits, what: str) -> Bus:
        """The value of `bits` just after the clock edge: each bit must be a
        flip-flop's output (or a constant), read as that flip-flop's next value."""
        pieces: list[Piece] = []
        for bit in bits:
            r = self.resolve(bit)
            if isinstance(r, str):
                if r not in ("0", "1"):
                    raise Unsupported(f"{what}: constant {r!r}")
                pieces.append(Piece(1, None, 0, int(r)))
                continue
            piece = self._next_piece(Piece(1, r[0], r[1]), 0)
            if piece is None:
                raise Unsupported(f"{what}: net {self.netname(bit)} is not a flip-flop output "
                                  f"(a latch on a gated clock must be fed straight from flip-flops, "
                                  f"through inverters and buffers at most)")
            pieces.append(piece)
        return pieces

    def _next_piece(self, p: Piece, depth: int) -> Piece | None:
        """A 1-bit piece's value just after the edge: a flip-flop's next value,
        through 1-bit inverters and buffers (a gate netlist's `!RESET_B`)."""
        if p.ref is None:
            return p
        var = self.reg_of.get(p.ref)
        if var is not None:
            return Piece(1, Ref("w", var.next), p.lo) if var.next else None
        node = self.nodes.get(p.ref.name) if p.ref.space == "w" else None
        if node is None or depth > 64 or node.op not in ("not", "pos") or node.width != 1:
            return None
        arg = node.args[2]
        if len(arg) != 1 or arg[0].length != 1:
            return None
        inner = self._next_piece(arg[0], depth + 1)
        if inner is None or node.op == "pos":
            return inner
        w = self.fresh_wire("ln")
        self.node(w, 1, "not", [False, 1, [inner]], node.origin)
        return Piece(1, Ref("w", w), 0)

    def latch(self, c: Cell) -> None:
        """A latch whose enable is a declared clock gate's output (`GCLK = CLK &
        enable latched while CLK is low`). It is transparent only in the high
        phase after a rising edge on which the gate's enable was high, and closes
        on the falling edge, so at cycle level it is a register: `next = en ? D' :
        q`, where D' is D just after the edge. D (and the clear) must come
        straight from flip-flops, so D' is their next value; an async clear acts
        on the value read in the cycle like an `$adff`'s."""
        en = c.connections.get("EN", ())
        gate = self.gates.get(en[0]) if len(en) == 1 else None
        if gate is None:
            self.latch_general(c)
            return
        if c.type == "$dlatchsr":
            raise Unsupported(f"{_where(c)}: a set/reset latch ($dlatchsr) on the gated clock of {gate[2]} "
                              f"(set/reset latches are modelled as general latches only)")
        if not c.param("EN_POLARITY"):
            raise Unsupported(f"{_where(c)}: a latch transparent while its gated clock is low")
        if self.edge != 1:
            raise Unsupported(f"{_where(c)}: a latch on a gated clock in a falling-edge design")
        q, width = c.connections["Q"], c.param("WIDTH")
        origin = self.public_name(q) or c.name
        name = self.st_names.fresh(origin)
        domain = self.clock_domain(en[0], _where(c))
        var = StateVar(name, width, origin, self.init_of(q, origin), cell=c.name, q_bits=tuple(q),
                       clock=domain, has_init=self.has_init(q))
        self.states.append(var)
        eff = rv = pol = None
        held = [Piece(width, Ref("s", name), 0)]
        if c.type == "$adlatch":
            eff = self.names.fresh(f"q_{name}")
            self.drive(q, Ref("w", eff), _where(c))
            pol = bool(c.param("ARST_POLARITY"))
            rv = _bits_value(c.parameters["ARST_VALUE"], f"{_where(c)} ARST_VALUE", self.xsites)
            held = [Piece(width, Ref("w", eff), 0)]
        else:
            self.drive(q, Ref("s", name), _where(c))

        def fill(c=c, var=var, held=held, eff=eff, pol=pol, rv=rv):
            d = self.next_bus(c.connections["D"], _where(c) + " D")
            data = self.fresh_wire("le")
            self.node(data, var.width, "mux", [held, d, self.gate_enable(c.connections["EN"][0])], _where(c))
            nxt = self.fresh_wire("n")
            ticked = self.hold_on_tick(var, [Piece(var.width, Ref("w", data), 0)], _where(c))
            if c.type == "$adlatch":
                rst = self.bus(c.connections["ARST"], _where(c) + " ARST")
                rst_next = self.next_bus(c.connections["ARST"], _where(c) + " ARST")
                self.node(eff, var.width, "arst", [pol, rst, Piece(var.width, None, 0, rv),
                                                   [Piece(var.width, Ref("s", var.name), 0)]], _where(c))
                self.node(nxt, var.width, "arst", [pol, rst_next, Piece(var.width, None, 0, rv), ticked],
                          _where(c))
            else:
                self.node(nxt, var.width, "bus", [ticked], _where(c))
            var.next = nxt
        self.deferred.append(fill)
        note = ("a latch on a gated clock is transparent in the high phase after a rising edge whose gate "
                "enable was high and closes on the falling edge; it is modelled as a register taking the "
                "next values of the flip-flops feeding it (inputs never reach it directly)")
        if note not in self.assumptions:
            self.assumptions.append(note)

    def latch_general(self, c):
        """A general level-sensitive latch (`$dlatch`/`$adlatch` whose enable is not
        a clock gate): transparent while its enable is asserted, holding
        otherwise. The output reads `en ? D : q` before the edge. After the edge,
        `settle_general_latches` evaluates the same network with updated state.
        Asynchronous clear dominates both phases. A set/reset latch (`$dlatchsr`,
        or `$sr` with no enable) reads `((en ? D : q) | set) & ~clr` per bit."""
        if self.multiclock:
            raise Unsupported(f"{_where(c)}: a general level-sensitive latch (enable not a clock gate) "
                              f"in a multi-clock design; only latches on declared clock gates are "
                              f"modelled across domains")
        q, width = c.connections["Q"], c.param("WIDTH")
        origin = self.public_name(q) or c.name
        name = self.st_names.fresh(origin)
        var = StateVar(name, width, origin, self.init_of(q, origin), cell=c.name, q_bits=tuple(q),
                       has_init=self.has_init(q))
        self.states.append(var)
        self.general_latches.append(var)
        en_pol = bool(c.param("EN_POLARITY")) if c.type != "$sr" else True
        is_arst = c.type == "$adlatch"
        out = self.fresh_wire("ql")
        self.drive(q, Ref("w", out), _where(c))

        def fill(c=c, var=var, en_pol=en_pol, out=out, is_arst=is_arst):
            stored = [Piece(var.width, Ref("s", var.name), 0)]
            if c.type in ("$dlatchsr", "$sr"):
                if c.type == "$sr":
                    trans = stored
                else:
                    en = self._level(c, "EN", 1, True)
                    d = self.bus(c.connections["D"], _where(c) + " D")
                    w = self.fresh_wire("lt")
                    self.node(w, var.width, "mux", [stored, d, en], _where(c))
                    trans = [Piece(var.width, Ref("w", w), 0)]
                set_ = self._level(c, "SET", var.width, True)
                keep = self._level(c, "CLR", var.width, False)
                self._set_clear(out, var.width, trans, set_, keep, _where(c))
                var.next = out
                return
            en = self.bus(c.connections["EN"], _where(c) + " EN")
            if not en_pol:
                w = self.fresh_wire("en")
                self.node(w, 1, "not", [False, 1, en], _where(c))
                en = [Piece(1, Ref("w", w), 0)]
            d = self.bus(c.connections["D"], _where(c) + " D")
            if is_arst:
                trans = self.fresh_wire("lt")
                self.node(trans, var.width, "mux",
                          [[Piece(var.width, Ref("s", var.name), 0)], d, en], _where(c))
                pol = bool(c.param("ARST_POLARITY"))
                rv = _bits_value(c.parameters["ARST_VALUE"], f"{_where(c)} ARST_VALUE", self.xsites)
                rst = self.bus(c.connections["ARST"], _where(c) + " ARST")
                self.node(out, var.width, "arst",
                          [pol, rst, Piece(var.width, None, 0, rv),
                           [Piece(var.width, Ref("w", trans), 0)]], _where(c))
            else:
                self.node(out, var.width, "mux",
                          [[Piece(var.width, Ref("s", var.name), 0)], d, en], _where(c))
            var.next = out
        self.deferred.append(fill)
        note = ("transparent latch outputs are sampled before the edge. Their stored values also "
                "settle after any edge while the current inputs are still applied")
        if note not in self.assumptions:
            self.assumptions.append(note)

    def settle_general_latches(self) -> None:
        if not self.general_latches or self.clock_name is None:
            return

        # Evaluate the latch cones again. A raw latch-state read uses the
        # pre-edge transparent value, which a closing latch must retain.
        updated = {v.name: Ref("w", v.next) for v in [*self.states, *self.memories] if v.next is not None}
        needed = set()
        pending = [v.next for v in self.general_latches]
        while pending:
            name = pending.pop()
            if name not in needed:
                needed.add(name)
                pending.extend(self.nodes[name].refs())

        settled: dict[str, Ref] = {}

        def substitute(arg):
            if isinstance(arg, Piece):
                return replace(arg, ref=substitute(arg.ref))
            if isinstance(arg, list):
                return [substitute(part) for part in arg]
            if isinstance(arg, Ref):
                if arg.space == "s":
                    return updated.get(arg.name, arg)
                if arg.space == "w":
                    return settled.get(arg.name, arg)
            return arg

        for node in self.order():
            if node.name not in needed:
                continue
            if node.op == "cutOut":
                raise Unsupported(f"{node.origin}: a cut output feeding a general latch needs a flat model")
            args = [substitute(arg) for arg in node.args]
            if args != node.args:
                name = self.fresh_wire("ql")
                self.node(name, node.width, node.op, args, node.origin, node.ty)
                settled[node.name] = Ref("w", name)

        for latch in self.general_latches:
            if latch.next in settled:
                latch.next = settled[latch.next].name

    # -- clock gates ----------------------------------------------------------------

    def collect_gates(self) -> None:
        """Instances of the design's clock gates: gated clock bit -> (root clock
        bit, enable bits, instance). A flip-flop on a gated clock is modelled on
        the root clock with an enable: a latch-based gate passes an edge exactly
        when its enable was high during the cycle before it."""
        self.gates: dict[int, tuple] = {}
        self.gate_cells: set[str] = set()
        self.gate_en: dict[int, Bus] = {}
        specs = self.design.clock_gates if self.design else {}
        for c in self.mod.cells.values():
            spec = specs.get(c.type)
            if spec is None:
                continue
            conn = c.connections
            try:
                root, gclk = conn[spec["clock"]], conn[spec["gated"]]
                ens = [conn[e] for e in spec["enable"]]
            except KeyError as exc:
                raise Unsupported(f"clock gate {c.name} ({c.type}): pin {exc} is not connected") from exc
            if len(root) != 1 or len(gclk) != 1 or any(len(e) != 1 for e in ens) or isinstance(gclk[0], str):
                raise Unsupported(f"clock gate {c.name}: pins must be single bits")
            if root[0] in self.gates:
                raise Unsupported(f"clock gate {c.name} gates the gated clock of {self.gates[root[0]][2]}")
            self.gates[gclk[0]] = (root[0], [e[0] for e in ens], c.name)
            self.gate_cells.add(c.name)
            self.assumptions.append(f"clock gate {c.name} ({c.type}): a flip-flop on its gated clock takes D "
                                    f"on a clock edge iff {' | '.join(spec['enable'])} was high in that cycle")

    def root_clock(self, bit):
        return self.gates[bit][0] if bit in self.gates else bit

    def clock_domain(self, bit, what: str) -> str | None:
        """The declared domain of a clock pin (through a declared clock gate)."""
        if not self.multiclock:
            return None
        if isinstance(bit, str):
            raise Unsupported(f"{what}: clock pin is a constant")
        root = self.root_clock(bit)
        name = self.domain_bits.get(root)
        if name is None:
            raise Unsupported(f"{what}: clocked by {self.netname(root)!r}, which is not a declared clock "
                              f"({', '.join(self.clocks)})")
        return name

    def tick(self, domain: str | None) -> Bus | None:
        """The 1-bit `tick_<clk>` input of a domain, in a multi-clock model."""
        if not self.multiclock or domain is None:
            return None
        field = self.tick_fields.get(domain)
        if field is None:
            raise Unsupported(f"no tick input for clock {domain!r}")
        return [Piece(1, Ref("i", field), 0)]

    def hold_on_tick(self, var: StateVar, data: Bus, what: str) -> Bus:
        """`tick ? data : s` for a register of `var`'s domain."""
        tick = self.tick(var.clock)
        if tick is None:
            return data
        w = self.fresh_wire("tk")
        self.node(w, var.width, "mux", [[Piece(var.width, Ref("s", var.name), 0)], data, tick], what)
        return [Piece(var.width, Ref("w", w), 0)]

    def gate_enable(self, gbit: int) -> Bus:
        """The OR of a gate's enables, as a 1-bit bus (one node per gate)."""
        if gbit not in self.gate_en:
            root, ens, gname = self.gates[gbit]
            buses = [self.bus((e,), f"clock gate {gname} enable") for e in ens]
            acc = buses[0]
            for b in buses[1:]:
                w = self.fresh_wire("ge")
                self.node(w, 1, "or", [False, 1, acc, b], f"clock gate {gname}")
                acc = [Piece(1, Ref("w", w), 0)]
            self.gate_en[gbit] = acc
        return self.gate_en[gbit]

    def setup_clock_ratios(self) -> None:
        """`[clock] related`: declare a fixed integer ratio between two clock
        domains. `fast` has `ratio` rising edges per `slow` edge, phase-aligned
        (`slow` ticks on every `ratio`-th `fast` tick). The free `tick_<clk>`
        semantics stays the default: a relation only constrains the two named
        clocks, by an auxiliary phase counter (state) and an assumption tying the
        slow tick to `tick_fast && counter == ratio - 1`. A `ratio` of 1 means
        the two clocks tick together."""
        if not self.multiclock or not self.is_top:
            return
        for rel in self.clock_relations:
            fast, slow, ratio = rel["fast"], rel["slow"], rel["ratio"]
            what = f"clock ratio {fast} x{ratio}"
            tick_fast = [Piece(1, Ref("i", self.tick_fields[fast]), 0)]
            tick_slow = [Piece(1, Ref("i", self.tick_fields[slow]), 0)]
            if ratio == 1:
                eq = self.fresh_wire("pc")
                self.node(eq, 1, "eq", [False, 1, tick_fast, tick_slow], what)
                self.checks.append(Check(self.names.fresh(f"ratio_{slow}"), "assume",
                                         [Piece(1, None, 0, 1)], [Piece(1, Ref("w", eq), 0)],
                                         f"{what} ({fast} and {slow} tick together)", internal=False))
                self.assumptions.append(f"{what}: {fast} and {slow} tick together")
                continue
            width = max(1, (ratio - 1).bit_length())
            cnt_name = self.st_names.fresh(f"_phase_{slow}")
            cnt = StateVar(cnt_name, width, f"{what} phase counter", init=0,
                           cell=f"$asiclib_ratio_{slow}", aux=True, has_init=True)
            self.states.append(cnt)
            cnt_bus = [Piece(width, Ref("s", cnt_name), 0)]
            one = [Piece(width, None, 0, 1)]
            wrap_at = [Piece(width, None, 0, ratio - 1)]
            inc = self.fresh_wire("pc")
            self.node(inc, width, "add", [False, width, cnt_bus, one], what)
            wrap = self.fresh_wire("pc")
            self.node(wrap, 1, "eq", [False, 1, cnt_bus, wrap_at], what)
            rolled = self.fresh_wire("pc")
            self.node(rolled, width, "mux",
                      [[Piece(width, Ref("w", inc), 0)], [Piece(width, None, 0, 0)],
                       [Piece(1, Ref("w", wrap), 0)]], what)
            nxt = self.fresh_wire("pc")
            self.node(nxt, width, "mux", [cnt_bus, [Piece(width, Ref("w", rolled), 0)], tick_fast],
                      what)
            cnt.next = nxt
            # assume `tick_slow == (tick_fast && counter == ratio - 1)`
            gated = self.fresh_wire("pc")
            self.node(gated, 1, "and", [False, 1, tick_fast, [Piece(1, Ref("w", wrap), 0)]], what)
            eq = self.fresh_wire("pc")
            self.node(eq, 1, "eq", [False, 1, tick_slow, [Piece(1, Ref("w", gated), 0)]], what)
            self.checks.append(Check(self.names.fresh(f"ratio_{slow}"), "assume",
                                     [Piece(1, None, 0, 1)], [Piece(1, Ref("w", eq), 0)],
                                     f"{what} ({slow} ticks once per {ratio} {fast} ticks)",
                                     internal=False))
            self.assumptions.append(f"{what}: {slow} ticks once per {ratio} {fast} ticks "
                                    f"(phase-aligned; the free tick input is constrained by an assumption)")

    def init_of(self, q, origin: str) -> int:
        raw = self.net_attr(q, "init")
        if raw is None:
            return 0
        return _bits_value(str(raw), f"init of {origin}", self.xsites)

    def has_init(self, q) -> bool:
        """Whether the register's output net carries an `init` attribute (a Verilog
        `initial` value) with at least one defined bit."""
        raw = self.net_attr(q, "init")
        return raw is not None and any(ch in "01" for ch in str(raw))

    def net_attr(self, bits, attr: str):
        for name in self._by_bits().get(tuple(bits), []):
            if attr in self.mod.net_attributes.get(name, {}):
                return self.mod.net_attributes[name][attr]
        return None

    def memory(self, c: Cell) -> None:
        p = c.param
        size, width, offset, abits = p("SIZE"), p("WIDTH"), p("OFFSET"), p("ABITS")
        origin = c.parameters.get("MEMID", c.name).lstrip("\\")
        name = self.st_names.fresh(origin)
        init_text = str(c.parameters.get("INIT", ""))
        words = [0] * size
        if init_text and set(init_text) != {"x"}:
            if any(ch not in "01" for ch in init_text):
                self.xsites.append(f"memory {origin}: undefined INIT bits taken as 0")
            bits = "".join("1" if ch == "1" else "0" for ch in init_text)
            value = int(bits, 2)
            words = [(value >> (k * width)) & ((1 << width) - 1) for k in range(size)]
        mem = Memory(name, origin, size, width, offset, words, cell=c.name)
        self.memories.append(mem)
        n_rd, n_wr = p("RD_PORTS"), p("WR_PORTS")
        conn = c.connections
        rd_data = conn["RD_DATA"]
        sync_reads = []

        def port_clock(bit, pol: int, what: str) -> str | None:
            if self.multiclock:
                if pol != 1:
                    raise Unsupported(f"{what}: a falling-edge memory port in a multi-clock design")
                return self.clock_domain(bit, what)
            if bit != self._clk_bit or pol != self.edge:
                raise Unsupported(f"{what}: on another clock or edge")
            return None

        for k in range(n_rd):
            data = rd_data[k * width:(k + 1) * width]
            if (p("RD_CLK_ENABLE") >> k) & 1:
                domain = port_clock(conn["RD_CLK"][k], (p("RD_CLK_POLARITY") >> k) & 1,
                                    f"{_where(c)} read port {k}")
                word = lambda param: _bits_value(
                    str(c.parameters[param])[::-1][k * width:(k + 1) * width][::-1] or "0",
                    f"{origin} read port {k} {param}", self.xsites)
                init_bits = str(c.parameters.get("RD_INIT_VALUE", ""))[::-1][k * width:(k + 1) * width]
                reg = StateVar(self.st_names.fresh(f"{name}_rd{k}"), width, f"{origin} read port {k}",
                               word("RD_INIT_VALUE"), cell=f"{c.name}#rd{k}", clock=domain,
                               has_init=self.has_init(data) or any(ch in "01" for ch in init_bits))
                self.states.append(reg)
                arst = conn["RD_ARST"][k] != "0"
                if arst:  # visible value while reset is asserted: like a $adff
                    eff = self.names.fresh(f"q_{reg.name}")
                    self.drive(data, Ref("w", eff), f"{_where(c)} read port {k}")
                else:
                    eff = None
                    self.drive(data, Ref("s", reg.name), f"{_where(c)} read port {k}")
                sync_reads.append((k, reg, eff, word("RD_ARST_VALUE"), word("RD_SRST_VALUE"),
                                   bool((p("RD_CE_OVER_SRST") >> k) & 1)))
            else:
                w = self.fresh_wire("rd")
                self.drive(data, Ref("w", w), f"{_where(c)} read port {k}")
                def fill_async(k=k, w=w):
                    addr = self.bus(conn["RD_ADDR"][k * abits:(k + 1) * abits], f"{origin} read addr {k}")
                    self.node(w, width, "memRead", [Ref("s", name), offset, addr], _where(c))
                self.deferred.append(fill_async)
                self.xsites.append(f"memory {origin} read port {k}: out-of-range address reads 0")
        write_clocks = []
        for j in range(n_wr):
            if not (p("WR_CLK_ENABLE") >> j) & 1:
                raise Unsupported(f"{_where(c)}: asynchronous write port {j}")
            write_clocks.append(port_clock(conn["WR_CLK"][j], (p("WR_CLK_POLARITY") >> j) & 1,
                                           f"{_where(c)} write port {j}"))
        mem.write_clocks = write_clocks
        if n_wr > 1:
            self.xsites.append(f"memory {origin}: colliding writes resolve in port order (later wins)")

        def fill(mem=mem):
            cur: Ref | str = Ref("s", name)
            after: list = []
            for j in range(n_wr):
                nxt = self.fresh_wire("m")
                sl = lambda bits, w: bits[j * w:(j + 1) * w]
                en = self.bus(sl(conn["WR_EN"], width), f"{origin} write enable {j}")
                tick = self.tick(write_clocks[j])
                if tick is not None:
                    gated = self.fresh_wire("we")
                    self.node(gated, width, "and", [False, width, en, tick], _where(c))
                    en = [Piece(width, Ref("w", gated), 0)]
                self.node(nxt, 0, "memWrite", [cur, offset,
                                               self.bus(sl(conn["WR_ADDR"], abits), f"{origin} write addr {j}"),
                                               self.bus(sl(conn["WR_DATA"], width), f"{origin} write data {j}"),
                                               en],
                          _where(c))
                cur = Ref("w", nxt)
                after.append(cur)
            mem.next = cur.name if isinstance(cur, Ref) and cur.space == "w" else None
            tmask = p("RD_TRANSPARENCY_MASK")
            for k, reg, eff, arv, srv, ce_over in sync_reads:
                trans = [(tmask >> (k * n_wr + j)) & 1 for j in range(n_wr)]
                last = sum(trans) - 1
                if trans != [1] * (last + 1) + [0] * (n_wr - last - 1):
                    raise Unsupported(f"{_where(c)}: read port {k} transparent to a non-prefix of write ports")
                src = after[last] if last >= 0 else Ref("s", name)
                if not all(trans) and n_wr:
                    self.xsites.append(f"memory {origin} read port {k}: read-during-write returns old data")
                addr = self.bus(conn["RD_ADDR"][k * abits:(k + 1) * abits], f"{origin} read addr {k}")
                en = self.bus(conn["RD_EN"][k:k + 1], f"{origin} read enable {k}")
                rd = self.fresh_wire("r")
                self.node(rd, width, "memRead", [src, offset, addr], _where(c))
                held = Ref("w", eff) if eff else Ref("s", reg.name)
                nxt = self.fresh_wire("n")
                self.node(nxt, width, "mux", [[Piece(width, held, 0)],
                                              [Piece(width, Ref("w", rd), 0)], en], _where(c))
                if conn["RD_SRST"][k] != "0":
                    srst = self.bus(conn["RD_SRST"][k:k + 1], f"{origin} read srst {k}")
                    if ce_over:  # the enable gates the reset
                        gated = self.fresh_wire("g")
                        self.node(gated, 1, "and", [False, 1, srst, en], _where(c))
                        srst = [Piece(1, Ref("w", gated), 0)]
                    after_srst = self.fresh_wire("n")
                    self.node(after_srst, width, "mux", [[Piece(width, Ref("w", nxt), 0)],
                                                         [Piece(width, None, 0, srv)], srst], _where(c))
                    nxt = after_srst
                if eff:
                    rst = self.bus(conn["RD_ARST"][k:k + 1], f"{origin} read arst {k}")
                    self.node(eff, width, "arst", [True, rst, Piece(width, None, 0, arv),
                                                   [Piece(width, Ref("s", reg.name), 0)]], _where(c))
                    held_next = self.hold_on_tick(reg, [Piece(width, Ref("w", nxt), 0)], _where(c))
                    after_arst = self.fresh_wire("n")
                    self.node(after_arst, width, "arst", [True, rst, Piece(width, None, 0, arv),
                                                          held_next], _where(c))
                    nxt = after_arst
                elif self.tick(reg.clock) is not None:
                    held_next = self.hold_on_tick(reg, [Piece(width, Ref("w", nxt), 0)], _where(c))
                    after_tick = self.fresh_wire("n")
                    self.node(after_tick, width, "bus", [held_next], _where(c))
                    nxt = after_tick
                reg.next = nxt
        self.deferred.append(fill)

    def alias_cell(self, c: Cell) -> None:
        y = c.connections["Y"]
        if c.type == "$concat":
            src = c.connections["A"] + c.connections["B"]
        else:
            off = c.param("OFFSET")
            src = c.connections["A"][off:off + len(y)]
        if len(src) != len(y):
            raise ASIClibError(f"{_where(c)}: width mismatch")
        for yb, sb in zip(y, src):
            if isinstance(yb, str) or yb in self.driver or yb in self.alias:
                raise ASIClibError(f"net bit {yb} has more than one driver ({_where(c)})")
            self.alias[yb] = sb

    def comb(self, name: str, c: Cell) -> None:
        t, w, conn = c.type, _where(c), c.connections
        y = len(conn["Y"])
        A = lambda: self.bus(conn["A"], w + " A")
        B = lambda: self.bus(conn["B"], w + " B")
        S = lambda: self.bus(conn["S"], w + " S")
        sa = bool(c.param("A_SIGNED")) if "A_SIGNED" in c.parameters else False
        sb = bool(c.param("B_SIGNED")) if "B_SIGNED" in c.parameters else False
        if t in UNARY:
            self.node(name, y, UNARY[t], [sa, y, A()], w)
        elif t in BINARY:
            if sa != sb:
                raise Unsupported(f"{w}: A_SIGNED != B_SIGNED")
            self.node(name, y, BINARY[t], [sa, y, A(), B()], w)
        elif t in DIVMOD:
            if sa != sb:
                raise Unsupported(f"{w}: A_SIGNED != B_SIGNED")
            self.xsites.append(f"{w}: by zero gives " + ("0" if "div" in t else "A"))
            self.node(name, y, DIVMOD[t], [sa, y, A(), B()], w)
        elif t == "$pow":
            self.xsites.append(f"{w}: 0 to a negative power gives 0")
            self.node(name, y, "pow", [sa, sb, y, A(), B()], w)
        elif t == "$lut":
            table = _bits_value(str(c.parameters["LUT"]), f"{w} LUT", self.xsites)
            self.node(name, y, "lut", [y, table, A()], w)
        elif t == "$sop":
            table = _bits_value(str(c.parameters["TABLE"]), f"{w} TABLE", self.xsites)
            self.node(name, y, "sop", [y, c.param("WIDTH"), c.param("DEPTH"), table, A()], w)
        elif t in SHIFTS:
            self.node(name, y, SHIFTS[t], [sa, y, A(), B()], w)
        elif t == "$shift":
            self.node(name, y, "shift", [sa, sb, y, A(), B()], w)
        elif t == "$shiftx":
            self.xsites.append(f"{w}: bits shifted in from outside A are 0")
            self.node(name, y, "shiftx", [sb, y, A(), B()], w)
        elif t in REDUCE:
            self.node(name, y, REDUCE[t], [y, A()], w)
        elif t in LOGIC2:
            self.node(name, y, LOGIC2[t], [y, A(), B()], w)
        elif t == "$mux":
            self.node(name, y, "mux", [A(), B(), S()], w)
        elif t == "$bwmux":
            self.node(name, y, "bwmux", [A(), B(), S()], w)
        elif t == "$pmux":
            self.xsites.append(f"{w}: several select bits set gives the OR of their cases")
            self.node(name, y, "pmux", [y, A(), B(), S()], w)
        elif t == "$bmux":
            self.node(name, y, "bmux", [y, A(), S()], w)
        elif t == "$demux":
            self.node(name, y, "demux", [y, A(), S()], w)
        else:  # pragma: no cover - filtered above
            raise Unsupported(f"{w}: {t}")

    def order(self) -> list[Node]:
        """Topological order; a cycle among nodes is a combinational loop."""
        state = {}
        out: list[Node] = []
        for root in self.nodes:
            if root in state:
                continue
            stack = [(root, iter(sorted(self.nodes[root].refs())))]
            state[root] = 1
            while stack:
                name, it = stack[-1]
                dep = next(it, None)
                if dep is None:
                    stack.pop()
                    state[name] = 2
                    out.append(self.nodes[name])
                elif state.get(dep) == 1:
                    cyc = [n for n, _ in stack]
                    cyc = cyc[cyc.index(dep):]
                    raise Unsupported("combinational loop: " + " -> ".join(
                        self.nodes[n].origin or n for n in cyc))
                elif dep not in state:
                    state[dep] = 1
                    stack.append((dep, iter(sorted(self.nodes[dep].refs()))))
        return out


def _kept(m: Module) -> bool:
    return str(m.attributes.get("keep_hierarchy", "0")).strip("0") != ""


def model_name(top: str) -> str:
    return "".join(part[:1].upper() + part[1:] for part in re.split(r"[^A-Za-z0-9]+", top) if part) or "Top"


def build(netlist: Netlist, design: Design | None = None, name: str | None = None) -> Model:
    """The model of the top module; cut modules become `Model.instances`."""
    multiclock = bool(design is not None and len(design.clock_ports or []) > 1)
    b = _Builder(netlist, design, name or model_name(netlist.top), multiclock=multiclock)
    return b.build()
