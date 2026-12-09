"""Generic (Tier-0) safety checks: obligations no one had to write.

`run` derives implicit obligations from a built flat `Model` and discharges
them through the existing flows:

* **Memory address in range** (`memory`): for every memory that does not fill
  its address space (`OFFSET > 0` or `SIZE < 2^ABITS`), each write port's
  address while any write-enable bit is set, each synchronous read port's
  address while its read enable is set, and each asynchronous read port's
  address on every cycle, lie in `[OFFSET, OFFSET + SIZE)`.
* **`$pmux` one-hot select** (`pmux`): a `$pmux` Yosys built from a
  `unique` / `unique0` / `(* parallel_case *)` case statement (the cell keeps
  the `parallel_case` attribute through the normalising recipe) must have at
  most one select bit set. `full_case` cannot be used: `proc` stamps it on
  every multiplexer it builds, asked for or not. "At least one item matches"
  is therefore opt-in per case statement (`pmux_full`), as is "at most one"
  for a case without the attribute (`pmux_unique`).
* **FSM health** (`fsm`): a register whose next value is a tree of `$mux` /
  `$pmux` / async-reset nodes with only constants and the register itself at
  the leaves (Yosys `fsm_detect`-style), or one listed in `fsm`. Its encoded
  states are the leaf constants and its initial value.

  - *Reachability*: one bounded cover per state (`cover.run`, untrusted).
    A state not reached within the bound is a warning; then the tool tries to
    prove `state != S` for all of them at once (invariant re-proved in Lean),
    which upgrades the warning to "unreachable (proved)".
  - *Deadlock*: for each state S, a one-step question: from `state == S` with
    every *other* register and every input free, the declared reset held
    inactive and the design's assumptions applied, can the next state differ
    from S? If not (a bounded-0 cover is UNSAT), S is stuck under every
    input and every context: a definite deadlock once S is reachable. A state
    that can be left only in unreachable contexts is *not* reported: the
    check is sound for what it reports, not complete.

Memory and `$pmux` obligations are proved like embedded assertions: the
obligations become `assert` checks of a *derived* model and go through
`invariant.prove`, so PROVED means the checker's invariant was re-proved in
Lean for the derived model. The derived model keeps the design's top-level
assumptions and drops its own assertions and covers (they belong to `prove`
and `covers`; assuming them here would make a safety PASS depend on the
`prove` step, which is sound only once that step passes).

The derived model retains memory state within the BTOR2 expansion limit.
Above the limit, it replaces each memory read with a fresh free input and
drops the memory state. This only adds behaviours, so a proof of the
abstraction holds for the design; it is the one step here that Lean does not
check (the Lean theorem is about the derived model). A refutation, or a
reached cover, whose cone of influence touches abstracted read data may be
spurious and is reported as such (`unknown` for obligations).
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from pathlib import Path
import re
import shutil
import time

from asiclib import audit, btor, cover, invariant
from asiclib.config import Design
from asiclib.errors import ASIClibError, Unsupported
from asiclib.ir import Bus, Check, Model, Names, Node, Piece, Ref, Signal, StateVar, _where
from asiclib.netlist import Netlist

KINDS = ("memory", "pmux", "fsm_reach", "fsm_deadlock")
MAX_FSM_STATES = 64
MAX_FSM_NODES = 4000
DEFAULT_BOUND = 20


# ---------------------------------------------------------------------------
# Options


@dataclass
class Options:
    memory: bool = True
    pmux: bool = True
    pmux_full: list[str] = field(default_factory=list)    # "file.v:LINE" of case statements
    pmux_unique: list[str] = field(default_factory=list)  # opt-in "at most one" without the attribute
    pmux_skip: list[str] = field(default_factory=list)
    fsm: list[str] = field(default_factory=list)          # explicit FSM state registers
    fsm_detect: bool = True
    fsm_terminal: dict[str, list[int]] = field(default_factory=dict)
    bound: int = DEFAULT_BOUND                            # reachability cover bound
    timeout: float = 300                                  # per proof
    cover_timeout: float = 60                             # per cover per solver


_OPTION_TYPES = {"memory": bool, "pmux": bool, "pmux_full": list, "pmux_unique": list,
                 "pmux_skip": list, "fsm": list, "fsm_detect": bool, "fsm_terminal": dict,
                 "bound": int, "timeout": (int, float), "cover_timeout": (int, float)}
_LOC = re.compile(r"[^:\s]+:\d+")


def parse_options(raw: dict | None, where: str = "[safety]") -> Options:
    """Validate a `[safety]` table (for `config.load`)."""
    raw = raw or {}
    if not isinstance(raw, dict):
        raise ASIClibError(f"{where} must be a table")
    out = Options()
    for key, value in raw.items():
        if key not in _OPTION_TYPES:
            raise ASIClibError(f"{where}: unknown key {key!r}")
        types = _OPTION_TYPES[key]
        types = types if isinstance(types, tuple) else (types,)
        if type(value) not in types:
            raise ASIClibError(f"{where}: {key} has the wrong type")
        if isinstance(value, list) and not all(isinstance(x, str) and x for x in value):
            raise ASIClibError(f"{where}: {key} must be a list of non-empty strings")
        if key.startswith("pmux_") and not all(_LOC.fullmatch(x) for x in value):
            raise ASIClibError(f"{where}: {key} entries must be source locations `file.v:LINE`")
        if key == "fsm_terminal":
            for reg, states in value.items():
                if not (isinstance(states, list) and all(type(s) is int and s >= 0 for s in states)):
                    raise ASIClibError(f"{where}: fsm_terminal.{reg} must be a list of state values")
        if key == "bound" and value < 0:
            raise ASIClibError(f"{where}: bound must be nonnegative")
        if key in ("timeout", "cover_timeout") and not value > 0:
            raise ASIClibError(f"{where}: {key} must be positive")
        setattr(out, key, dict(value) if isinstance(value, dict) else
                list(value) if isinstance(value, list) else value)
    return out


# ---------------------------------------------------------------------------
# Results


@dataclass
class Obligation:
    kind: str                    # one of KINDS
    name: str                    # the derived model's check name
    origin: str                  # "safety: ..." with a source location
    status: str
    # memory/pmux: proved | refuted | unknown | vacuous | error
    # fsm_reach:   reached | unreached | unreachable | error
    # fsm_deadlock: ok | deadlock | terminal | error
    detail: str = ""
    engine: str | None = None
    cycle: int | None = None
    vcd: str | None = None
    abstract: bool = False       # its cone reads abstracted memory data
    register: str | None = None  # FSM obligations
    state: int | None = None
    reachable: bool | None = None  # fsm_deadlock: the stuck state was reached by a cover

    @property
    def warning(self) -> bool:
        return self.status in ("unreached", "unreachable") or (self.status == "deadlock" and not self.failed)

    @property
    def failed(self) -> bool:
        """A definite problem: a counterexample, a proof about nothing, a
        Lean failure, or a stuck state that is reachable."""
        return self.status in ("refuted", "vacuous") or self.detail.startswith("lean-failed") or (
            self.status == "deadlock" and self.reachable is True)

    def render(self) -> str:
        label = {"proved": "PROVED", "refuted": "REFUTED", "unknown": "UNKNOWN", "vacuous": "VACUOUS",
                 "error": "ERROR", "reached": "REACHED", "unreached": "WARN", "unreachable": "WARN",
                 "ok": "OK", "deadlock": "DEADLOCK", "terminal": "TERMINAL"}[self.status]
        text = f"  {label:9}{self.origin}"
        extra = []
        if self.status == "reached" and self.cycle is not None:
            extra.append(f"cycle {self.cycle}")
        if self.detail:
            extra.append(self.detail)
        if self.vcd and self.status != "reached":  # (a reached state's witness: in as_dict)
            extra.append(f"VCD {self.vcd}")
        return text + (f": {'; '.join(extra)}" if extra else "")

    def as_dict(self) -> dict:
        return {"kind": self.kind, "name": self.name, "origin": self.origin, "status": self.status,
                "detail": self.detail, "engine": self.engine, "cycle": self.cycle, "vcd": self.vcd,
                "abstract": self.abstract, "register": self.register, "state": self.state,
                "reachable": self.reachable, "warning": self.warning}


@dataclass
class Fsm:
    register: str     # the model's `State` field (obligations' `register`)
    rtl: str          # the RTL register name
    location: str     # "file.v:LINE" of the register, if known
    width: int
    states: list[int]
    detected: bool    # by the heuristic, not only listed

    def as_dict(self) -> dict:
        return {"register": self.register, "rtl": self.rtl, "location": self.location, "width": self.width,
                "states": self.states, "detected": self.detected}


@dataclass
class SafetyResult:
    obligations: list[Obligation] = field(default_factory=list)
    fsms: list[Fsm] = field(default_factory=list)
    abstracted: list[str] = field(default_factory=list)  # memories turned into free read data
    notes: list[str] = field(default_factory=list)
    seconds: float = 0.0
    log: str = ""

    def of(self, kind: str) -> list[Obligation]:
        return [o for o in self.obligations if o.kind == kind]

    @property
    def status(self) -> str:
        """PASS | FAIL | ERROR | SKIP, as in `asiclib check`."""
        if not self.obligations:
            return "SKIP"
        if any(o.failed for o in self.obligations):
            return "FAIL"
        if any(o.status in ("unknown", "error") for o in self.obligations):
            return "ERROR"
        return "PASS"

    @property
    def ok(self) -> bool:
        return self.status in ("PASS", "SKIP")

    @property
    def warnings(self) -> list[Obligation]:
        return [o for o in self.obligations if o.warning]

    def summary(self) -> str:
        if not self.obligations:
            return "no memories out of their address range, unique cases or FSMs to check"
        parts = []
        proofs = self.of("memory") + self.of("pmux")
        if proofs:
            counts = {s: sum(o.status == s for o in proofs) for s in ("proved", "refuted", "unknown", "vacuous", "error")}
            parts.append(f"{counts['proved']} of {len(proofs)} obligations proved" + "".join(
                f", {n} {s}" for s, n in counts.items() if n and s != "proved"))
        if self.fsms:
            reach = self.of("fsm_reach")
            dead = [o for o in self.of("fsm_deadlock") if o.status == "deadlock"]
            unreached = [o for o in reach if o.status in ("unreached", "unreachable")]
            parts.append(f"{len(self.fsms)} FSM{'s' if len(self.fsms) != 1 else ''}, "
                         f"{sum(len(f.states) for f in self.fsms)} states, "
                         f"{len(unreached)} unreached, {len(dead)} deadlocked")
        warn = len(self.warnings)
        return "; ".join(parts) + (f" ({warn} warning{'s' if warn != 1 else ''})" if warn else "")

    def render(self) -> str:
        lines = [f"SAFETY {self.status}: {self.summary()}"]
        for fsm in self.fsms:
            lines.append(f"  fsm {fsm.rtl}{_suffix(fsm.location)} ({fsm.width} bits): states "
                         + ", ".join(str(s) for s in fsm.states)
                         + ("" if fsm.detected else " (listed in [safety] fsm)"))
        lines += [o.render() for o in self.obligations]
        lines += [f"  note: {n}" for n in self.notes]
        return "\n".join(lines)

    def as_dict(self) -> dict:
        return {"status": self.status, "summary": self.summary(), "seconds": round(self.seconds, 3),
                **{kind: [o.as_dict() for o in self.of(kind)] for kind in KINDS},
                "fsms": [f.as_dict() for f in self.fsms], "abstracted_memories": self.abstracted,
                "notes": self.notes}


# ---------------------------------------------------------------------------
# Model surgery


def _const(width: int, value: int) -> Bus:
    return [Piece(width, None, 0, value & ((1 << width) - 1))]


def _wire(name: str, width: int) -> Bus:
    return [Piece(width, Ref("w", name), 0)]


def _bus_width(bus: Bus) -> int:
    return sum(p.length for p in bus)


def _map_refs(arg, mapping: dict[tuple[str, str], Ref]):
    """`arg` with every `Ref` in `mapping` replaced (buses and bare refs)."""
    if isinstance(arg, list):
        return [replace(p, ref=mapping[(p.ref.space, p.ref.name)])
                if p.ref is not None and (p.ref.space, p.ref.name) in mapping else p for p in arg]
    if isinstance(arg, Ref):
        return mapping.get((arg.space, arg.name), arg)
    return arg


def _names_of(model: Model) -> Names:
    names = Names()
    names.used |= {"s", "i", model.name} | {n.name for n in model.nodes}
    return names


class _Builder:
    """New nodes and checks on top of a base model, under fresh names."""

    def __init__(self, base: Model):
        self.base = base
        self.names = _names_of(base)
        self.names.used |= {c.name for c in base.checks}

    def node(self, hint: str, width: int, op: str, args: list, origin: str, out: list[Node]) -> Bus:
        name = self.names.fresh(hint)
        out.append(Node(name, width, op, args, origin))
        return _wire(name, width)

    def check(self, hint: str, flavor: str, en: Bus, a: Bus, origin: str) -> Check:
        return Check(self.names.fresh(hint), flavor, en, a, origin)


def _abstract(model: Model) -> tuple[Model, dict[str, str]]:
    """Memories out: every read port's data becomes a fresh input. Keeps the
    top-level assumptions only. Returns the model and {havoc input: memory}."""
    if model.instances:
        raise Unsupported("safety checks run on the flat model (no cut instances)")
    in_names = Names()
    in_names.used |= {s.name for s in model.inputs}
    mem_of = _memory_of(model)
    inputs = list(model.inputs)
    nodes = []
    havoc: dict[str, str] = {}
    for n in model.nodes:
        if n.op == "memWrite":
            continue
        if n.op == "memRead":
            inp = in_names.fresh(f"{n.name}_data")
            inputs.append(Signal(inp, n.width, f"{mem_of[n.name]} read data (abstracted)"))
            havoc[inp] = mem_of[n.name]
            nodes.append(Node(n.name, n.width, "bus", [[Piece(n.width, Ref("i", inp), 0)]], n.origin))
        else:
            nodes.append(n)
    checks = list(model.assumes())
    return replace(model, inputs=inputs, memories=[], nodes=nodes, checks=checks), havoc


def _memory_of(model: Model) -> dict[str, str]:
    """memRead / memWrite node -> the memory (state) name it reads or writes."""
    out: dict[str, str] = {}
    for n in model.nodes:
        if n.op in ("memRead", "memWrite"):
            src = n.args[0]
            if isinstance(src, Ref) and src.space == "s":
                out[n.name] = src.name
            elif isinstance(src, Ref) and src.name in out:
                out[n.name] = out[src.name]
    return out


def _inputs_in_cone(model: Model, roots: list) -> set[str]:
    """Input names the buses `roots` depend on, through any number of steps."""
    states = {v.name: v for v in model.states}
    found: set[str] = set()
    seen: set[str] = set()
    pending = list(roots)
    while pending:
        refs = [p.ref for b in pending if isinstance(b, list) for p in b if p.ref is not None]
        for n in model.cone(pending):
            for a in n.args:
                if isinstance(a, list):
                    refs += [p.ref for p in a if p.ref is not None]
                elif isinstance(a, Ref):
                    refs.append(a)
        pending = []
        for r in refs:
            if r.space == "i":
                found.add(r.name)
            elif r.space == "s" and r.name in states and r.name not in seen:
                seen.add(r.name)
                if states[r.name].next:
                    pending.append(states[r.name].next)
    return found


# ---------------------------------------------------------------------------
# Source locations


def _src_locs(src: str) -> list[tuple[str, int]]:
    out = []
    for entry in str(src or "").split("|"):
        m = re.match(r"(.*?):(\d+)(?:\.\d+)?(?:-\d+(?:\.\d+)?)?$", entry.strip())
        if m:
            out.append((m.group(1).replace("\\", "/").split("/")[-1], int(m.group(2))))
    return out


def _origin_loc(origin: str) -> str:
    m = re.search(r"\(([^()]*)\)\s*$", origin or "")
    locs = _src_locs(m.group(1)) if m else []
    return f"{locs[-1][0]}:{locs[-1][1]}" if locs else ""


def _matches(locs: list[tuple[str, int]], wanted: list[str]) -> bool:
    for w in wanted:
        file, line = w.rsplit(":", 1)
        file = file.replace("\\", "/").split("/")[-1]
        if any(f == file and n == int(line) for f, n in locs):
            return True
    return False


def _suffix(loc: str) -> str:
    return f" ({loc})" if loc else ""


# ---------------------------------------------------------------------------
# Obligations: memories


@dataclass
class _Goal:
    ob: Obligation
    check: Check
    nodes: list[Node]


def _memory_goals(model: Model, b: _Builder) -> list[_Goal]:
    mem_of = _memory_of(model)
    goals: list[_Goal] = []
    for mem in model.memories:
        reads = [n for n in model.nodes if n.op == "memRead" and mem_of.get(n.name) == mem.name]
        writes = []
        cur = mem.next
        while cur is not None:
            n = model.node(cur)
            writes.append(n)
            src = n.args[0]
            cur = src.name if isinstance(src, Ref) and src.space == "w" else None
        writes.reverse()
        # synchronous read ports: Yosys port k is the register `<cell>#rd<k>`
        port_of: dict[str, int] = {}
        enable_of: dict[str, Bus] = {}
        for v in model.states:
            m = re.fullmatch(re.escape(mem.cell) + r"#rd(\d+)", v.cell or "")
            if m and v.next:
                for n in model.cone([v.next]):
                    if n.op == "memRead" and n.name in {r.name for r in reads}:
                        port_of[n.name] = int(m.group(1))
                    if n.op == "mux" and any(p.ref is not None and p.ref.name in {r.name for r in reads}
                                             for p in n.args[1]):
                        rd = next(p.ref.name for p in n.args[1] if p.ref is not None)
                        enable_of[rd] = n.args[2]
        free = iter(k for k in range(len(reads) + len(port_of)) if k not in port_of.values())
        lo, hi = mem.offset, mem.offset + mem.size
        loc = _origin_loc((reads or writes)[0].origin) if reads or writes else ""
        what = f"address < {hi}" if lo == 0 else f"address in [{lo}, {hi})"
        ports = [("read", port_of.get(n.name, None), n, n.args[2], enable_of.get(n.name)) for n in reads]
        ports = [(kind, k if k is not None else next(free), n, addr, en) for kind, k, n, addr, en in ports]
        ports.sort(key=lambda p: p[1])
        ports += [("write", j, n, n.args[2], n.args[4]) for j, n in enumerate(writes)]
        for kind, k, n, addr, en in ports:
            abits = _bus_width(addr)
            if lo == 0 and hi >= (1 << abits):
                continue
            nodes: list[Node] = []
            hint = f"safety_{mem.name}_{kind[0]}{k}"
            top = b.node(f"{hint}_lt", 1, "lt", [False, 1, addr, _const(max(1, hi.bit_length()), hi)],
                         n.origin, nodes)
            if lo:
                low = b.node(f"{hint}_ge", 1, "ge", [False, 1, addr, _const(max(1, lo.bit_length()), lo)],
                             n.origin, nodes)
                top = b.node(f"{hint}_in", 1, "logicAnd", [1, low, top], n.origin, nodes)
            if en is None:
                enable = _const(1, 1)
            elif _bus_width(en) == 1:
                enable = en
            else:
                enable = b.node(f"{hint}_en", 1, "reduceOr", [1, en], n.origin, nodes)
            origin = f"safety: memory {mem.origin} {kind} port {k} {what}{_suffix(loc)}"
            chk = b.check(hint, "assert", enable, top, origin)
            goals.append(_Goal(Obligation("memory", chk.name, origin, "unknown"), chk, nodes))
    return goals


# ---------------------------------------------------------------------------
# Obligations: $pmux


def _pmux_goals(model: Model, netlist: Netlist | None, opts: Options, b: _Builder,
                notes: list[str]) -> list[_Goal]:
    cells = {}
    if netlist is not None:
        cells = {_where(c): c for c in netlist.top_module.cells.values() if c.type == "$pmux"}
    elif not (opts.pmux_full or opts.pmux_unique):
        notes.append("no netlist given: `unique` case statements were not looked for")
    goals: list[_Goal] = []
    for n in model.nodes:
        if n.op != "pmux":
            continue
        cell = cells.get(n.origin)
        src = cell.attributes.get("src", "") if cell is not None else (
            re.search(r"\(([^()]*)\)\s*$", n.origin).group(1) if re.search(r"\(([^()]*)\)\s*$", n.origin) else "")
        locs = _src_locs(src)
        if _matches(locs, opts.pmux_skip):
            continue
        parallel = cell is not None and str(cell.attributes.get("parallel_case", "0")).strip("0") != ""
        unique = parallel or _matches(locs, opts.pmux_unique)
        full = _matches(locs, opts.pmux_full)
        sel = n.args[3]
        ws = _bus_width(sel)
        loc = f"{locs[-1][0]}:{locs[-1][1]}" if locs else _origin_loc(n.origin)
        cell_name = cell.name if cell is not None else n.name
        why = "unique/parallel_case" if parallel else "[safety] pmux_unique"
        if unique and ws > 1:
            nodes: list[Node] = []
            hint = f"safety_onehot_{n.name}"
            dec = b.node(f"{hint}_dec", ws, "sub", [False, ws, sel, _const(1, 1)], n.origin, nodes)
            both = b.node(f"{hint}_and", ws, "and", [False, ws, sel, dec], n.origin, nodes)
            ok = b.node(hint, 1, "logicNot", [1, both], n.origin, nodes)
            origin = f"safety: case at {loc or cell_name} ({why}): at most one item matches"
            chk = b.check(hint, "assert", _const(1, 1), ok, origin)
            goals.append(_Goal(Obligation("pmux", chk.name, origin, "unknown"), chk, nodes))
        if full:
            nodes = []
            hint = f"safety_full_{n.name}"
            ok = b.node(hint, 1, "reduceOr", [1, sel], n.origin, nodes)
            origin = f"safety: case at {loc or cell_name} ([safety] pmux_full): at least one item matches"
            chk = b.check(hint, "assert", _const(1, 1), ok, origin)
            goals.append(_Goal(Obligation("pmux", chk.name, origin, "unknown"), chk, nodes))
    return goals


# ---------------------------------------------------------------------------
# FSMs


def _slice(bus: Bus, lo: int, length: int) -> Bus:
    out, at = [], 0
    for p in bus:
        a, z = max(lo, at), min(lo + length, at + p.length)
        if a < z:
            if p.ref is None:
                out.append(Piece(z - a, None, 0, (p.value >> (a - at)) & ((1 << (z - a)) - 1)))
            else:
                out.append(Piece(z - a, p.ref, p.lo + a - at))
        at += p.length
    return out


def fsm_states(model: Model, v: StateVar) -> list[int] | None:
    """The encoded states of `v` if its next value is a mux tree of constants
    and `v` itself, else None."""
    if not v.next:
        return None
    leaves: set[int] = {v.init}
    seen: set[str] = set()
    stack: list[Bus] = [_wire(v.next, v.width)]
    while stack:
        bus = stack.pop()
        if _bus_width(bus) != v.width:
            return None
        if all(p.ref is None for p in bus):
            value, at = 0, 0
            for p in bus:
                value |= p.value << at
                at += p.length
            leaves.add(value)
            continue
        if len(bus) != 1 or bus[0].lo != 0:
            return None
        ref = bus[0].ref
        if ref.space == "s" and ref.name == v.name:
            continue
        if ref.space != "w":
            return None
        if ref.name in seen:
            continue
        seen.add(ref.name)
        if len(seen) > MAX_FSM_NODES:
            return None
        n = model.node(ref.name)
        if n.width != v.width:
            return None
        if n.op == "bus":
            stack.append(n.args[0])
        elif n.op == "mux":
            stack += [n.args[0], n.args[1]]
        elif n.op == "pmux":
            y, default, cases, sel = n.args
            stack.append(default)
            stack += [_slice(cases, k * y, y) for k in range(_bus_width(sel))]
        elif n.op == "arst":
            leaves.add(n.args[2].value)
            stack.append(n.args[3])
        else:
            return None
        if len(leaves) > MAX_FSM_STATES:
            return None
    # states the logic decodes but never enters (`fsm_extract` reads them the same way)
    # (through the register's visible value: an async-reset or plain alias of it)
    whole = [[Piece(v.width, Ref("s", v.name), 0)]]
    for n in model.nodes:
        data = n.args[3] if n.op == "arst" else n.args[0] if n.op == "bus" else None
        if data in whole and n.width == v.width:
            whole.append(_wire(n.name, v.width))
    for n in model.nodes:
        if n.op in ("eq", "ne") and not n.args[0]:
            a, b = n.args[2], n.args[3]
            for x, c in ((a, b), (b, a)):
                if x in whole and all(p.ref is None for p in c):
                    value, at = 0, 0
                    for p in c:
                        value |= p.value << at
                        at += p.length
                    if value < (1 << v.width):
                        leaves.add(value)
        elif n.op == "logicNot" and n.args[1] in whole:
            leaves.add(0)
    if len(leaves) > MAX_FSM_STATES:
        return None
    return sorted(leaves)


def _find_fsms(model: Model, opts: Options, netlist: Netlist | None,
               result: SafetyResult) -> list[tuple[Fsm, StateVar]]:
    out = []
    wanted = {name.lstrip("\\") for name in opts.fsm}
    found = set()
    for v in model.states:
        if v.aux:
            continue
        listed = v.name in wanted or v.origin.lstrip("\\") in wanted
        if not (listed or opts.fsm_detect):
            continue
        states = fsm_states(model, v)
        if listed:
            found |= {v.name, v.origin.lstrip("\\")}
            if states is None:
                result.obligations.append(Obligation(
                    "fsm_reach", f"fsm_{v.name}", f"safety: fsm {v.origin}", "error",
                    "listed in [safety] fsm, but its next value is not a mux tree of constants and itself: "
                    "its states cannot be enumerated", register=v.name))
                continue
        elif states is None or v.width < 2 or len(states) < 2:
            continue
        loc = ""
        if netlist is not None and v.cell in netlist.top_module.cells:
            locs = _src_locs(netlist.top_module.cells[v.cell].attributes.get("src", ""))
            loc = f"{locs[-1][0]}:{locs[-1][1]}" if locs else ""
        out.append((Fsm(v.name, v.origin.lstrip("\\"), loc, v.width, states, not listed), v))
    for name in sorted(wanted - found):
        result.obligations.append(Obligation("fsm_reach", f"fsm_{name}", f"safety: fsm {name}", "error",
                                             "listed in [safety] fsm, but the model has no such register"))
    return out


def _fmt(width: int, value: int) -> str:
    return f"{width}'d{value}"


def _reset_input(model: Model, design: Design | None) -> tuple[Signal, int] | None:
    if design is None or not design.reset:
        return None
    for sig in model.inputs:
        if sig.width == 1 and sig.origin.lstrip("\\") == design.reset:
            return sig, 1 if design.reset_active_low else 0
    return None


def _combinational(base: Model) -> tuple[Model, dict[str, str]]:
    """Every register becomes a free input: one-step questions from any state."""
    in_names = Names()
    in_names.used |= {s.name for s in base.inputs}
    mapping: dict[tuple[str, str], Ref] = {}
    inputs = list(base.inputs)
    for v in base.states:
        inp = in_names.fresh(f"{v.name}_now")
        inputs.append(Signal(inp, v.width, v.origin))
        mapping[("s", v.name)] = Ref("i", inp)
    nodes = [replace(n, args=[_map_refs(a, mapping) for a in n.args]) for n in base.nodes]
    checks = [replace(c, en=_map_refs(c.en, mapping), a=_map_refs(c.a, mapping)) for c in base.checks]
    model = replace(base, inputs=inputs, states=[], nodes=nodes, checks=checks, outputs=[])
    return model, {k[1]: r.name for k, r in mapping.items()}


# ---------------------------------------------------------------------------
# Running


def _prove_goals(base: Model, goals: list[_Goal], work: Path, timeout: float, design: Design | None,
                 havoc: dict[str, str], log: list[str], label: str = "all") -> None:
    """Prove the goals jointly; split on failure to say which one fails."""
    def derive(gs: list[_Goal]) -> Model:
        return replace(base, nodes=base.nodes + [n for g in gs for n in g.nodes],
                       checks=base.checks + [g.check for g in gs])

    def one(gs: list[_Goal], name: str) -> invariant.ProveResult:
        model = derive(gs)
        wd = work / name
        wd.mkdir(parents=True, exist_ok=True)
        try:
            return invariant.prove(model, wd, timeout, check_vacuity=False,
                                   design=None if havoc else design, vcd_path=wd / "cex.vcd")
        except (ASIClibError, OSError) as exc:
            return invariant.ProveResult("error", "", None, None, 0.0, str(exc))

    def settle(g: _Goal, r: invariant.ProveResult) -> None:
        g.ob.engine = r.engine or None
        abstract = bool(_inputs_in_cone(derive([g]), [g.check.en, g.check.a]) & set(havoc))
        g.ob.abstract = abstract
        if r.status == "proved":
            g.ob.status = "proved"
            g.ob.detail = f"invariant from {r.engine}, re-proved in Lean"
        elif r.status == "refuted":
            g.ob.vcd = r.vcd_path
            if abstract:
                g.ob.status = "unknown"
                g.ob.detail = "counterexample reads abstracted memory contents (may be spurious)"
            else:
                g.ob.status = "refuted"
                g.ob.detail = "counterexample found"
        elif r.status == "lean-failed":
            g.ob.status = "error"
            g.ob.detail = "lean-failed: the checker's invariant did not re-prove (a bug: please report)"
        elif r.status == "error":
            g.ob.status = "error"
            g.ob.detail = r.log.strip().splitlines()[0] if r.log.strip() else "error"
        else:
            g.ob.status = "unknown"
            g.ob.detail = "the model checker found neither an invariant nor a counterexample"

    joint = one(goals, label)
    log.append(f"[safety {label}] {joint.status}\n{joint.log[-4000:]}")
    if joint.status == "proved" or len(goals) == 1:
        for g in goals:
            settle(g, joint)
        return
    with ThreadPoolExecutor(max_workers=min(4, len(goals))) as pool:
        results = list(pool.map(lambda g: one([g], f"{label}_{g.check.name}"), goals))
    for g, r in zip(goals, results):
        log.append(f"[safety {g.check.name}] {r.status}\n{r.log[-2000:]}")
        settle(g, r)


def _check_vacuity(base: Model, goals: list[_Goal], work: Path, log: list[str]) -> None:
    """With assumptions, a proof may hold because no trace meets them."""
    proved = [g for g in goals if g.ob.status == "proved"]
    if not proved or not base.assumes():
        return
    model = replace(base, nodes=base.nodes + [n for g in proved for n in g.nodes],
                    checks=base.checks + [g.check for g in proved])
    try:
        vac = audit.check_non_vacuity(model, work / "vacuity", timeout=60.0)
    except (ASIClibError, OSError) as exc:
        for g in proved:
            g.ob.detail += f"; non-vacuity not checked ({exc})"
        return
    log.append(f"[safety vacuity] {vac.summary}")
    if "assumptions are unsatisfiable" in vac.summary:
        for g in proved:
            g.ob.status = "vacuous"
            g.ob.detail = "the design's assumptions admit no trace"
        return
    for g in proved:
        if g.check.origin in vac.dead_assertions:
            g.ob.detail += "; its enable is never reachable (holds vacuously)"


def _fsm_reach(base: Model, fsms, work: Path, opts: Options, havoc: dict[str, str],
               log: list[str]) -> list[Obligation]:
    b = _Builder(base)
    nodes: list[Node] = []
    covers: list[Check] = []
    obs: list[Obligation] = []
    for fsm, v in fsms:
        for s in fsm.states:
            hit = b.node(f"safety_is_{v.name}_{s}", 1, "eq", [False, 1, _wire_state(v), _const(v.width, s)],
                         "safety", nodes)
            origin = f"safety: fsm {v.origin} reaches {_fmt(v.width, s)}{_suffix(fsm.location)}"
            chk = b.check(f"reach_{v.name}_{s}", "cover", _const(1, 1), hit, origin)
            covers.append(chk)
            obs.append(Obligation("fsm_reach", chk.name, origin, "error", register=v.name, state=s,
                                  abstract=bool(_inputs_in_cone(base, [_wire_state(v)]) & set(havoc))))
    if not covers:
        return obs
    model = replace(base, nodes=base.nodes + nodes, checks=base.checks + covers)
    results = cover.run(model, work / "reach", opts.bound, opts.cover_timeout)
    for ob, r in zip(obs, results):
        ob.engine = r.engine
        if r.status == "reached":
            ob.status, ob.cycle = "reached", r.cycle
            ob.vcd = str(r.vcd) if r.vcd else None
            if ob.abstract:
                ob.detail = "witness reads abstracted memory contents (may be spurious)"
        elif r.status == "unreached":
            ob.status = "unreached"
            ob.detail = f"not reached within {opts.bound} cycles (bounded search)"
        else:
            ob.detail = (r.error or "cover search failed").strip().splitlines()[0]
            log.append(f"[safety reach {ob.name}] {r.error}")
    return obs


def _wire_state(v: StateVar) -> Bus:
    return [Piece(v.width, Ref("s", v.name), 0)]


def _prove_unreachable(base: Model, fsms, reach: list[Obligation], work: Path, opts: Options,
                       log: list[str]) -> None:
    pending = [o for o in reach if o.status == "unreached"]
    if not pending:
        return
    regs = {v.name: v for _, v in fsms}
    b = _Builder(base)
    goals = []
    for o in pending:
        v = regs[o.register]
        nodes: list[Node] = []
        ne = b.node(f"safety_not_{v.name}_{o.state}", 1, "ne", [False, 1, _wire_state(v), _const(v.width, o.state)],
                    "safety", nodes)
        chk = b.check(f"unreach_{v.name}_{o.state}", "assert", _const(1, 1), ne, o.origin)
        goals.append(_Goal(Obligation("fsm_reach", chk.name, o.origin, "unknown"), chk, nodes))
    model = replace(base, nodes=base.nodes + [n for g in goals for n in g.nodes],
                    checks=base.checks + [g.check for g in goals])
    wd = work / "unreachable"
    wd.mkdir(parents=True, exist_ok=True)
    try:
        r = invariant.prove(model, wd, opts.timeout, check_vacuity=False)
    except (ASIClibError, OSError) as exc:
        log.append(f"[safety unreachable] {exc}")
        return
    log.append(f"[safety unreachable] {r.status}\n{r.log[-2000:]}")
    if r.status == "proved":
        for o in pending:
            o.status = "unreachable"
            o.detail = f"proved unreachable (invariant from {r.engine}, re-proved in Lean): dead state"


def _fsm_deadlock(base: Model, fsms, work: Path, opts: Options, design: Design | None,
                  notes: list[str], log: list[str]) -> list[Obligation]:
    if not fsms:
        return []
    comb, now = _combinational(base)
    b = _Builder(comb)
    nodes: list[Node] = []
    checks: list[Check] = []
    rst = _reset_input(base, design)
    if rst is not None:
        sig, inactive = rst
        ok = b.node("safety_reset_inactive", 1, "eq", [False, 1, [Piece(1, Ref("i", sig.name), 0)],
                                                     _const(1, inactive)], "safety", nodes)
        checks.append(b.check("safety_assume_no_reset", "assume", _const(1, 1), ok, "safety: reset inactive"))
    elif design is not None and not design.reset:
        notes.append("no [reset] declared: a reset input counts as a way out of a state "
                     "(deadlocks behind a reset are not reported)")
    obs: list[Obligation] = []
    covers: list[Check] = []
    terminal = {k.lstrip("\\"): set(v) for k, v in opts.fsm_terminal.items()}
    for fsm, v in fsms:
        cur = [Piece(v.width, Ref("i", now[v.name]), 0)]
        nxt = _wire(v.next, v.width)
        term = terminal.get(v.name, set()) | terminal.get(v.origin.lstrip("\\"), set())
        for s in fsm.states:
            origin = f"safety: fsm {v.origin} can leave {_fmt(v.width, s)}{_suffix(fsm.location)}"
            if s in term:
                obs.append(Obligation("fsm_deadlock", f"leave_{v.name}_{s}", origin, "terminal",
                                      "declared terminal in [safety] fsm_terminal", register=v.name, state=s))
                continue
            at = b.node(f"safety_at_{v.name}_{s}", 1, "eq", [False, 1, cur, _const(v.width, s)], "safety", nodes)
            moves = b.node(f"safety_moves_{v.name}_{s}", 1, "ne", [False, 1, nxt, _const(v.width, s)],
                           "safety", nodes)
            both = b.node(f"safety_leave_{v.name}_{s}", 1, "logicAnd", [1, at, moves], "safety", nodes)
            chk = b.check(f"leave_{v.name}_{s}", "cover", _const(1, 1), both, origin)
            covers.append(chk)
            obs.append(Obligation("fsm_deadlock", chk.name, origin, "error", register=v.name, state=s))
    if covers:
        model = replace(comb, nodes=comb.nodes + nodes, checks=comb.checks + checks + covers)
        # Known initial values would exclude contexts relevant to this one-step query.
        results = cover.run(model, work / "deadlock", 0, opts.cover_timeout,
                            arbitrary_memory_init=bool(model.memories))
        pending = iter(o for o in obs if o.status != "terminal")
        for r in results:
            ob = next(pending)
            ob.engine = r.engine
            if r.status == "reached":
                ob.status = "ok"
            elif r.status == "unreached":
                ob.status = "deadlock"
                ob.detail = ("no input moves it, whatever the other registers hold"
                             + (" (reset held inactive)" if rst is not None else ""))
            else:
                ob.detail = (r.error or "search failed").strip().splitlines()[0]
                log.append(f"[safety deadlock {ob.name}] {r.error}")
    return obs


def run(model: Model, workdir: str | Path, options: Options | None = None, *,
        netlist: Netlist | None = None, design: Design | None = None) -> SafetyResult:
    """Derive and discharge the generic safety obligations of the flat `model`."""
    t0 = time.monotonic()
    opts = options or getattr(design, "safety", None) or Options()
    work = Path(workdir).resolve()
    work.mkdir(parents=True, exist_ok=True)
    for sub in ("proofs", "reach", "deadlock", "unreachable", "vacuity"):
        shutil.rmtree(work / sub, ignore_errors=True)
    result = SafetyResult()
    log: list[str] = []
    if model.instances:
        raise Unsupported("safety checks run on the flat model (no cut instances)")
    base, havoc = (replace(model, checks=model.assumes()), {}) if btor.memories_fit(model) else _abstract(model)
    result.abstracted = sorted({m.origin for m in model.memories if m.name in set(havoc.values())})
    b = _Builder(base)
    goals: list[_Goal] = []
    if opts.memory:
        goals += _memory_goals(model, b)
    if opts.pmux:
        goals += _pmux_goals(model, netlist, opts, b, result.notes)
    fsms = _find_fsms(base, opts, netlist, result) if (opts.fsm or opts.fsm_detect) else []
    result.fsms = [f for f, _ in fsms]
    if result.abstracted and (goals or fsms):
        result.notes.append("memories abstracted (read data free) for the model checker: "
                            + ", ".join(result.abstracted))

    def proofs() -> None:
        if goals:
            _prove_goals(base, goals, work / "proofs", opts.timeout, design, havoc, log)
            _check_vacuity(base, goals, work, log)

    def reach() -> list[Obligation]:
        obs = _fsm_reach(base, fsms, work, opts, havoc, log)
        _prove_unreachable(base, fsms, obs, work, opts, log)
        return obs

    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs = [pool.submit(proofs), pool.submit(reach),
                pool.submit(_fsm_deadlock, base, fsms, work, opts, design, result.notes, log)]
        _, reach_obs, dead_obs = (j.result() for j in jobs)
    reached = {(o.register, o.state): o for o in reach_obs if o.register is not None}
    for o in dead_obs:
        if o.status == "deadlock":
            r = reached.get((o.register, o.state))
            if r is not None and r.status == "reached":
                o.reachable = True
                o.detail += f"; reachable (cycle {r.cycle})"
            elif r is not None and r.status == "unreachable":
                o.reachable = False
                o.detail += "; the state is unreachable"
            else:
                o.detail += f"; not reached within {opts.bound} cycles"
    result.obligations = [g.ob for g in goals] + result.obligations + reach_obs + dead_obs
    order = {k: i for i, k in enumerate(KINDS)}
    result.obligations.sort(key=lambda o: order[o.kind])
    result.log = "\n".join(log)
    result.seconds = time.monotonic() - t0
    return result
