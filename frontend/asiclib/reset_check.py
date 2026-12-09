"""The `reset` step (Tier 0): the reset reaches a defined state.

A design that declares `[reset]` claims that, with the reset held active, its
registers end up in a known state. This step finds, for each register, whether
its next value is a constant once the reset input is fixed to its active value
and every other input and the state may be anything, and proves each constant
in Lean.

1. **Analysis** (untrusted): constant propagation over the model IR. The reset
   input is fixed to its active value, the other inputs and every register are
   free, and each register's next-state cone is evaluated. In a multi-clock
   model the `tick_<clk>` inputs are free too: an asynchronous reset dominates
   the tick, so its registers still become constant, while a register that only
   resets on its clock may stay free. Registers whose
   value is known become constants for the next cycle, so the analysis can be
   iterated: after `k` cycles, a register fed only by already-reset registers
   is constant too (a pipeline stage behind an unreset first stage, say).
   `k` is `[check] reset_cycles` (default 2). Memories and cut instances stay
   free, and the analysis only evaluates operators it knows exactly; anything
   else is "not a constant". A wrong proposal cannot make the step pass.
2. **Proof** (trusted): a Lean file with the model (`emit_lean.emit_full`)
   states, per constant register field, that a `k`-step run with the reset held
   in every input ends with that field at the constant. Each theorem is closed
   by `model_reduce` on the model's cone and the existing `cone_eq` tactic
   (`rfl` or `cells_simp` + `bv_decide`), and the file is checked by Lean.
3. **Result**: a PASS reports how many register bits reset to constants and
   names registers that do not. A datapath without a reset is normal, not a
   failure; only a Lean proof that does not check makes the step FAIL.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import tempfile
import time

from asiclib import audit, emit_lean, lean_worker
from asiclib.cuts import add_audit
from asiclib.config import Design
from asiclib.errors import ASIClibError
from asiclib.ir import Bus, Model, Node, Piece, Ref, Signal, StateVar


# ---------------------------------------------------------------------------
# Constant propagation (untrusted)

def _mask(value: int, width: int) -> int:
    return value & ((1 << width) - 1) if width > 0 else 0


def _signed(value: int, width: int) -> int:
    return value - (1 << width) if width > 0 and (value >> (width - 1)) & 1 else value


def _extend(value: int, width: int, signed: bool, to: int) -> int:
    """`ASIClib.Cells.ext`: sign- or zero-extend (or truncate) to `to` bits."""
    if to <= 0:
        return 0
    if to > width:
        return _mask(_signed(value, width) if signed else value, to)
    return _mask(value, to)


def _bus_width(bus: Bus) -> int:
    return sum(p.length for p in bus)


class _Eval:
    """Evaluate model nodes to integers (or `None` when not a constant)."""

    def __init__(self, inputs: dict[str, int | None], state: dict[str, int | None]):
        self.inputs = inputs
        self.state = state
        self.nodes: dict[str, int | None] = {}

    def ref(self, r: Ref) -> int | None:
        if r.space == "i":
            return self.inputs.get(r.name)
        if r.space == "s":
            return self.state.get(r.name)
        return self.nodes.get(r.name)

    def piece(self, p: Piece) -> int | None:
        if p.ref is None:
            return _mask(p.value, p.length)
        value = self.ref(p.ref)
        return None if value is None else _mask(value >> p.lo, p.length)

    def bus(self, b: Bus) -> int | None:
        value, shift = 0, 0
        for p in b:
            piece = self.piece(p)
            if piece is None:
                return None
            value |= piece << shift
            shift += p.length
        return value

    def node(self, n: Node) -> int | None:
        op, a = n.op, n.args
        if op == "bus":
            return self.bus(a[0])
        if op == "arst":  # `pol rst rv x`
            pol, rst, rv, x = a
            r = self.bus(rst)
            if r is None:
                return None
            return self.piece(rv) if bool(r & 1) == bool(pol) else self.bus(x)
        if op == "mux":  # `a b sel`: sel = 1 selects b
            sel = self.bus(a[2])
            if sel is None:
                return None
            return self.bus(a[1] if sel & 1 else a[0])
        if op == "bwmux":
            x, z, sel = self.bus(a[0]), self.bus(a[1]), self.bus(a[2])
            if x is None or z is None or sel is None:
                return None
            return _mask((x & ~sel) | (z & sel), n.width)
        if op == "pmux":  # `y a b sel`: a when sel = 0, else the OR of the set slices
            w, a_bus, b_bus, s_bus = a
            sel = self.bus(s_bus)
            if sel is None:
                return None
            if sel == 0:
                return self.bus(a_bus)
            b = self.bus(b_bus)
            if b is None:
                return None
            acc = 0
            for k in range(_bus_width(s_bus)):
                if (sel >> k) & 1:
                    acc |= _mask(b >> (k * w), w)
            return _mask(acc, w)
        if op == "bmux":  # `y a sel`: the w-bit slice of a selected by sel
            w, a_bus, s_bus = a
            sel = self.bus(s_bus)
            if sel is None:
                return None
            value = self.bus(a_bus)
            if value is None or sel * w >= _bus_width(a_bus):
                return 0 if value is not None else None
            return _mask(value >> (sel * w), w)
        if op == "demux":  # `y a sel`
            y, a_bus, s_bus = a
            sel = self.bus(s_bus)
            if sel is None:
                return None
            value = self.bus(a_bus)
            if value is None:
                return None
            shift = sel * _bus_width(a_bus)
            return 0 if shift >= y else _mask(_mask(value, y) << shift, y)
        if op in ("not", "pos", "neg"):
            signed, y, x_bus = a
            x = self.bus(x_bus)
            if x is None:
                return None
            x = _extend(x, _bus_width(x_bus), bool(signed), y)
            return {"not": _mask(~x, y), "pos": x, "neg": _mask(-x, y)}[op]
        if op in ("and", "or", "xor", "xnor", "add", "sub", "mul"):
            signed, y, a_bus, b_bus = a
            x, z = self.bus(a_bus), self.bus(b_bus)
            if x is None or z is None:
                return None
            x = _extend(x, _bus_width(a_bus), bool(signed), y)
            z = _extend(z, _bus_width(b_bus), bool(signed), y)
            if op == "and":
                return x & z
            if op == "or":
                return x | z
            if op == "xor":
                return x ^ z
            if op == "xnor":
                return _mask(~(x ^ z), y)
            if op == "add":
                return _mask(x + z, y)
            if op == "sub":
                return _mask(x - z, y)
            return _mask(x * z, y)
        if op in ("lt", "le", "gt", "ge", "eq", "ne"):
            signed, y, a_bus, b_bus = a
            x, z = self.bus(a_bus), self.bus(b_bus)
            if x is None or z is None:
                return None
            width = max(_bus_width(a_bus), _bus_width(b_bus))
            signed = bool(signed)
            x = _extend(x, _bus_width(a_bus), signed, width)
            z = _extend(z, _bus_width(b_bus), signed, width)
            sx, sz = (_signed(x, width), _signed(z, width)) if signed else (x, z)
            cond = {"lt": sx < sz, "le": sx <= sz, "gt": sx > sz, "ge": sx >= sz,
                    "eq": x == z, "ne": x != z}[op]
            return _mask(int(cond), y)
        if op in ("reduceAnd", "reduceOr", "reduceXor", "reduceXnor", "reduceBool", "logicNot"):
            y, a_bus = a
            x = self.bus(a_bus)
            if x is None:
                return None
            width = _bus_width(a_bus)
            parity = bin(_mask(x, width)).count("1") % 2 == 1
            cond = {"reduceAnd": x == _mask(-1, width), "reduceOr": x != 0, "reduceBool": x != 0,
                    "reduceXor": parity, "reduceXnor": not parity, "logicNot": x == 0}[op]
            return _mask(int(cond), y)
        if op in ("logicAnd", "logicOr"):
            y, a_bus, b_bus = a
            x, z = self.bus(a_bus), self.bus(b_bus)
            if x is None or z is None:
                return None
            cond = (x != 0 and z != 0) if op == "logicAnd" else (x != 0 or z != 0)
            return _mask(int(cond), y)
        if op in ("shl", "sshl", "shr", "sshr"):
            signed, y, a_bus, b_bus = a
            x, amount = self.bus(a_bus), self.bus(b_bus)
            if x is None or amount is None:
                return None
            width = _bus_width(a_bus)
            if op in ("shl", "sshl"):
                return _mask(_extend(x, width, bool(signed), y) << amount, y)
            wide = max(y, width)
            x = _extend(x, width, bool(signed), wide)
            if op == "sshr" and signed:
                return _mask(_signed(x, wide) >> amount, y)
            return _mask(x >> amount, y)
        if op in ("shift", "shiftx"):
            if op == "shift":
                signed, b_signed, y, a_bus, b_bus = a
            else:
                b_signed, y, a_bus, b_bus = a
                signed = False
            x, amount = self.bus(a_bus), self.bus(b_bus)
            if x is None or amount is None:
                return None
            width = _bus_width(a_bus)
            wide = max(y, width)
            x = _extend(x, width, bool(signed), wide) if op == "shift" else _mask(x, wide)
            if b_signed and _bus_width(b_bus) > 0 and (amount >> (_bus_width(b_bus) - 1)) & 1:
                return _mask(x << _mask(-amount, _bus_width(b_bus)), y)
            return _mask(x >> amount, y)
        if op == "lut":  # `y table a`
            y, table, a_bus = a
            x = self.bus(a_bus)
            if x is None:
                return None
            return _mask(int((table >> x) & 1), y)
        # Memories, cut instances, division, power, `$sop` and records: not
        # evaluated. A register whose cone touches one of these is reported as
        # not reset, never guessed.
        return None


@dataclass
class Constant:
    var: StateVar
    path: str      # its projection path in the Lean `State`
    value: int
    cycle: int     # the first cycle at which the value is known


@dataclass
class Analysis:
    constants: list[Constant]
    not_reset: list[StateVar]
    total_bits: int
    reset_bits: int
    cycles: int
    # not reset and no Verilog `initial` value: they start at the model's power-on 0
    unreset_uninit: list[StateVar] = field(default_factory=list)


def analyse(model: Model, reset: Signal, active_low: bool, cycles: int = 2) -> Analysis:
    """Constant-fold each register's next value with the reset held active."""
    cycles = max(1, int(cycles))
    inputs: dict[str, int | None] = {s.name: None for s in model.inputs}
    inputs[reset.name] = 0 if active_low else 1
    state: dict[str, int | None] = {v.name: None for v in model.states}
    first: dict[str, int] = {}
    for cycle in range(1, cycles + 1):
        ev = _Eval(inputs, state)
        for node in model.nodes:
            ev.nodes[node.name] = ev.node(node)
        nxt: dict[str, int | None] = {}
        for v in model.states:
            nxt[v.name] = ev.nodes.get(v.next) if v.next else state[v.name]
            if nxt[v.name] is not None:
                first.setdefault(v.name, cycle)
        state = nxt
    paths = emit_lean.field_paths(emit_lean.state_names(model), str)
    constants = [Constant(v, paths[v.name], state[v.name], first[v.name])
                 for v in model.states if state[v.name] is not None]
    not_reset = [v for v in model.states if state[v.name] is None]
    return Analysis(constants, not_reset,
                    sum(v.width for v in model.states), sum(c.var.width for c in constants), cycles,
                    [v for v in not_reset if not v.has_init and not v.aux])


def _names(vars_: list[StateVar], limit: int = 6) -> str:
    names = [v.name for v in vars_]
    shown = ", ".join(names[:limit])
    if len(names) > limit:
        shown += f", ... (+{len(names) - limit} more)"
    return shown


def unreset_init_warnings(model: Model, analysis: Analysis | None = None) -> list[str]:
    """Warnings for registers that rely on ASIClib's power-on `init = 0` default.

    With `analysis` (a `[reset]` is declared), the registers the reset does not
    pin and that have no Verilog `initial` value; without it, every register
    with no `initial` value. Silicon powers these up to an arbitrary value, so a
    property that holds only from the all-zero state may not hold on chip."""
    if analysis is not None:
        flagged = analysis.unreset_uninit
        why = "are not reset by [reset] and have no Verilog initial value"
    else:
        flagged = [v for v in model.states if not v.has_init and not v.aux]
        why = "have no [reset] declared and no Verilog initial value"
    if not flagged:
        return []
    bits = sum(v.width for v in flagged)
    return [f"{len(flagged)} register(s) ({bits} bits) {why}; the model starts them at 0, "
            f"while hardware powers up to an arbitrary value: {_names(flagged)}"]


# ---------------------------------------------------------------------------
# The Lean certificate (trusted)

def _theorem_name(path: str) -> str:
    return "reset_" + path.replace(".", "_")


def emit_proof(model: Model, analysis: Analysis, reset_field: str, active: int,
               defs: list[str], ns: str) -> str:
    """Lemmas: a `k`-step run with the reset held in every input ends with each
    constant register field at its constant."""
    k = analysis.cycles
    unfold = ", ".join(["next"] + defs)
    evidence = f" ({analysis.reset_bits} register bits)" if analysis.reset_bits else ""
    lines = ["/-",
             f"  Generated by asiclib from `{model.top}`: with the reset `{reset_field}` held active, "
             f"each register field reaches a constant within {k} cycle{'s' if k != 1 else ''}{evidence}.",
             "  Do not edit.",
             "-/",
             "import ASIClib.Equiv",
             "",
             "set_option autoImplicit false",
             "set_option maxRecDepth 100000",
             "set_option maxHeartbeats 0",
             "set_option linter.all false",
             "",
             f"namespace {ns}.Reset",
             "",
             f"open ASIClib {ns}",
             ""]
    if k > 1:
        lines += ["/-- `k` steps of the model, `i n` being the input in cycle `n`. -/",
                  "def run (s : State) (i : Nat → Input) : Nat → State",
                  "  | 0 => s",
                  "  | n + 1 => next (run s i n) (i n)",
                  ""]
    if k == 1:
        binders = f"(s : State) (i : Input) (h : (i.{reset_field} = ({active}#1)))"
        state = "next s i"
        reductions = [f"  model_reduce [{unfold}]", "  simp only [h]"]
    else:
        binders = (f"(s : State) (i : Nat → Input)\n"
                   f"    (h : ∀ n, n < {k} → ((i n).{reset_field} = ({active}#1)))")
        state = f"run s i {k}"
        reductions = [f"  have h{cycle} : (i {cycle}).{reset_field} = ({active}#1) := "
                      f"h {cycle} (by decide)" for cycle in range(k)]
        reductions += ["  simp only [run]", f"  model_reduce [{unfold}]",
                       "  simp only [" + ", ".join(f"h{c}" for c in range(k)) + "]"]

    def equality(c: Constant) -> str:
        return f"({state}).{c.path} = ({c.value}#{c.var.width})"

    size = 64
    grouped = len(analysis.constants) > size
    for start in range(0, len(analysis.constants), size):
        chunk = analysis.constants[start:start + size]
        group = f"reset_group{start // size}"
        if grouped:
            conjunction = " ∧\n    ".join(map(equality, chunk))
            lines += [f"private theorem {group} {binders} :", f"    {conjunction} := by", *reductions]
            if len(chunk) > 1:
                lines += ["  refine ⟨" + ", ".join("?_" for _ in chunk) + "⟩", "  all_goals cone_eq", ""]
            else:
                lines += ["  cone_eq", ""]
        for index, c in enumerate(chunk):
            name = _theorem_name(c.path)
            lines += [f"/-- `{c.var.name}` is `{c.value}` after {k} cycle{'s' if k != 1 else ''} under reset. -/",
                      f"theorem {name} {binders} :"]
            if grouped:
                projection = ".2" * index + (".1" if index < len(chunk) - 1 else "")
                lines += [f"    {equality(c)} := ({group} s i h){projection}", ""]
            else:
                lines += [f"    {equality(c)} := by", *reductions, "  cone_eq", ""]
    lines += [f"end {ns}.Reset", ""]
    return "\n".join(lines)


def _bundle(model_text: str, proof_text: str) -> str:
    imports, bodies = [], []
    for text in (model_text, proof_text):
        body = []
        for line in text.splitlines():
            if line.startswith("import "):
                if line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        bodies.append("\n".join(body))
    return "\n".join(imports) + "\n" + "\n".join(bodies) + "\n"


@dataclass
class ResetResult:
    ok: bool
    analysis: Analysis
    seconds: float
    log: str
    lean_text: str | None = None
    axioms: list[str] = field(default_factory=list)

    @property
    def cycles(self) -> int:
        return self.analysis.cycles

    def summary(self) -> str:
        a = self.analysis
        if a.total_bits == 0:
            return "no registers"
        cycles = f"{a.cycles} cycle" + ("" if a.cycles == 1 else "s")
        text = f"{a.reset_bits} of {a.total_bits} register bits reset to constants in {cycles}"
        text += " (proved)" if a.reset_bits else " (nothing to prove)"
        if a.not_reset:
            text += f"; not reset: {_names(a.not_reset)}"
        else:
            text += "; every register resets"
        if a.unreset_uninit:
            text += (f"; warning: {len(a.unreset_uninit)} unreset register(s) have no Verilog init "
                     f"and default to 0 at power-on")
        return text

    def render(self) -> str:
        return self.summary() if self.ok else self.summary() + "\n" + self.log[-4000:]


def find_reset(model: Model, design: Design) -> Signal:
    """The model input for the `[reset]` port."""
    if not design.reset:
        raise ASIClibError("no [reset] port is declared")
    reset = next((s for s in model.inputs if s.origin == design.reset), None)
    if reset is None:
        names = ", ".join(s.origin for s in model.inputs) or "(none)"
        raise ASIClibError(f"[reset] port {design.reset!r} is not an input of {model.top} "
                           f"(inputs: {names})")
    if reset.width != 1:
        raise ASIClibError(f"[reset] port {design.reset!r} is {reset.width} bits wide; a reset must be 1 bit")
    return reset


def prove(model: Model, design: Design, workdir=None, cycles: int = 2,
          timeout: float = 3600) -> ResetResult:
    """Find the registers a reset pins to constants and prove it with Lean."""
    reset = find_reset(model, design)
    analysis = analyse(model, reset, design.reset_active_low, cycles)
    t0 = time.monotonic()
    if analysis.reset_bits == 0:
        return ResetResult(True, analysis, time.monotonic() - t0,
                           "no register is constant under reset; nothing to prove")
    ns = f"ResetCheck.{model.name}"
    reset_field = emit_lean.field_path([s.name for s in model.inputs], reset.name, str)
    active = 0 if design.reset_active_low else 1
    model_text, defs = emit_lean.emit_full(model, ns)
    proof_text = emit_proof(model, analysis, reset_field, active, defs, ns)
    k = analysis.cycles
    audit_lines, expected_thms = [], []
    for c in analysis.constants:
        thm = f"{ns}.Reset.{_theorem_name(c.path)}"
        value = f"({c.value}#{c.var.width})"
        if k == 1:
            expected = (f"∀ (s : {ns}.State) (i : {ns}.Input), "
                        f"i.{reset_field} = ({active}#1) → ({ns}.next s i).{c.path} = {value}")
        else:
            expected = (f"∀ (s : {ns}.State) (i : Nat → {ns}.Input), "
                        f"(∀ n, n < {k} → (i n).{reset_field} = ({active}#1)) → "
                        f"({ns}.Reset.run s i {k}).{c.path} = {value}")
        audit_lines.append(audit.audit_line(thm, expected_type=expected))
        expected_thms.append(thm)
    text = add_audit(_bundle(model_text, proof_text), audit_lines)
    with tempfile.TemporaryDirectory(prefix="asiclib-reset-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        src = work / "ResetCheck.lean"
        src.write_text(text, encoding="utf-8")
        ok, log = lean_worker.check(src, text, module_name="ResetCheck", timeout=timeout)
    dt = time.monotonic() - t0
    ok = ok and "error" not in log
    axioms: list[str] = []
    if ok and expected_thms:
        ar = audit.parse_audit(log, expected_thms)
        if not ar.ok:
            ok = False
            log = f"{ar.error}\n{log}"
        axioms = ar.axioms
    return ResetResult(ok, analysis, dt, log, text, axioms=axioms)
