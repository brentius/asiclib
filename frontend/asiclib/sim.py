"""A fast pure-Python simulator of a flat `Model`, bit-exact with the Lean model.

`state_probe_trace` gives, cycle for cycle, the same register trace and probe
bits as `difftest.state_probe_trace` (which emits the model to Lean and runs
it): every node is evaluated with the semantics of `ASIClib.Cells`, including
each recorded x-choice (division by zero, out-of-range memory reads, ...).

The model is compiled once per call into straight-line Python: every input,
register, memory and node becomes a local variable of one generated function
whose loop runs all cycles, so there are no dictionary or string lookups per
node per cycle. Only the nodes the registers' next values and the probes
depend on are evaluated.

Values are non-negative Python integers below `2^width`; memories are Python
lists, never mutated in place (a write copies), so a read of the pre-write
memory sees the old words whatever order the nodes run in.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
import re

from asiclib.errors import ASIClibError, Unsupported
from asiclib.ir import Model, Node, Piece, Ref

SUPPORTED_OPS = frozenset({
    "bus", "arst", "memRead", "memWrite",
    "not", "pos", "neg", "and", "or", "xor", "xnor", "add", "sub", "mul",
    "div", "mod", "divfloor", "modfloor", "pow",
    "lt", "le", "gt", "ge", "eq", "ne",
    "reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor",
    "logicNot", "logicAnd", "logicOr",
    "shl", "sshl", "shr", "sshr", "shift", "shiftx",
    "mux", "bwmux", "pmux", "bmux", "demux", "lut", "sop",
})


def can_simulate(model: Model) -> bool:
    """Whether `state_probe_trace` can run `model`: flat, and every node's op modelled."""
    return not model.instances and all(n.op in SUPPORTED_OPS for n in model.nodes)


# ---------------------------------------------------------------------------
# Run-time helpers (the `Cells` functions that are not one Python expression)


def _tdiv(a: int, b: int) -> int:
    """`Int.tdiv`: rounded toward zero; `a / 0 = 0`."""
    if b == 0:
        return 0
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


def _tmod(a: int, b: int) -> int:
    """`Int.tmod`: the sign of `a`; `a % 0 = a`."""
    if b == 0:
        return a
    r = abs(a) % abs(b)
    return -r if a < 0 else r


def _fdiv(a: int, b: int) -> int:
    """`Int.fdiv`: rounded toward negative infinity; `a / 0 = 0`."""
    return a // b if b else 0


def _fmod(a: int, b: int) -> int:
    """`Int.fmod`: the sign of `b`; `a % 0 = a`."""
    return a % b if b else a


def _pow(x: int, e: int, mask: int, modulus: int) -> int:
    """`Cells.pow` on the operands' integer values (`modulus = 2^y`, `mask = 2^y - 1`)."""
    if e < 0:
        if x == 1:
            return 1 & mask
        if x == -1:
            return (1 if e % 2 == 0 else -1) & mask
        return 0
    return pow(x % modulus, e, modulus)


def _pmux(a: int, b: int, s: int, w: int, mask: int) -> int:
    """`Cells.pmux`: `a` when no select bit is set, else the OR of the selected slices."""
    if not s:
        return a
    acc = 0
    lo = 0
    while s:
        if s & 1:
            acc |= (b >> lo) & mask
        s >>= 1
        lo += w
    return acc


def _sop(x: int, terms: tuple) -> int:
    """`Cells.sop`: each term is `(bits that must be 0, bits that must be 1)`."""
    for zeros, ones in terms:
        if not x & zeros and x & ones == ones:
            return 1
    return 0


def _mw(mem: list, offset: int, addr: int, data: int, en: int) -> list:
    """`Cells.memWrite`, copy on write: the old array is never changed."""
    if not en or addr < offset:
        return mem
    k = addr - offset
    if k >= len(mem):
        return mem
    new = list(mem)
    new[k] = (mem[k] & ~en) | (data & en)
    return new


_HELPERS = {"_tdiv": _tdiv, "_tmod": _tmod, "_fdiv": _fdiv, "_fmod": _fmod, "_pow": _pow,
            "_pmux": _pmux, "_sop": _sop, "_mw": _mw}


def _mask(w: int) -> int:
    return (1 << w) - 1 if w > 0 else 0


def _hx(v: int) -> str:
    # hex literals are not subject to Python's decimal-digit limit on int literals
    return hex(v)


_SIMPLE = re.compile(r"[A-Za-z_]\w*\Z|0x[0-9a-f]+\Z")
_OR_CHUNK = 32  # terms per `|` expression: deep operator chains overflow the compiler


# ---------------------------------------------------------------------------
# Code generation


class _Gen:
    """Straight-line Python for one model: a `_run(rows, S, MEM)` function."""

    def __init__(self, model: Model, probes: Mapping[str, tuple[Ref, int]]):
        self.model = model
        self.local: dict[tuple[str, str], str] = {}
        self.width: dict[tuple[str, str], int] = {}
        self.mem_size: dict[str, int] = {}   # local of a memory-valued signal -> words
        self.consts: dict[str, object] = {}
        self.body: list[str] = []
        self.tmp = 0
        for k, sig in enumerate(model.inputs):
            self.local[("i", sig.name)] = f"i{k}"
            self.width[("i", sig.name)] = sig.width
        for k, var in enumerate(model.states):
            self.local[("s", var.name)] = f"s{k}"
            self.width[("s", var.name)] = var.width
        self.mem_init: list[list[int]] = []
        for k, mem in enumerate(model.memories):
            local = f"m{k}"
            self.local[("s", mem.name)] = local
            # as `emit_lean` writes `init`: a replicate of zeros, or the listed words
            words = ([v & _mask(mem.width) for v in mem.init] if any(mem.init)
                     else [0] * mem.size)
            self.mem_init.append(words)
            self.mem_size[local] = len(words)
        for k, node in enumerate(model.nodes):
            self.local[("w", node.name)] = f"w{k}"
            self.width[("w", node.name)] = node.width
        self.probes = list(probes.items())

    # -- helpers ----------------------------------------------------------------

    def emit(self, line: str) -> None:
        self.body.append(line)

    def fresh(self) -> str:
        self.tmp += 1
        return f"t{self.tmp}"

    def const(self, value) -> str:
        name = f"_K{len(self.consts)}"
        self.consts[name] = value
        return name

    def bind(self, expr: str) -> str:
        """`expr` as a simple name or literal (a temporary when needed)."""
        if _SIMPLE.match(expr):
            return expr
        t = self.fresh()
        self.emit(f"{t} = {expr}")
        return t

    def ref_local(self, ref: Ref) -> str:
        try:
            return self.local[(ref.space, ref.name)]
        except KeyError:
            raise ASIClibError(f"the simulator cannot read {ref.space}.{ref.name}") from None

    def bus(self, bus) -> tuple[str, int]:
        """A bus as one expression (pieces least significant first) and its width."""
        if isinstance(bus, Piece):
            bus = [bus]
        terms: list[str] = []
        const = 0
        pos = 0
        for p in bus:
            n = p.length
            if n <= 0:
                continue
            if p.ref is None:
                const |= (p.value & _mask(n)) << pos   # `Cells.lit n v`
            else:
                name = self.ref_local(p.ref)
                w = self.width[(p.ref.space, p.ref.name)]
                lo = p.lo
                if lo + n >= w:   # `sliceF` zero-pads past the top
                    t = f"({name} >> {lo})" if lo else name
                elif lo == 0:
                    t = f"({name} & {_hx(_mask(n))})"
                else:
                    t = f"(({name} >> {lo}) & {_hx(_mask(n))})"
                terms.append(f"({t} << {pos})" if pos else t)
            pos += n
        if const or not terms:
            terms.append(_hx(const))
        if len(terms) <= _OR_CHUNK:
            return (terms[0] if len(terms) == 1 else " | ".join(terms)), pos
        acc = self.fresh()
        self.emit(f"{acc} = " + " | ".join(terms[:_OR_CHUNK]))
        for k in range(_OR_CHUNK, len(terms), _OR_CHUNK):
            self.emit(f"{acc} |= " + " | ".join(terms[k:k + _OR_CHUNK]))
        return acc, pos

    def operand(self, bus) -> tuple[str, int]:
        expr, w = self.bus(bus)
        return self.bind(expr), w

    @staticmethod
    def ext(signed: bool, y: int, n: int, x: str) -> str:
        """`Cells.ext` of the `n`-bit simple operand `x` to `y` bits (parenthesised)."""
        if y <= n:
            return x if y == n else f"({x} & {_hx(_mask(y))})"
        if signed and n > 0:
            return f"({x} | {_hx(_mask(y) ^ _mask(n))} if {x} >> {n - 1} else {x})"
        return x

    @staticmethod
    def to_int(signed: bool, n: int, x: str) -> str:
        """`Cells.toIntF` of the `n`-bit simple operand `x`."""
        if signed and n > 0:
            return f"({x} - {_hx(1 << n)} if {x} >> {n - 1} else {x})"
        return x

    @staticmethod
    def bit0(x: str, w: int) -> str:
        return x if w == 1 else f"({x} & 1)"

    # -- nodes --------------------------------------------------------------------

    def node(self, n: Node) -> None:
        dst = self.local[("w", n.name)]
        op, a, y = n.op, n.args, n.width
        M = _hx(_mask(y))
        if op == "bus":
            x, w = self.bus(a[0])
            self.emit(f"{dst} = {x}" if w <= y else f"{dst} = ({x}) & {M}")
        elif op in ("not", "pos", "neg"):
            x, w = self.operand(a[2])
            e = self.ext(a[0], y, w, x)
            self.emit(f"{dst} = " + {"not": f"{M} ^ {e}", "pos": e, "neg": f"-{e} & {M}"}[op])
        elif op in ("and", "or", "xor", "xnor", "add", "sub", "mul"):
            x, wx = self.operand(a[2])
            z, wz = self.operand(a[3])
            ex, ez = self.ext(a[0], y, wx, x), self.ext(a[0], y, wz, z)
            self.emit(f"{dst} = " + {
                "and": f"{ex} & {ez}", "or": f"{ex} | {ez}", "xor": f"{ex} ^ {ez}",
                "xnor": f"{M} ^ {ex} ^ {ez}", "add": f"({ex} + {ez}) & {M}",
                "sub": f"({ex} - {ez}) & {M}", "mul": f"({ex} * {ez}) & {M}"}[op])
        elif op in ("lt", "le", "gt", "ge", "eq", "ne"):
            # extended to the wider width, signed iff `s`: equal to comparing the values
            x, wx = self.operand(a[2])
            z, wz = self.operand(a[3])
            xi, zi = self.to_int(a[0], wx, x), self.to_int(a[0], wz, z)
            cmp = {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "==", "ne": "!="}[op]
            self.emit(f"{dst} = (1 if {xi} {cmp} {zi} else 0)" if y > 0 else f"{dst} = 0")
        elif op in ("reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor", "logicNot"):
            x, w = self.operand(a[1])
            expr = {"reduceAnd": f"(1 if {x} == {_hx(_mask(w))} else 0)",
                    "reduceOr": f"(1 if {x} else 0)", "reduceBool": f"(1 if {x} else 0)",
                    "reduceXor": f"({x}).bit_count() & 1",
                    "reduceXnor": f"1 ^ (({x}).bit_count() & 1)",
                    "logicNot": f"(0 if {x} else 1)"}[op]
            self.emit(f"{dst} = {expr}" if y > 0 else f"{dst} = 0")
        elif op in ("logicAnd", "logicOr"):
            x, _ = self.operand(a[1])
            z, _ = self.operand(a[2])
            conj = "and" if op == "logicAnd" else "or"
            self.emit(f"{dst} = (1 if {x} {conj} {z} else 0)" if y > 0 else f"{dst} = 0")
        elif op in ("div", "mod", "divfloor", "modfloor"):
            x, wx = self.operand(a[2])
            z, wz = self.operand(a[3])
            fn = {"div": "_tdiv", "mod": "_tmod", "divfloor": "_fdiv", "modfloor": "_fmod"}[op]
            self.emit(f"{dst} = {fn}({self.to_int(a[0], wx, x)}, {self.to_int(a[0], wz, z)}) & {M}")
        elif op == "pow":
            x, wx = self.operand(a[3])
            z, wz = self.operand(a[4])
            self.emit(f"{dst} = _pow({self.to_int(a[0], wx, x)}, {self.to_int(a[1], wz, z)}, "
                      f"{M}, {_hx(1 << y)})")
        elif op in ("shl", "sshl"):
            x, wx = self.operand(a[2])
            k, _ = self.operand(a[3])
            e = self.ext(a[0], y, wx, x)
            self.emit(f"{dst} = ({e} << {k}) & {M} if {k} < {y} else 0")
        elif op in ("shr", "sshr"):
            x, wx = self.operand(a[2])
            k, _ = self.operand(a[3])
            W = max(y, wx)
            if op == "sshr" and a[0] and W > 0:
                t = self.bind(self.ext(True, W, wx, x))
                self.emit(f"{dst} = ({t} - {_hx(1 << W)} if {t} >> {W - 1} else {t}) >> {k} & {M}")
            else:   # `shr s` extends with `s`; `sshr false` is `shr false`
                e = self.ext(bool(a[0]) and op == "shr", W, wx, x)
                self.emit(f"{dst} = {e} >> {k}" + (f" & {M}" if W > y else ""))
        elif op in ("shift", "shiftx"):
            if op == "shift":
                sa, sb, xa, kb = a[0], a[1], a[3], a[4]
            else:   # `truncF (max y n) a` is `a` itself: an unsigned extension
                sa, sb, xa, kb = False, a[0], a[2], a[3]
            x, wx = self.operand(xa)
            k, wk = self.operand(kb)
            W = max(y, wx)
            t = self.bind(self.ext(sa, W, wx, x))
            right = f"{t} >> {k}" + (f" & {M}" if W > y else "")
            if sb and wk > 0:
                kn = self.fresh()
                self.emit(f"{kn} = -{k} & {_hx(_mask(wk))}")   # `(negF b).toNat`
                self.emit(f"{dst} = ((({t} << {kn}) & {M}) if {kn} < {W} else 0) "
                          f"if {k} >> {wk - 1} else ({right})")
            else:
                self.emit(f"{dst} = {right}")
        elif op == "mux":
            x, _ = self.operand(a[0])
            z, _ = self.operand(a[1])
            s, ws = self.operand(a[2])
            self.emit(f"{dst} = {z} if {self.bit0(s, ws)} else {x}")
        elif op == "bwmux":
            x, _ = self.operand(a[0])
            z, _ = self.operand(a[1])
            s, _ = self.operand(a[2])
            self.emit(f"{dst} = ({x} & ({M} ^ {s})) | ({z} & {s})")
        elif op == "pmux":
            x, _ = self.operand(a[1])
            z, _ = self.operand(a[2])
            s, _ = self.operand(a[3])
            self.emit(f"{dst} = _pmux({x}, {z}, {s}, {y}, {M})")
        elif op == "bmux":
            x, _ = self.operand(a[1])
            s, _ = self.operand(a[2])
            self.emit(f"{dst} = ({x} >> ({s} * {y})) & {M}")
        elif op == "demux":
            x, wx = self.operand(a[1])
            s, _ = self.operand(a[2])
            k = self.bind(f"{s} * {wx}")
            self.emit(f"{dst} = (({x} & {M}) << {k}) & {M} if {k} < {y} else 0")
        elif op == "lut":
            x, _ = self.operand(a[2])
            table = a[1]
            t = _hx(table) if table.bit_length() <= 4096 else self.const(table)
            self.emit(f"{dst} = ({t} >> {x}) & 1" if y > 0 else f"{dst} = 0")
        elif op == "sop":
            _, width, depth, table = a[0], a[1], a[2], a[3]
            x, _ = self.operand(a[4])
            terms = []
            for i in range(depth):
                zeros = ones = 0
                for j in range(width):
                    base = 2 * width * i + 2 * j
                    if (table >> base) & 1:
                        zeros |= 1 << j
                    if (table >> (base + 1)) & 1:
                        ones |= 1 << j
                terms.append((zeros, ones))
            self.emit(f"{dst} = _sop({x}, {self.const(tuple(terms))})" if y > 0 else f"{dst} = 0")
        elif op == "arst":
            pol, rst, rv, held = a
            r, wr = self.operand(rst)
            v, _ = self.bus(rv)
            h, _ = self.bus(held)
            on, off = (v, h) if pol else (h, v)
            self.emit(f"{dst} = ({on}) if {self.bit0(r, wr)} else ({off})")
        elif op == "memRead":
            src, offset = a[0], a[1]
            mem = self.ref_local(src)
            ad, _ = self.operand(a[2])
            size = self.mem_size[mem]
            if offset:
                self.emit(f"{dst} = {mem}[{ad} - {offset}] if {offset} <= {ad} < {offset + size} else 0")
            else:
                self.emit(f"{dst} = {mem}[{ad}] if {ad} < {size} else 0")
        elif op == "memWrite":
            cur, offset = a[0], a[1]
            mem = self.ref_local(cur)
            ad, _ = self.operand(a[2])
            d, _ = self.operand(a[3])
            en, _ = self.operand(a[4])
            self.emit(f"{dst} = _mw({mem}, {offset}, {ad}, {d}, {en})")
            self.mem_size[dst] = self.mem_size[mem]
        else:
            raise Unsupported(f"{n.origin or n.name}: the simulator does not model `{op}`")

    # -- the function -------------------------------------------------------------------

    def source(self, final: bool = False) -> str:
        """`_run(rows, S, MEM)`; with `final`, it also returns the state and the
        memories after the last row (for `Stepper`)."""
        m = self.model
        roots: list[str] = [v.next for v in m.states if v.next]
        roots += [x.next for x in m.memories if x.next]
        probe_exprs: list[str] = []
        for pname, (ref, bit) in self.probes:
            if ref.space == "w":
                node = m.node(ref.name)
                if node.width == 0:
                    raise ASIClibError(f"{pname}: {ref.name} is not a value")
                roots.append(ref.name)
            elif (ref.space, ref.name) not in self.width:
                raise ASIClibError(f"{pname}: no signal {ref.space}.{ref.name}")
            x = self.local[(ref.space, ref.name)]
            w = self.width[(ref.space, ref.name)]
            probe_exprs.append(x if w == 1 and bit == 0 else f"({x} >> {bit}) & 1")
        for node in m.cone(roots):
            self.node(node)

        n_in, n_st, n_mem = len(m.inputs), len(m.states), len(m.memories)
        head = ["def _run(rows, S, MEM):"]
        if n_st:
            head.append("    " + "".join(f"s{k}, " for k in range(n_st)) + "= S")
        if n_mem:
            head.append("    " + "".join(f"m{k}, " for k in range(n_mem)) + "= MEM")
        head += ["    out = []", "    record = out.append", "    for row in rows:"]
        if n_in:
            head.append("        " + "".join(f"i{k}, " for k in range(n_in)) + "= row")
        lines = head + ["        " + line for line in self.body]
        seen = [f"s{k}" for k in range(n_st)] + probe_exprs
        lines.append("        record((" + "".join(f"{x}, " for x in seen) + "))")
        targets, values = [], []
        for k, var in enumerate(m.states):
            if var.next:
                targets.append(f"s{k}")
                values.append(self.local[("w", var.next)])
        for k, mem in enumerate(m.memories):
            if mem.next:
                targets.append(f"m{k}")
                values.append(self.local[("w", mem.next)])
        if targets:
            lines.append("        " + "".join(f"{t}, " for t in targets) + "= "
                         + "".join(f"{v}, " for v in values))
        if final:
            lines.append("    return out, (" + "".join(f"s{k}, " for k in range(n_st)) + "), ("
                         + "".join(f"m{k}, " for k in range(n_mem)) + ")")
        else:
            lines.append("    return out")
        return "\n".join(lines) + "\n"


def _compile(model: Model, probes: Mapping[str, tuple[Ref, int]], final: bool = False):
    gen = _Gen(model, probes)
    src = gen.source(final)
    scope = dict(_HELPERS)
    scope.update(gen.consts)
    exec(compile(src, f"<asiclib.sim {model.name}>", "exec"), scope)
    return scope["_run"], gen


class Stepper:
    """A flat model stepped one input row at a time from `init`: `peek(row)`
    gives the state before the step and the probe bits on that cycle without
    stepping; `commit()` takes the step `peek` computed. For stimulus generation
    that depends on the model's internal values (`difftest.stimulus`)."""

    def __init__(self, model: Model, probes: Mapping[str, tuple[Ref, int]]):
        if not can_simulate(model):
            raise Unsupported("the simulator needs a flat model with modelled ops")
        self.probes = dict(probes)
        self._run, gen = _compile(model, self.probes, final=True)
        self._masks = [_mask(s.width) for s in model.inputs]
        self.S = tuple(v.init & _mask(v.width) for v in model.states)
        self.MEM = tuple(list(words) for words in gen.mem_init)
        self._pending = None

    def peek(self, row: Sequence[int]) -> tuple[tuple, tuple]:
        """(the state values, the probe bits) on the cycle `row` is applied."""
        vals = [abs(int(v)) & m for v, m in zip(row, self._masks)]
        vals += [0] * (len(self._masks) - len(vals))
        out, S, MEM = self._run([vals], self.S, self.MEM)
        self._pending = (S, MEM)
        n_st = len(self.S)
        return out[0][:n_st], out[0][n_st:]

    def commit(self) -> None:
        if self._pending is None:
            raise ASIClibError("Stepper.commit without a peek")
        self.S, self.MEM = self._pending
        self._pending = None


def state_probe_trace(model: Model, rows: Sequence[Sequence[int]],
                      probes: Mapping[str, tuple[Ref, int]] | None = None
                      ) -> tuple[list[dict[str, str]], dict[str, list[str]]]:
    """The registers per cycle (bit strings, MSB first, before each step) and the
    bit each probe `(Ref, bit)` takes on that cycle: the output of
    `difftest.state_probe_trace` on the same model and rows, without Lean."""
    if model.instances:
        raise Unsupported("the simulator needs a flat model (no cut instances)")
    bad = sorted({n.op for n in model.nodes if n.op not in SUPPORTED_OPS})
    if bad:
        raise Unsupported(f"the simulator does not model {', '.join(bad)}")
    probes = dict(probes or {})
    run, gen = _compile(model, probes)

    # The Lean driver reads one decimal number per input, digits only, and
    # `BitVec.ofNat`s it (missing values are 0, extra ones ignored).
    masks = [_mask(s.width) for s in model.inputs]
    n_in = len(masks)
    norm = []
    for row in rows:
        vals = [abs(int(v)) & m for v, m in zip(row, masks)]
        if len(vals) < n_in:
            vals += [0] * (n_in - len(vals))
        norm.append(vals)
    S = tuple(v.init & _mask(v.width) for v in model.states)
    MEM = tuple(list(words) for words in gen.mem_init)
    trace = run(norm, S, MEM)

    # Bit strings per register, each distinct value formatted once.
    names = [v.name for v in model.states]
    columns = []
    for k, var in enumerate(model.states):
        col = [vals[k] for vals in trace]
        if var.width > 0:
            spec = f"0{var.width}b"
            text = {x: format(x, spec) for x in set(col)}
            columns.append(list(map(text.__getitem__, col)))
        else:
            columns.append([""] * len(col))
    if names:
        state_rows = [dict(zip(names, row)) for row in zip(*columns)]
    else:
        state_rows = [{} for _ in trace]
    probe_values: dict[str, list[str]] = {}
    n_st = len(names)
    for k, pname in enumerate(probes):
        col = n_st + k
        probe_values[pname] = ["1" if vals[col] else "0" for vals in trace]
    return state_rows, probe_values
