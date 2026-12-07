"""Cutpoints for the netlist equivalence proof (M5).

A large gate cone is proved equal to its RTL counterpart in one go by
`cone_eq` (`bv_decide`), which stops scaling once a cone holds a few hundred
gates. A *cutpoint* is an internal gate net that is provably the same function
as an RTL net (bit): the proof first shows `cp_gate_k (abs s) i = cp_rtl_k s i`
for the net, and the enclosing cones are then proved with that equality
rewritten in (`apply_cutpoints`), so the solver sees a small problem above the
cutpoint and a small one below it.

This module is the frontend half:

* `eval_model_traces`: a fast Python evaluator of a `Model` over a sample of
  the value trace. 1-bit gate netlists are evaluated *bit-parallel*: one Python
  integer holds a net's value on every sampled cycle, so a gate is one integer
  operation for all cycles. Word-level (RTL) nodes are evaluated per cycle with
  exactly the semantics of `ASIClib.Cells`. The result is, per net bit, a
  signature integer: bit `c` is that net bit on sampled cycle `c`.
* `propose_cutpoints`: gate nets whose signature equals (or is the complement of)
  an RTL net bit's, inside a cone worth cutting. Lean is the oracle, so a
  signature coincidence only costs a failed lemma, never a wrong proof.
* `compute_cone_reg_support`: which RTL registers each step/output cone reads,
  so a caller can hand each lemma only the invariant clauses it needs.
* `emit_cutpoint_section`: the Lean definitions and `cp_eq_<k>` lemmas.
"""

from __future__ import annotations

from dataclasses import dataclass
import os
from typing import TYPE_CHECKING, Callable, Sequence

from asiclib import emit_lean
from asiclib.ir import Model, Node, Piece, Ref

if TYPE_CHECKING:  # pragma: no cover - typing only (netlist_eq imports this module's users)
    from asiclib.netlist_eq import FlopMatch, Traces


def _knob(name: str, default: int) -> int:
    """A tuning knob, overridable from the environment (and by tests)."""
    try:
        return int(os.environ.get(f"ASICLIB_{name}", default))
    except ValueError:
        return default


# A netlist smaller than this is proved whole, with no cutpoints.
CUTPOINT_MIN_NODES = _knob("CUTPOINT_MIN_NODES", 40)
# A gate net must have at least this many gates below it (itself included) ...
CUTPOINT_MIN_GATE_CONE = _knob("CUTPOINT_MIN_GATE_CONE", 8)
# ... and sit in a step/output cone of at least this many gates.
CUTPOINT_MIN_PARENT_CONE = _knob("CUTPOINT_MIN_PARENT_CONE", 25)
MAX_CUTPOINTS = _knob("MAX_CUTPOINTS", 256)
MAX_CUTPOINTS_PER_CONE = _knob("MAX_CUTPOINTS_PER_CONE", 16)

# Cone sizes are exact (one integer bitset per node) up to this many nodes;
# beyond it they are the tree count (an over-estimate under reconvergence).
EXACT_CONE_LIMIT = 20000
# RTL ops whose nets are worth cutting at (wide arithmetic and selection).
HIGH_VALUE_OPS = frozenset({"shiftx", "shift", "pmux", "mul", "add", "sub", "eq", "lt", "le", "gt",
                            "ge", "mux"})
MAX_WORD_WIDTH = 32


@dataclass
class Cutpoint:
    """A gate net equal to one bit of an RTL net on every traced cycle."""
    index: int
    rtl_node: str
    rtl_bit: int
    rtl_width: int
    gate_node: str
    inverted: bool               # the gate net is the complement of the RTL bit
    gate_cone_size: int
    rtl_cone_size: int
    def_rtl: str = ""            # the Lean def of the RTL bit (filled in by `emit_cutpoint_section`)
    def_gate: str = ""
    thm_name: str = ""
    deps: tuple[int, ...] = ()   # earlier cutpoints directly below this one (frontier)
    inv_indices: tuple[int, ...] = ()   # invariant clauses this lemma needs (set by the caller)


@dataclass
class WordCutpointGroup:
    """A multi-bit RTL net all of whose bits are cutpoints."""
    rtl_node: str
    rtl_width: int
    bit_cutpoints: tuple[int, ...]   # cutpoint indices of bits 0 .. rtl_width-1, in bit order
    def_rtl_word: str = ""


# ---------------------------------------------------------------------------
# The evaluator


def _m(w: int) -> int:
    return (1 << w) - 1


def _ext(signed: bool, y: int, n: int, x: int) -> int:
    """`Cells.ext`: `x` (an `n`-bit value) extended or truncated to `y` bits."""
    if y <= n:
        return x & _m(y)
    if signed and n > 0 and (x >> (n - 1)) & 1:
        return x | (_m(y) ^ _m(n))
    return x


def _ext_all(signed: bool, y: int, n: int, ws: list[int]) -> list[int]:
    """`_ext` over a list of words, with the identity cases not copied."""
    if y == n:
        return ws
    if y < n:
        m = _m(y)
        return [x & m for x in ws]
    if not signed or n == 0:
        return ws
    hi, top = _m(y) ^ _m(n), n - 1
    return [x | hi if (x >> top) & 1 else x for x in ws]


def _int(signed: bool, w: int, x: int) -> int:
    """`Cells.toIntF`."""
    return x - (1 << w) if signed and w > 0 and (x >> (w - 1)) & 1 else x


def _shl(w: int, x: int, k: int) -> int:
    """`Cells.shlF`: `x` (a `w`-bit value) shifted left by `k`, zero when `k >= w`."""
    return (x << k) & _m(w) if k < w else 0


def sample_indices(n_rows: int, skip: int, max_cycles: int) -> list[int]:
    """Up to `max_cycles` cycle indices, evenly spaced over `[skip, n_rows)`."""
    span = n_rows - skip
    k = min(max_cycles, span)
    if k <= 0:
        return []
    if k == span:
        return list(range(skip, n_rows))
    return [skip + (c * span) // k for c in range(k)]


class _Val:
    """One signal over the sampled cycles: `p` is the packed integer of a 1-bit
    signal (bit `c` = cycle `c`), `ws` the per-cycle words (built on demand for
    a 1-bit signal)."""
    __slots__ = ("w", "p", "ws")

    def __init__(self, w: int, p: int | None = None, ws: list[int] | None = None):
        self.w, self.p, self.ws = w, p, ws


_NO = object()   # "this node has no packed form"

_PACKED_OPS = frozenset({"bus", "not", "pos", "and", "or", "xor", "xnor", "eq", "ne", "mux", "bwmux",
                         "arst", "reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor",
                         "logicNot", "logicAnd", "logicOr"})


class ModelEval:
    """A `Model` evaluated on a sample of cycles of a value trace.

    `state_rows[c]` maps register names to bit strings (MSB first, the trace
    format of `difftest.state_trace`); `input_rows[c]` is the input vector of
    cycle `c`. A node that uses an op the evaluator does not model (memories,
    division, `pow`, cut instances) or reads such a node has no value."""

    def __init__(self, model: Model, state_rows: Sequence[dict[str, str]],
                 input_rows: Sequence[Sequence[int]], skip: int = 0, max_cycles: int = 128):
        self.model = model
        n_rows = min(len(state_rows), len(input_rows))
        self.idx = sample_indices(n_rows, skip, max_cycles)
        self.K = len(self.idx)
        self.mask = _m(self.K)
        self.vals: dict[tuple[str, str], _Val | None] = {}
        self._bits: dict[tuple[str, str, int], int | None] = {}
        self._load(state_rows, input_rows)
        for node in model.nodes:
            self.vals[("w", node.name)] = self._node(node)

    # -- values ----------------------------------------------------------------

    def _words_val(self, w: int, ws: list[int]) -> _Val:
        v = _Val(w, None, ws)
        if w == 1:
            v.p = self._pack(ws)
        return v

    @staticmethod
    def _pack(ws: list[int]) -> int:
        p = 0
        for c, x in enumerate(ws):
            if x & 1:
                p |= 1 << c
        return p

    def _load(self, state_rows, input_rows) -> None:
        idx = self.idx
        for j, sig in enumerate(self.model.inputs):
            m = _m(sig.width)
            try:
                ws = [input_rows[c][j] & m for c in idx]
            except (IndexError, TypeError):
                self.vals[("i", sig.name)] = None
                continue
            self.vals[("i", sig.name)] = self._words_val(sig.width, ws)
        for var in self.model.states:
            try:
                texts = [state_rows[c][var.name] for c in idx]
                if any(len(t) != var.width for t in texts):
                    raise ValueError(var.name)
                ws = [int(t, 2) for t in texts]
            except (KeyError, ValueError, TypeError):
                self.vals[("s", var.name)] = None   # a memory, or an `x` bit: no value
                continue
            self.vals[("s", var.name)] = self._words_val(var.width, ws)

    def words_of(self, v: _Val) -> list[int]:
        if v.ws is None:
            v.ws = [(v.p >> c) & 1 for c in range(self.K)]
        return v.ws

    def words(self, node_name: str) -> list[int] | None:
        """The node's value per sampled cycle, or None when it has none."""
        v = self.vals.get(("w", node_name))
        return None if v is None else self.words_of(v)

    def packed(self, node_name: str) -> int | None:
        v = self.vals.get(("w", node_name))
        return None if v is None or v.w != 1 else v.p

    # -- buses -----------------------------------------------------------------

    @staticmethod
    def _pieces(bus) -> list[Piece]:
        return [bus] if isinstance(bus, Piece) else list(bus)

    @staticmethod
    def width_of(bus) -> int:
        return bus.length if isinstance(bus, Piece) else sum(p.length for p in bus)

    def bus(self, bus) -> list[int] | None:
        """A bus's value per sampled cycle (None when a piece has no value)."""
        got = self._bus(bus)
        return None if got is None else got[0]

    def _bus(self, bus) -> tuple[list[int], int] | None:
        out: list[int] | None = None
        width = 0
        for p in self._pieces(bus):
            if p.length == 0:
                continue
            if p.ref is None:
                part = [p.value & _m(p.length)] * self.K
            else:
                v = self.vals.get((p.ref.space, p.ref.name))
                if v is None:
                    return None
                ws = self.words_of(v)
                if p.lo == 0 and p.length == v.w:
                    part = ws
                else:
                    m = _m(p.length)
                    part = [(x >> p.lo) & m for x in ws]
            if out is None:
                out = part
            else:
                out = [a | (b << width) for a, b in zip(out, part)]
            width += p.length
        if out is None:
            out = [0] * self.K
        return out, width

    def _bit_packed(self, ref: Ref, lo: int) -> int | None:
        """Bit `lo` of a signal over all cycles, as a packed integer."""
        v = self.vals.get((ref.space, ref.name))
        if v is None:
            return None
        if v.w == 1 and lo == 0:
            return v.p
        key = (ref.space, ref.name, lo)
        if key not in self._bits:
            self._bits[key] = self._pack([x >> lo for x in self.words_of(v)])
        return self._bits[key]

    def _bus_packed(self, bus) -> int | None:
        """A 1-bit bus as a packed integer (the caller checked its width)."""
        for p in self._pieces(bus):
            if p.length == 0:
                continue
            if p.ref is None:
                return self.mask if p.value & 1 else 0
            return self._bit_packed(p.ref, p.lo)
        return 0

    # -- nodes -----------------------------------------------------------------

    def _node(self, n: Node) -> _Val | None:
        if n.width <= 0:
            return None
        p = self._packed(n) if n.width == 1 and n.op in _PACKED_OPS else _NO
        if p is not _NO:
            return None if p is None else _Val(1, p)
        ws = self._word_op(n)
        return None if ws is None else self._words_val(n.width, ws)

    def _packed(self, n: Node):
        """The node over all cycles in one integer op, `_NO` when its operands
        are not all 1 bit wide, None when an operand has no value."""
        op, a, one = n.op, n.args, self.width_of
        M = self.mask
        if op == "bus":
            return self._bus_packed(a[0]) if one(a[0]) == 1 else _NO
        if op in ("not", "pos", "reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor",
                  "logicNot"):
            bus = a[2] if op in ("not", "pos") else a[1]
            if one(bus) != 1:
                return _NO
            x = self._bus_packed(bus)
            if x is None:
                return None
            return M ^ x if op in ("not", "reduceXnor", "logicNot") else x
        if op in ("and", "or", "xor", "xnor", "eq", "ne", "logicAnd", "logicOr"):
            ba, bb = (a[1], a[2]) if op in ("logicAnd", "logicOr") else (a[2], a[3])
            if one(ba) != 1 or one(bb) != 1:
                return _NO
            x, y = self._bus_packed(ba), self._bus_packed(bb)
            if x is None or y is None:
                return None
            if op in ("and", "logicAnd"):
                return x & y
            if op in ("or", "logicOr"):
                return x | y
            if op in ("xor", "ne"):
                return x ^ y
            return M ^ (x ^ y)    # xnor, eq
        if op in ("mux", "bwmux"):
            if any(one(b) != 1 for b in a[:3]):
                return _NO
            x, y, s = (self._bus_packed(b) for b in a[:3])
            if x is None or y is None or s is None:
                return None
            return (y & s) | (x & (M ^ s))
        if op == "arst":
            pol, rst, rv, held = a
            if any(one(b) != 1 for b in (rst, rv, held)):
                return _NO
            r, v, x = self._bus_packed(rst), self._bus_packed(rv), self._bus_packed(held)
            if r is None or v is None or x is None:
                return None
            s = r if pol else M ^ r
            return (v & s) | (x & (M ^ s))
        return _NO

    def _word_op(self, n: Node) -> list[int] | None:
        """Per-cycle words with the semantics of `ASIClib.Cells`; None when the
        op is not modelled or an operand has no value."""
        op, a, y = n.op, n.args, n.width
        K = self.K
        M = _m(y)

        def opnd(bus):
            return self._bus(bus)

        if op == "bus":
            r = opnd(a[0])
            return None if r is None else [x & M for x in r[0]]
        if op in ("not", "pos", "neg"):
            r = opnd(a[2])
            if r is None:
                return None
            ws, k = r
            ex = _ext_all(a[0], y, k, ws)
            if op == "not":
                return [M ^ x for x in ex]
            if op == "pos":
                return list(ex)
            return [(-x) & M for x in ex]
        if op in ("and", "or", "xor", "xnor", "add", "sub", "mul"):
            ra, rb = opnd(a[2]), opnd(a[3])
            if ra is None or rb is None:
                return None
            (wa, na), (wb, nb), s = ra, rb, a[0]
            ea = _ext_all(s, y, na, wa)
            eb = _ext_all(s, y, nb, wb)
            if op == "and":
                return [p & q for p, q in zip(ea, eb)]
            if op == "or":
                return [p | q for p, q in zip(ea, eb)]
            if op == "xor":
                return [p ^ q for p, q in zip(ea, eb)]
            if op == "xnor":
                return [M ^ (p ^ q) for p, q in zip(ea, eb)]
            if op == "add":
                return [(p + q) & M for p, q in zip(ea, eb)]
            if op == "sub":
                return [(p - q) & M for p, q in zip(ea, eb)]
            return [(p * q) & M for p, q in zip(ea, eb)]
        if op in ("lt", "le", "gt", "ge", "eq", "ne"):
            ra, rb = opnd(a[2]), opnd(a[3])
            if ra is None or rb is None:
                return None
            (wa, na), (wb, nb), s = ra, rb, a[0]
            W = max(na, nb)
            xa = _ext_all(s, W, na, wa)
            xb = _ext_all(s, W, nb, wb)
            one = 1 & M
            if op == "eq":
                return [one if p == q else 0 for p, q in zip(xa, xb)]
            if op == "ne":
                return [one if p != q else 0 for p, q in zip(xa, xb)]
            if s and W > 0:
                top, wrap = W - 1, 1 << W
                xa = [p - wrap if p >> top else p for p in xa]
                xb = [q - wrap if q >> top else q for q in xb]
            if op == "lt":
                return [one if p < q else 0 for p, q in zip(xa, xb)]
            if op == "le":
                return [one if p <= q else 0 for p, q in zip(xa, xb)]
            if op == "gt":
                return [one if p > q else 0 for p, q in zip(xa, xb)]
            return [one if p >= q else 0 for p, q in zip(xa, xb)]
        if op in ("reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor", "logicNot"):
            r = opnd(a[1])
            if r is None:
                return None
            ws, k = r
            if op == "reduceAnd":
                full = _m(k)
                return [int(x == full) & M for x in ws]
            if op in ("reduceOr", "reduceBool"):
                return [int(x != 0) & M for x in ws]
            if op == "reduceXor":
                return [(x.bit_count() & 1) & M for x in ws]
            if op == "reduceXnor":
                return [(1 - (x.bit_count() & 1)) & M for x in ws]
            return [int(x == 0) & M for x in ws]
        if op in ("logicAnd", "logicOr"):
            ra, rb = opnd(a[1]), opnd(a[2])
            if ra is None or rb is None:
                return None
            if op == "logicAnd":
                return [int(p != 0 and q != 0) & M for p, q in zip(ra[0], rb[0])]
            return [int(p != 0 or q != 0) & M for p, q in zip(ra[0], rb[0])]
        if op in ("shl", "sshl", "shr", "sshr"):
            ra, rb = opnd(a[2]), opnd(a[3])
            if ra is None or rb is None:
                return None
            (wa, na), (wb, _), s = ra, rb, a[0]
            if op in ("shl", "sshl"):
                return [(p << q) & M if q < y else 0 for p, q in zip(_ext_all(s, y, na, wa), wb)]
            W = max(y, na)
            if op == "sshr" and s:
                MW, top = _m(W), W - 1
                out = []
                for x, q in zip(_ext_all(True, W, na, wa), wb):
                    k = min(q, W)
                    out.append(((MW ^ ((MW ^ x) >> k)) if (x >> top) & 1 else x >> k) & M)
                return out
            return [(x >> min(q, W)) & M
                    for x, q in zip(_ext_all(s if op == "shr" else False, W, na, wa), wb)]
        if op in ("shift", "shiftx"):
            if op == "shift":
                s, sb, ra, rb = a[0], a[1], opnd(a[3]), opnd(a[4])
            else:
                s, sb, ra, rb = False, a[0], opnd(a[2]), opnd(a[3])
            if ra is None or rb is None:
                return None
            (wa, na), (wb, nb) = ra, rb
            W = max(y, na)
            neg = sb and nb > 0
            top, MB = nb - 1, _m(nb)
            out = []
            for x, q in zip(_ext_all(s, W, na, wa), wb):
                if neg and (q >> top) & 1:
                    out.append(_shl(W, x, (-q) & MB) & M)
                else:
                    out.append((x >> min(q, W)) & M)
            return out
        if op in ("mux", "bwmux"):
            ra, rb, rs = opnd(a[0]), opnd(a[1]), opnd(a[2])
            if ra is None or rb is None or rs is None:
                return None
            if op == "mux":
                return [(q if s & 1 else p) & M for p, q, s in zip(ra[0], rb[0], rs[0])]
            return [((p & (M ^ s)) | (q & s)) & M for p, q, s in zip(ra[0], rb[0], rs[0])]
        if op == "pmux":
            ra, rb, rs = opnd(a[1]), opnd(a[2]), opnd(a[3])
            if ra is None or rb is None or rs is None:
                return None
            n = rs[1]
            out = []
            for p, q, s in zip(ra[0], rb[0], rs[0]):
                if s == 0:
                    out.append(p & M)
                    continue
                acc = 0
                for i in range(n):
                    if (s >> i) & 1:
                        acc |= (q >> (i * y)) & M
                out.append(acc)
            return out
        if op == "bmux":
            ra, rs = opnd(a[1]), opnd(a[2])
            if ra is None or rs is None:
                return None
            return [(p >> (s * y)) & M if s * y < ra[1] else 0 for p, s in zip(ra[0], rs[0])]
        if op == "demux":
            ra, rs = opnd(a[1]), opnd(a[2])
            if ra is None or rs is None:
                return None
            return [_shl(y, p & M, s * ra[1]) for p, s in zip(ra[0], rs[0])]
        if op == "arst":
            pol, rst, rv, held = a
            rr, rrv, rx = opnd(rst), opnd(rv), opnd(held)
            if rr is None or rrv is None or rx is None:
                return None
            hit = int(bool(pol))
            return [(v if (r & 1) == hit else x) & M for r, v, x in zip(rr[0], rrv[0], rx[0])]
        if op == "lut":
            ra = opnd(a[2])
            if ra is None:
                return None
            table = a[1]
            return [((table >> x) & 1) & M if x < table.bit_length() else 0 for x in ra[0]]
        if op == "sop":
            _, width, depth, table = a[0], a[1], a[2], a[3]
            ra = opnd(a[4])
            if ra is None:
                return None
            out = []
            for x in ra[0]:
                hit = 0
                for i in range(depth):
                    ok = True
                    for j in range(width):
                        bit = (x >> j) & 1
                        if (table >> (2 * width * i + 2 * j)) & 1 and bit:
                            ok = False
                            break
                        if (table >> (2 * width * i + 2 * j + 1)) & 1 and not bit:
                            ok = False
                            break
                    if ok:
                        hit = 1
                        break
                out.append(hit & M)
            return out
        return None   # memRead, memWrite, div, mod, divfloor, modfloor, pow, cut*, field

    # -- signatures --------------------------------------------------------------

    def signatures(self) -> dict[tuple[str, int], int]:
        """`(node, bit) -> K-bit integer`, bit `c` being that net bit on sampled cycle `c`."""
        sig: dict[tuple[str, int], int] = {}
        for node in self.model.nodes:
            v = self.vals.get(("w", node.name))
            if v is None:
                continue
            if v.w == 1:
                sig[(node.name, 0)] = v.p
                continue
            w = v.w
            ws = self.words_of(v)
            if not ws:
                continue   # no sampled cycle: no signature (as `zip` of no columns)
            # The words of every cycle, last cycle first, as one MSB-first bit
            # string: bit `j` of cycle `c` sits at `(K-1-c)*w + (w-1-j)`, so the
            # stride-`w` slice from `w-1-j` reads bit `j` from cycle K-1 down to
            # cycle 0, i.e. the signature MSB first. One format per cycle and
            # one slice and parse per bit, all at C speed.
            spec = f"0{w}b"
            text = "".join([format(x, spec) for x in reversed(ws)])
            name = node.name
            for j in range(w):
                sig[(name, j)] = int(text[w - 1 - j::w], 2)
        return sig


def eval_model_traces(model: Model, state_rows: list[dict[str, str]], input_rows: list[list[int]],
                      skip: int = 0, max_cycles: int = 128
                      ) -> tuple[dict[tuple[str, int], int], int]:
    """Evaluate `model` on up to `max_cycles` evenly spaced cycles of a value trace.

    Returns `(sig_map, mask)`: `mask = (1 << K) - 1` for the `K` sampled cycles,
    and `sig_map[(node, bit)]` is a `K`-bit integer whose bit `c` is that bit of
    the node on sampled cycle `c`. Nodes with no value (an unmodelled op, or an
    operand without one) are absent."""
    ev = ModelEval(model, state_rows, input_rows, skip, max_cycles)
    return ev.signatures(), ev.mask


# ---------------------------------------------------------------------------
# Graph helpers


def _graph(model: Model) -> tuple[dict[str, tuple[str, ...]], dict[str, int]]:
    """Each node's operand nodes (in dependency order) and each node's position."""
    index = {n.name: i for i, n in enumerate(model.nodes)}
    preds = {n.name: tuple(sorted((r for r in n.refs() if r in index), key=index.__getitem__))
             for n in model.nodes}
    return preds, index


def _cone_sizes(model: Model, preds: dict[str, tuple[str, ...]], index: dict[str, int]
                ) -> dict[str, int]:
    """The number of nodes in each node's combinational cone, itself included.
    Exact (an integer bitset per node) up to `EXACT_CONE_LIMIT` nodes; above it,
    the tree count, which over-counts shared logic."""
    sizes: dict[str, int] = {}
    if len(model.nodes) <= EXACT_CONE_LIMIT:
        bits: list[int] = []
        for i, node in enumerate(model.nodes):
            b = 1 << i
            for p in preds[node.name]:
                b |= bits[index[p]]
            bits.append(b)
            sizes[node.name] = b.bit_count()
        return sizes
    for node in model.nodes:
        sizes[node.name] = min(1 << 30, 1 + sum(sizes[p] for p in preds[node.name]))
    return sizes


def _cone(preds: dict[str, tuple[str, ...]], roots: Sequence[str]) -> set[str]:
    seen: set[str] = set()
    stack = list(roots)
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(preds[x])
    return seen


def _frontier(preds: dict[str, tuple[str, ...]], starts: Sequence[str], stop: set[str]) -> set[str]:
    """The `stop` nodes reachable from `starts` along a path with no other `stop` node."""
    found: set[str] = set()
    seen: set[str] = set()
    stack = list(starts)
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        if x in stop:
            found.add(x)
        else:
            stack.extend(preds[x])
    return found


def _bus_roots(bus) -> list[str]:
    return list(dict.fromkeys(p.ref.name for p in bus if p.ref is not None and p.ref.space == "w"))


def _has_operand(node: Node) -> bool:
    """Whether the node reads any signal (not only constants)."""
    def visit(a) -> bool:
        if isinstance(a, list):
            return any(visit(p) for p in a)
        if isinstance(a, Piece):
            return a.ref is not None
        return isinstance(a, Ref)
    return any(visit(a) for a in node.args)


# ---------------------------------------------------------------------------
# Candidate discovery


def propose_cutpoints(rtl: Model, gate: Model, matches: Sequence["FlopMatch"], tra: "Traces", *,
                      min_nodes: int | None = None, min_gate_cone: int | None = None,
                      min_parent_cone: int | None = None, max_cutpoints: int | None = None
                      ) -> tuple[list[Cutpoint], list[WordCutpointGroup], dict[str, list[int]]]:
    """Gate nets that equal an RTL net bit (or its complement) on the value trace.

    Returns the cutpoints in the gate model's dependency order (`index` is the
    position), the multi-bit RTL nets all of whose bits are cutpoints, and, per
    large step/output cone (`"next.<path>"`, `"out.<path>"`), the frontier
    cutpoints inside it (those with no other cutpoint between them and the
    cone's root; at most `MAX_CUTPOINTS_PER_CONE`, the largest first kept)."""
    min_nodes = CUTPOINT_MIN_NODES if min_nodes is None else min_nodes
    min_gate_cone = CUTPOINT_MIN_GATE_CONE if min_gate_cone is None else min_gate_cone
    min_parent_cone = CUTPOINT_MIN_PARENT_CONE if min_parent_cone is None else min_parent_cone
    max_cutpoints = MAX_CUTPOINTS if max_cutpoints is None else max_cutpoints
    if len(gate.nodes) < min_nodes or tra.rows is None:
        return [], [], {}
    n_rows = min(len(tra.rows), len(tra.rt), len(tra.gt))
    if n_rows < tra.skip + 4:
        return [], [], {}

    gpreds, gindex = _graph(gate)
    gsize = _cone_sizes(gate, gpreds, gindex)

    # the large step and output cones of the gate model
    gstate = {v.name: v for v in gate.states}
    targets: list[tuple[str, list[str]]] = []
    for m in matches:
        var = gstate.get(m.field)
        if var is not None and var.next is not None and var.next in gindex:
            targets.append((f"next.{m.path}", [var.next]))
    out_paths = emit_lean.field_paths([s.name for s, _ in rtl.outputs])
    gout = {s.name: bus for s, bus in gate.outputs}
    for sig, _ in rtl.outputs:
        roots = _bus_roots(gout.get(sig.name, []))
        if roots:
            targets.append((f"out.{out_paths[sig.name]}", roots))
    large: list[tuple[str, list[str]]] = []
    in_large: set[str] = set()
    for label, roots in targets:
        cone = _cone(gpreds, roots)
        if len(cone) >= min_parent_cone:
            large.append((label, roots))
            in_large |= cone
    if not large:
        return [], [], {}

    rows = tra.rows[:n_rows]
    rsig, rmask = eval_model_traces(rtl, tra.rt[:n_rows], rows, tra.skip)
    gsig, gmask = eval_model_traces(gate, tra.gt[:n_rows], rows, tra.skip)
    assert rmask == gmask

    # RTL net bits by signature: the best (op value, cone size) net per signature
    rpreds, rindex = _graph(rtl)
    rsize = _cone_sizes(rtl, rpreds, rindex)
    best: dict[int, tuple[tuple, str, int]] = {}
    for (name, bit), sig in rsig.items():
        if sig == 0 or sig == rmask:
            continue
        node = rtl.node(name)
        if node.op in ("bus", "pos") or not _has_operand(node):
            continue
        score = (node.op in HIGH_VALUE_OPS, rsize[name], -rindex[name], bit)
        if sig not in best or score > best[sig][0]:
            best[sig] = (score, name, bit)

    # scan the gate nets; one cutpoint per RTL bit (the largest gate cone)
    next_roots = {v.next for v in gate.states if v.next is not None}
    chosen: dict[tuple[str, int], tuple[tuple, Cutpoint, int]] = {}
    for gi, node in enumerate(gate.nodes):
        name = node.name
        if node.width != 1 or name not in in_large or name in next_roots:
            continue
        size = gsize[name]
        if size < min_gate_cone:
            continue
        alias = node.op in ("bus", "pos")
        if alias and size < 4 * min_gate_cone:
            continue
        sig = gsig.get((name, 0))
        if sig is None or sig == 0 or sig == gmask:
            continue
        hit = best.get(sig)
        inverted = False
        if hit is None:
            hit = best.get(gmask ^ sig)
            inverted = True
        if hit is None:
            continue
        _, rname, rbit = hit
        rnode = rtl.node(rname)
        cp = Cutpoint(-1, rname, rbit, rnode.width, name, inverted, size, rsize[rname])
        key = (rname, rbit)
        rank = (not alias, not inverted, size, -gi)
        if key not in chosen or rank > chosen[key][0]:
            chosen[key] = (rank, cp, gi)

    entries = sorted(chosen.values(), key=lambda e: e[2])      # gate dependency order
    if len(entries) > max_cutpoints:
        have: dict[str, set[int]] = {}
        for _, cp, _ in entries:
            have.setdefault(cp.rtl_node, set()).add(cp.rtl_bit)
        def value(e):
            cp = e[1]
            complete = 1 < cp.rtl_width <= MAX_WORD_WIDTH and len(have[cp.rtl_node]) == cp.rtl_width
            return (complete, rtl.node(cp.rtl_node).op in HIGH_VALUE_OPS, cp.gate_cone_size)
        keep = sorted(entries, key=value, reverse=True)[:max_cutpoints]
        entries = sorted(keep, key=lambda e: e[2])
    cutpoints = [cp for _, cp, _ in entries]
    for k, cp in enumerate(cutpoints):
        cp.index = k
    by_gate = {cp.gate_node: cp for cp in cutpoints}
    stop = set(by_gate)

    for cp in cutpoints:
        cp.deps = tuple(sorted(by_gate[g].index for g in _frontier(gpreds, gpreds[cp.gate_node], stop)))

    # words: a multi-bit RTL net every bit of which is a cutpoint
    bits: dict[str, dict[int, int]] = {}
    for cp in cutpoints:
        bits.setdefault(cp.rtl_node, {})[cp.rtl_bit] = cp.index
    groups = []
    for node in rtl.nodes:
        got = bits.get(node.name)
        if got is not None and 1 < node.width <= MAX_WORD_WIDTH and set(got) == set(range(node.width)):
            groups.append(WordCutpointGroup(node.name, node.width,
                                            tuple(got[b] for b in range(node.width))))

    # the frontier cutpoints of each large cone
    per_cone: dict[str, list[int]] = {}
    for label, roots in large:
        found = [by_gate[g] for g in _frontier(gpreds, roots, stop)]
        if not found:
            continue
        found.sort(key=lambda cp: (-cp.gate_cone_size, cp.index))
        per_cone[label] = sorted(cp.index for cp in found[:MAX_CUTPOINTS_PER_CONE])
    return cutpoints, groups, per_cone


# ---------------------------------------------------------------------------
# Register support of the cones


def _state_reads(node: Node) -> set[str]:
    """The registers a node's arguments read directly."""
    out: set[str] = set()

    def visit(a) -> None:
        if isinstance(a, list):
            for p in a:
                visit(p)
        elif isinstance(a, Piece):
            if a.ref is not None and a.ref.space == "s":
                out.add(a.ref.name)
        elif isinstance(a, Ref) and a.space == "s":
            out.add(a.name)
    for a in node.args:
        visit(a)
    return out


def _node_support(model: Model, regs_of: Callable[[str], frozenset[str]]) -> dict[str, frozenset[str]]:
    """Per node, the RTL registers behind every state field its cone reads."""
    sup: dict[str, frozenset[str]] = {}
    empty: frozenset[str] = frozenset()
    for node in model.nodes:
        acc: set[str] = set()
        for r in node.refs():
            acc |= sup.get(r, empty)
        for s in _state_reads(node):
            acc |= regs_of(s)
        sup[node.name] = frozenset(acc)
    return sup


def _bus_support(bus, sup: dict[str, frozenset[str]], regs_of: Callable[[str], frozenset[str]]
                 ) -> frozenset[str]:
    acc: set[str] = set()
    for p in bus:
        if p.ref is None:
            continue
        if p.ref.space == "w":
            acc |= sup.get(p.ref.name, frozenset())
        elif p.ref.space == "s":
            acc |= regs_of(p.ref.name)
    return frozenset(acc)


def compute_cone_reg_support(rtl: Model, gate: Model, matches: Sequence["FlopMatch"]
                             ) -> dict[str, frozenset[str]]:
    """The RTL registers each step and output lemma depends on.

    `"next.<path>"` (per matched flop) is the union of the registers read by the
    RTL cone of `abs (RTL.next)` for that flop and by the gate cone of
    `gate.next (abs s)` for it; `"out.<path>"` likewise for an output. A gate
    register stands for the RTL registers its match reads (a register, a decoder's
    register, or every register in an expression match's cone)."""
    rtl_support = _node_support(rtl, lambda s: frozenset({s}))
    rvar = {v.name: v for v in rtl.states}

    def match_regs(m: "FlopMatch") -> frozenset[str]:
        if m.decoder is not None:
            return frozenset({m.decoder[0]})
        if m.net is not None:
            if m.net[0] == "w" and m.net[1] in rtl_support:
                return rtl_support[m.net[1]]
            if m.net[0] == "s":
                return frozenset({m.net[1]})
        return frozenset({m.reg})

    abs_regs = {m.field: match_regs(m) for m in matches}
    empty: frozenset[str] = frozenset()
    gate_regs = lambda s: abs_regs.get(s, empty)
    gate_support = _node_support(gate, gate_regs)
    gvar = {v.name: v for v in gate.states}

    def next_support(regs: frozenset[str]) -> frozenset[str]:
        acc: set[str] = set()
        for r in regs:
            var = rvar.get(r)
            if var is not None and var.next is not None:
                acc |= rtl_support.get(var.next, empty)
        return frozenset(acc)

    support: dict[str, frozenset[str]] = {}
    for m in matches:
        gv = gvar.get(m.field)
        gpart = gate_support.get(gv.next, empty) if gv is not None and gv.next is not None else empty
        support[f"next.{m.path}"] = next_support(abs_regs[m.field]) | gpart
    out_paths = emit_lean.field_paths([s.name for s, _ in rtl.outputs])
    gout = {s.name: bus for s, bus in gate.outputs}
    for sig, rbus in rtl.outputs:
        path = out_paths[sig.name]
        rpart = _bus_support(rbus, rtl_support, lambda s: frozenset({s}))
        gpart = _bus_support(gout.get(sig.name, []), gate_support, gate_regs)
        # abs of the registers the output reads is not needed: the output is read at `s`
        support[f"out.{path}"] = rpart | gpart
    return support


# ---------------------------------------------------------------------------
# Lean emission


def _wire_def(model: Model, name: str, node_name: str, bit: int | None, state_ty: str,
              input_ty: str, arg_names: tuple[str, str] = ("s", "i")) -> tuple[list[str], list[str]]:
    """`def name (s : state_ty) (i : input_ty)` computing bit `bit` of the node
    (or the whole node when `bit` is None). The bit of a wider node is cut with
    `Cells.sliceF`, exactly as the emitter writes a slice, so `model_reduce` gives
    the same term here as inside `next`/`out`. Returns the lines and every
    definition they introduce (the chunk defs, then `name`)."""
    node = model.node(node_name)
    if node.width == 0:
        raise AssertionError(f"{name}: {node_name} is not a value")
    render = emit_lean._Render(model)
    s, i = arg_names
    prelude, body, access = render.emit_cone(model.cone([node_name]), {node_name}, name,
                                             [f"({s} : {state_ty})", f"({i} : {input_ty})"], [s, i])
    expr = access[node_name]
    if bit is None:
        ty, doc = f"BitVec {node.width}", f"The RTL/gate net `{node_name}`."
    else:
        ty, doc = "BitVec 1", f"Bit {bit} of the net `{node_name}`."
        if node.width != 1:
            expr = f"(Cells.sliceF {bit} 1 {expr})"
    lines = prelude + [f"/-- {doc} -/", f"def {name} ({s} : {state_ty}) ({i} : {input_ty}) : {ty} :="]
    lines += body + [f"  {expr}", ""]
    defs = [l.split()[1] for l in prelude if l.startswith("def ")] + [name]
    return lines, defs


def _names(x) -> list[str]:
    if isinstance(x, str):
        return [x] if x.strip() else []
    return [y for y in x if y]


def emit_cutpoint_section(rtl: Model, gate: Model, rns: str, gns: str, ens: str,
                          cutpoints: Sequence[Cutpoint], word_groups: Sequence[WordCutpointGroup],
                          unfold_base, *, inv_present: bool = False,
                          inv_clauses_by_cp: dict[int, Sequence[int]] | None = None
                          ) -> tuple[list[str], list[str], dict[int, tuple[str, str, str]],
                                     dict[str, str]]:
    """The Lean text of the cutpoints, to sit inside `namespace {ens}` after `abs`
    (and `inv`, `inv_proj_<j>` when `inv_present`).

    Per cutpoint `k`: `cp_rtl_<k> (s : RTL.State) (i : Input) : BitVec 1`,
    `cp_gate_<k> (s : Netlist.State) (i : Input) : BitVec 1` and

        theorem cp_eq_<k> : [inv s = true →] cp_gate_<k> (abs s) i = [~~~]cp_rtl_<k> s i

    proved by reducing both sides and `cone_eq`, with the equalities of the
    cutpoints directly below it (`deps`) rewritten in by `apply_cutpoints`. Per
    word group `g`: `cp_rtl_w_<g> : BitVec <width>`, the whole RTL net.

    `unfold_base` (a string or a list) is what every `model_reduce` unfolds
    (`abs`, the models' definitions, ...). Returns the lines, the names of every
    definition added (fully qualified, for later `model_reduce` lists),
    `cp_info[k] = (theorem name, gate def, RTL def)` (defs fully qualified) and
    the whole-net def of each word group's RTL node. Each cutpoint's
    `thm_name`, `def_gate` and `def_rtl` are filled in too."""
    inv_clauses_by_cp = inv_clauses_by_cp or {}
    base = _names(unfold_base)
    lines: list[str] = []
    new_defs: list[str] = []
    own: dict[int, list[str]] = {}      # a cutpoint's own definitions (gate and RTL, fully qualified)
    cp_info: dict[int, tuple[str, str, str]] = {}
    rty, gty, ity = f"{rns}.State", f"{gns}.State", f"{gns}.Input"

    for cp in cutpoints:
        k = cp.index
        rl, rd = _wire_def(rtl, f"cp_rtl_{k}", cp.rtl_node, cp.rtl_bit, rty, ity)
        gl, gd = _wire_def(gate, f"cp_gate_{k}", cp.gate_node, 0, gty, ity)
        lines += rl + gl
        full = [f"{ens}.{d}" for d in rd + gd]
        own[k] = full
        new_defs += full
        cp.def_rtl, cp.def_gate, cp.thm_name = f"{ens}.cp_rtl_{k}", f"{ens}.cp_gate_{k}", f"cp_eq_{k}"
        cp_info[k] = (cp.thm_name, cp.def_gate, cp.def_rtl)

    word_def: dict[str, str] = {}
    for g, grp in enumerate(word_groups):
        wl, wd = _wire_def(rtl, f"cp_rtl_w_{g}", grp.rtl_node, None, rty, ity)
        lines += wl
        new_defs += [f"{ens}.{d}" for d in wd]
        grp.def_rtl_word = f"{ens}.cp_rtl_w_{g}"
        word_def[grp.rtl_node] = grp.def_rtl_word

    pre = "inv s = true → " if inv_present else ""
    harg = " h" if inv_present else ""
    for cp in cutpoints:
        k = cp.index
        rhs = f"cp_rtl_{k} s i"
        if cp.inverted:
            rhs = f"~~~({rhs})"
        clauses = list(inv_clauses_by_cp.get(k, ()))
        lines += [f"/-- The gate net `{cp.gate_node}` is {'the complement of ' if cp.inverted else ''}"
                  f"bit {cp.rtl_bit} of the RTL net `{cp.rtl_node}`. -/",
                  f"theorem cp_eq_{k} (s : {rns}.State) (i : {gns}.Input) :",
                  f"    {pre}cp_gate_{k} (abs s) i = {rhs} := by"]
        if inv_present:
            lines.append("  intro h")
            lines += [f"  have hc_{j} := inv_proj_{j} s h" for j in clauses]
        lines += [f"  have hcp_{d} := cp_eq_{d} s i{harg}" for d in cp.deps]
        if inv_present:
            lines.append("  clear h")
        lines.append(f"  model_reduce [{', '.join(base + own[k])}]")
        if cp.deps:
            unfold = base + [d for dep in cp.deps for d in own[dep]]
            lines.append(f"  apply_cutpoints [{', '.join(unfold)}] "
                         f"[{', '.join(f'hcp_{d}' for d in cp.deps)}]")
        lines += ["  cone_eq_inv" if clauses else "  cone_eq", ""]
    return lines, new_defs, cp_info, word_def
