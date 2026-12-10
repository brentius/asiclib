"""Emit a `Model` as BTOR2, for untrusted model checkers (M4).

The BTOR2 file is written from the same IR as the Lean model, with the same
meaning per cell (`ASIClib.Cells`), and its state variables carry the Lean
`State` field names. A checker's inductive invariant therefore comes back as
a formula over those fields, ready to be stated and re-proved in Lean. The
translation needs no trust: if it diverged from `Cells`, the Lean proof of
the invariant would fail, never succeed wrongly.

Small memories are expanded into one bit-vector state per word. Division and
modulo are written as the `BitVec` operations `Equiv.lean` rewrites them to
(`div_u_ge`, `div_s`, ...), with a zero divisor guarded to `Cells`' x-choice.
Cells without a compact bit-vector form here (`$pow`, signed `$divfloor`,
oversized memories, cut instances) are rejected with `Unsupported`.

The property is the conjunction of the model's `assert` checks; `bad` is its
negation. Its `assume` checks become `constraint`s. Inputs are named `in__<field>` so they can never be confused with a
state field.

A cover query instead asks for one cover's `en && a`. Both queries use the
same initial states, transitions and assumptions.

The assertions read the inputs of the cycle, while a checker proves
properties of the state, so the property is delayed into one extra register
`asiclib__ok` (initially 1, next value the property of the cycle) and `bad` is
`!asiclib__ok`. From the checker's invariant `J(s, ok)` the Lean side takes
`inv s := J(s, 1)`. This is inductive and implies the property: `J(s, 1)` gives
`J(next s i, prop s i)`, and `J` implies `ok`. `bv_decide` re-proves all of it.
"""

from __future__ import annotations

from collections.abc import Iterator

from asiclib.errors import Unsupported
from asiclib.ir import Bus, Check, Memory, Model, Node

OK = "asiclib__ok"
MEMORY_BIT_LIMIT = 1024  # cumulative memory state per checker model


def memories_fit(model: Model) -> bool:
    return sum(mem.size * mem.width for mem in model.memories) <= MEMORY_BIT_LIMIT


def memory_words(model: Model) -> Iterator[tuple[Memory, int, str]]:
    """Yield (memory, array index, BTOR2 state name) in declaration order."""
    used = {state.name for state in model.states}
    for mem in model.memories:
        for index in range(mem.size):
            name = f"asiclib__mem_{mem.name}_{index}"
            while name in used:
                name += "_"
            used.add(name)
            yield mem, index, name


class _Btor:
    def __init__(self, model: Model):
        self.m = model
        self.lines: list[str] = []
        self.n = 0
        self.sorts: dict[int, int] = {}
        self.refs: dict[tuple[str, str], int] = {}
        self.width: dict[tuple[str, str], int] = {}
        self.consts: dict[tuple[int, int], int] = {}
        self.mem_refs: dict[tuple[str, str], list[int]] = {}

    def emit(self, text: str) -> int:
        self.n += 1
        self.lines.append(f"{self.n} {text}")
        return self.n

    def sort(self, w: int) -> int:
        if w not in self.sorts:
            self.sorts[w] = self.emit(f"sort bitvec {w}")
        return self.sorts[w]

    def const(self, w: int, v: int) -> int:
        key = (w, v & ((1 << w) - 1))
        if key not in self.consts:
            self.consts[key] = self.emit(f"const {self.sort(w)} {format(key[1], f'0{w}b')}")
        return self.consts[key]

    def op(self, w: int, name: str, *args) -> int:
        return self.emit(f"{name} {self.sort(w)} " + " ".join(str(a) for a in args))

    # -- widths ---------------------------------------------------------------

    def uext(self, x: int, frm: int, to: int) -> int:
        if to == frm:
            return x
        if to > frm:
            return self.op(to, "uext", x, to - frm)
        return self.op(to, "slice", x, to - 1, 0)

    def sext(self, x: int, frm: int, to: int) -> int:
        if to == frm:
            return x
        if to > frm:
            return self.op(to, "sext", x, to - frm)
        return self.op(to, "slice", x, to - 1, 0)

    def ext(self, signed: bool, x: int, frm: int, to: int) -> int:
        return self.sext(x, frm, to) if signed else self.uext(x, frm, to)

    def bus(self, b: Bus) -> tuple[int, int]:
        """The node and width of a bus."""
        acc, accw = None, 0
        for p in b:  # least significant first
            if p.ref is None:
                x = self.const(p.length, p.value)
            else:
                full = self.refs[(p.ref.space, p.ref.name)]
                fw = self.width[(p.ref.space, p.ref.name)]
                x = full if (p.lo == 0 and p.length == fw) else self.op(p.length, "slice", full,
                                                                        p.lo + p.length - 1, p.lo)
            acc = x if acc is None else self.op(accw + p.length, "concat", x, acc)
            accw += p.length
        if acc is None:
            raise Unsupported("an empty bus")
        return acc, accw

    def bool1(self, x: int, w: int) -> int:
        """A 1-bit truth value: `x != 0`."""
        return x if w == 1 else self.op(1, "redor", x)

    def divmod(self, n: Node) -> int:
        """`$div`, `$mod`, `$divfloor`, `$modfloor`, exactly as the rewrites in
        `Equiv.lean` (`div_u_ge`, `div_s`, ...) state them, so the Lean re-proof
        sees the same operations: unsigned at the wider operand width, signed at
        the widest of the operands and the output. BTOR2 follows SMT-LIB on a zero
        divisor (`udiv`/`sdiv` give all ones or ±1); `Cells` gives 0 there, so the
        quotient is guarded. Remainders by zero are `A` in both."""
        op, (s, y, abus, bbus) = n.op, n.args
        (x, wx), (z, wz) = self.bus(abus), self.bus(bbus)
        if s and op == "divfloor":
            raise Unsupported(f"{n.origin or n.name}: signed `$divfloor` has no BTOR2 form for the model checker")
        W = max(wx, wz, y) if s else max(wx, wz)
        x, z = self.ext(s, x, wx, W), self.ext(s, z, wz, W)
        if op in ("div", "divfloor"):
            q = self.op(W, "sdiv" if s else "udiv", x, z)
            r = self.op(W, "ite", self.op(1, "eq", z, self.const(W, 0)), self.const(W, 0), q)
        elif op == "mod" or not s:
            r = self.op(W, "srem" if s else "urem", x, z)
        else:  # signed modfloor
            r = self.op(W, "smod", x, z)
        return self.ext(s, r, W, y)

    # -- cells ------------------------------------------------------------------

    def node(self, n: Node) -> int:
        op, a, y = n.op, n.args, n.width
        if op == "bus":
            return self.bus(a[0])[0]
        if op in ("not", "pos", "neg"):
            x, w = self.bus(a[2])
            x = self.ext(a[0], x, w, y)
            return x if op == "pos" else self.op(y, op, x)
        if op in ("and", "or", "xor", "xnor", "add", "sub", "mul"):
            (x, wx), (z, wz) = self.bus(a[2]), self.bus(a[3])
            return self.op(y, op, self.ext(a[0], x, wx, y), self.ext(a[0], z, wz, y))
        if op in ("lt", "le", "gt", "ge", "eq", "ne"):
            s = a[0]
            (x, wx), (z, wz) = self.bus(a[2]), self.bus(a[3])
            W = max(wx, wz)
            x, z = self.ext(s, x, wx, W), self.ext(s, z, wz, W)
            name = {"eq": "eq", "ne": "neq"}.get(op) or (("s" if s else "u") + {
                "lt": "lt", "le": "lte", "gt": "gt", "ge": "gte"}[op])
            return self.uext(self.op(1, name, x, z), 1, y)
        if op in ("reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor", "logicNot"):
            x, w = self.bus(a[1])
            r = {"reduceAnd": "redand", "reduceOr": "redor", "reduceBool": "redor",
                 "reduceXor": "redxor", "reduceXnor": "redxor", "logicNot": "redor"}[op]
            b = self.op(1, r, x)
            if op in ("reduceXnor", "logicNot"):
                b = self.op(1, "not", b)
            return self.uext(b, 1, y)
        if op in ("logicAnd", "logicOr"):
            (x, wx), (z, wz) = self.bus(a[1]), self.bus(a[2])
            b = self.op(1, "and" if op == "logicAnd" else "or",
                        self.op(1, "redor", x), self.op(1, "redor", z))
            return self.uext(b, 1, y)
        if op in ("shl", "sshl"):
            (x, wx), (z, wz) = self.bus(a[2]), self.bus(a[3])
            x = self.ext(a[0], x, wx, y)
            W = max(y, wz)
            r = self.op(W, "sll", self.uext(x, y, W), self.uext(z, wz, W))
            return self.uext(r, W, y)
        if op in ("div", "mod", "divfloor", "modfloor"):
            return self.divmod(n)
        if op in ("shift", "shiftx") and a[1 if op == "shift" else 0]:
            # Signed shift amount: a negative `B` shifts left by `-B` (`Cells.shift`).
            s = a[0] if op == "shift" else False
            (x, wx), (z, wz) = self.bus(a[3] if op == "shift" else a[2]), \
                self.bus(a[4] if op == "shift" else a[3])
            X = max(y, wx)
            x = self.ext(s, x, wx, X)
            W = max(X, wz)
            xw = self.uext(x, X, W)
            neg = self.op(1, "slice", z, wz - 1, wz - 1)
            left = self.op(W, "sll", xw, self.uext(self.op(wz, "neg", z), wz, W))
            right = self.op(W, "srl", xw, self.uext(z, wz, W))
            return self.uext(self.op(W, "ite", neg, left, right), W, y)
        if op in ("shr", "sshr") or (op in ("shift", "shiftx") and not a[1 if op == "shift" else 0]):
            if op in ("shift", "shiftx"):
                s = a[0] if op == "shift" else False
                (x, wx), (z, wz) = self.bus(a[3] if op == "shift" else a[2]), \
                    self.bus(a[4] if op == "shift" else a[3])
                arith = False
            else:
                s = a[0]
                (x, wx), (z, wz) = self.bus(a[2]), self.bus(a[3])
                arith = op == "sshr" and s
            X = max(y, wx)
            x = self.ext(s, x, wx, X)
            W = max(X, wz)
            if arith:
                r = self.op(W, "sra", self.sext(x, X, W), self.uext(z, wz, W))
            else:
                r = self.op(W, "srl", self.uext(x, X, W), self.uext(z, wz, W))
            return self.uext(r, W, y)
        if op == "mux":
            (x, _), (z, _), (sel, ws) = self.bus(a[0]), self.bus(a[1]), self.bus(a[2])
            return self.op(y, "ite", sel, z, x)
        if op == "bwmux":
            (x, _), (z, _), (sel, _) = self.bus(a[0]), self.bus(a[1]), self.bus(a[2])
            return self.op(y, "or", self.op(y, "and", x, self.op(y, "not", sel)), self.op(y, "and", z, sel))
        if op == "pmux":
            (x, _), (b, _), (sel, ws) = self.bus(a[1]), self.bus(a[2]), self.bus(a[3])
            acc = self.const(y, 0)
            for k in range(ws):
                bit = self.op(1, "slice", sel, k, k)
                part = self.op(y, "slice", b, (k + 1) * y - 1, k * y)
                acc = self.op(y, "or", acc, self.op(y, "ite", bit, part, self.const(y, 0)))
            return self.op(y, "ite", self.op(1, "redor", sel), acc, x)
        if op == "arst":
            pol, rst, rv, x = a
            (r, _), (v, _) = self.bus(rst), self.bus(x)
            hit = self.op(1, "eq", r, self.const(1, 1 if pol else 0))
            return self.op(y, "ite", hit, self.const(y, rv.value), v)
        if op == "lut":
            yw, table, abus = a
            x, w = self.bus(abus)
            if w > 10:
                raise Unsupported(f"{n.origin}: $lut with {w} inputs")
            acc = self.const(1, 0)
            for k in range(1 << w):
                if (table >> k) & 1:
                    acc = self.op(1, "or", acc, self.op(1, "eq", x, self.const(w, k)))
            return self.uext(acc, 1, y)
        raise Unsupported(f"{n.origin or n.name}: cell `{op}` has no BTOR2 form for the model checker")

    # -- memories --------------------------------------------------------------

    def memory_states(self, *, arbitrary_init: bool = False) -> None:
        if not memories_fit(self.m):
            bits = sum(mem.size * mem.width for mem in self.m.memories)
            raise Unsupported(f"memories use {bits} bits; the BTOR2 expansion limit is {MEMORY_BIT_LIMIT} bits")
        words = [(mem, name, None if arbitrary_init else self.const(mem.width, mem.init[index]))
                 for mem, index, name in memory_words(self.m)]
        for mem, name, init in words:
            sort = self.sort(mem.width)
            word = self.emit(f"state {sort} {name}")
            self.mem_refs.setdefault(("s", mem.name), []).append(word)
            if init is not None:
                self.emit(f"init {sort} {word} {init}")

    def memory_next(self) -> None:
        for mem in self.m.memories:
            words = self.mem_refs[("s", mem.name)]
            updated = self.mem_refs[("w", mem.next)] if mem.next else words
            for cur, nxt in zip(words, updated, strict=True):
                self.emit(f"next {self.sort(mem.width)} {cur} {nxt}")

    def memory_read(self, n: Node) -> int:
        src, offset, bus = n.args
        words = self.mem_refs[(src.space, src.name)]
        addr, aw = self.bus(bus)
        zero = self.const(n.width, 0)

        def mux(lo: int, hi: int) -> int:
            if lo == hi:
                return zero
            if hi - lo == 1:
                hit = self.op(1, "eq", addr, self.const(aw, offset + lo))
                return self.op(n.width, "ite", hit, words[lo], zero)
            mid = (lo + hi) // 2
            low = self.op(1, "ult", addr, self.const(aw, offset + mid))
            return self.op(n.width, "ite", low, mux(lo, mid), mux(mid, hi))

        # The address is unsigned. Words above the address width cannot be selected.
        return mux(0, max(0, min(len(words), (1 << aw) - offset)))

    def memory_write(self, n: Node) -> list[int]:
        src, offset, bus, data, enable = n.args
        words = self.mem_refs[(src.space, src.name)]
        addr, aw = self.bus(bus)
        value, w = self.bus(data)
        en, _ = self.bus(enable)
        keep = self.op(w, "not", en)
        incoming = self.op(w, "and", value, en)
        updated = []
        for index, word in enumerate(words):
            if offset + index >= (1 << aw):
                updated.append(word)
                continue
            hit = self.op(1, "eq", addr, self.const(aw, offset + index))
            merged = self.op(w, "or", self.op(w, "and", word, keep), incoming)
            updated.append(self.op(w, "ite", hit, merged, word))
        return updated

    def logic(self, roots: list) -> None:
        roots = roots + [mem.next for mem in self.m.memories if mem.next]
        for n in self.m.cone(roots):
            key = ("w", n.name)
            if n.op == "memWrite":
                self.mem_refs[key] = self.memory_write(n)
            else:
                self.width[key] = n.width
                self.refs[key] = self.memory_read(n) if n.op == "memRead" else self.node(n)

    def build(self, cover: Check | None = None, *, delay_cover: bool = False,
              arbitrary_memory_init: bool = False) -> str:
        m = self.m
        if m.instances:
            raise Unsupported("the model checker runs on the flat model (no cut instances)")
        checks = [cover] if cover is not None else m.asserts()
        if not checks:
            raise Unsupported("the design has no assertions to prove")
        for sig in m.inputs:
            self.width[("i", sig.name)] = sig.width
            self.refs[("i", sig.name)] = self.emit(f"input {self.sort(sig.width)} in__{sig.name}")
        inits = {v.name: self.const(v.width, v.init) for v in m.states}  # pono: before the states
        delay = cover is None or delay_cover
        monitor_init = self.const(1, int(cover is None)) if delay else None
        self.memory_states(arbitrary_init=arbitrary_memory_init)
        for v in m.states:
            self.width[("s", v.name)] = v.width
            self.refs[("s", v.name)] = self.emit(f"state {self.sort(v.width)} {v.name}")
        if delay:
            name = OK if cover is None else "asiclib__cover_hit"
            if cover is not None:
                used = {v.name for v in m.states}
                while name in used:
                    name += "_"
            monitor = self.emit(f"state {self.sort(1)} {name}")
            self.emit(f"init {self.sort(1)} {monitor} {monitor_init}")
        for v in m.states:
            sid = self.refs[("s", v.name)]
            self.emit(f"init {self.sort(v.width)} {sid} {inits[v.name]}")
        assumes = m.assumes()
        roots = [v.next for v in m.states if v.next] + [b for c in checks + assumes for b in (c.en, c.a)]
        self.logic(roots)
        self.memory_next()
        for v in m.states:
            nid = self.refs[("w", v.next)] if v.next else self.refs[("s", v.name)]
            self.emit(f"next {self.sort(v.width)} {self.refs[('s', v.name)]} {nid}")
        def implies(c: Check) -> int:
            en, a = self.bool1(*self.bus(c.en)), self.bool1(*self.bus(c.a))
            return self.op(1, "or", self.op(1, "not", en), a)

        for c in assumes:  # every step of a trace satisfies the assumptions
            premise = implies(c)
            if delay_cover:
                # Pono needs a state-only bad property. Its extra frame may
                # occur even if the cover cycle has no legal successor input.
                premise = self.op(1, "or", monitor, premise)
            self.emit(f"constraint {premise}")
        if cover is not None:
            hit = self.op(1, "and", self.bool1(*self.bus(cover.en)), self.bool1(*self.bus(cover.a)))
            if delay_cover:
                self.emit(f"next {self.sort(1)} {monitor} {hit}")
                hit = monitor
            self.emit(f"bad {hit}")
        else:
            ok = implies(checks[0])
            for c in checks[1:]:
                ok = self.op(1, "and", ok, implies(c))
            self.emit(f"next {self.sort(1)} {monitor} {ok}")
            self.emit(f"bad {self.op(1, 'not', monitor)}")
        return "\n".join(self.lines) + "\n"


def emit(model: Model) -> str:
    return _Btor(model).build()


def emit_cover(model: Model, cover: Check, *, delayed: bool = False, arbitrary_memory_init: bool = False) -> str:
    return _Btor(model).build(cover, delay_cover=delayed, arbitrary_memory_init=arbitrary_memory_init)


_VERILOG_UNARY = {"not": "~", "neg": "-", "redand": "&", "redor": "|", "redxor": "^"}
_VERILOG_BINARY = {
    "and": "&", "or": "|", "xor": "^", "xnor": "~^", "add": "+", "sub": "-", "mul": "*",
    "eq": "==", "neq": "!=", "sll": "<<", "srl": ">>", "sra": ">>>",
    **{sign + op: symbol for sign in ("u", "s")
       for op, symbol in (("lt", "<"), ("lte", "<="), ("gt", ">"), ("gte", ">="))},
}


def _verilog_ref(node: str) -> str:
    return f"~n{node[1:]}" if node.startswith("-") else f"n{node}"


def _verilog_expr(op: str, args: list[str]) -> str:
    refs = [_verilog_ref(arg) for arg in args]
    if op in _VERILOG_UNARY:
        return f"{_VERILOG_UNARY[op]}({refs[0]})"
    if op in _VERILOG_BINARY:
        a, b = refs
        if op in {"slt", "slte", "sgt", "sgte"}:
            a, b = f"$signed({a})", f"$signed({b})"
        if op == "sra":
            a = f"$signed({a})"
        return f"{a} {_VERILOG_BINARY[op]} {b}"
    if op == "ite":
        return f"{refs[0]} ? {refs[1]} : {refs[2]}"
    if op == "slice":
        return f"n{args[0]}[{args[1]}:{args[2]}]"
    if op == "concat":
        return "{" + ", ".join(refs) + "}"
    if op in {"uext", "sext"}:
        return f"$signed({refs[0]})" if op == "sext" else refs[0]
    raise Unsupported(f"ABC BTOR2 lowering does not support {op!r}")


def assertion_verilog(text: str) -> tuple[str, dict[str, tuple[str, int, int]]]:
    """Lower our assertion BTOR2 to Verilog for Yosys to bit-blast.

    Numeric wire names recover the original SMT field, width and initial value
    via the AIGER latch map. The implicit global clock is one IR step even
    when the original RTL uses multiple edge domains or clock enables.
    """
    sorts: dict[str, int] = {}
    states: dict[str, tuple[str, int]] = {}
    init: dict[str, int] = {}
    constants: dict[str, str] = {}
    ports = []
    body = []
    monitor = None
    bads = 0
    for line in text.splitlines():
        node, op, *args = line.split()
        if op == "sort" and args[0] == "bitvec":
            sorts[node] = int(args[1])
            continue
        if op == "bad":
            body.append(f"always @* assert (!({_verilog_ref(args[0])}));")
            bads += 1
            continue
        if op == "constraint":
            if monitor is None:
                raise Unsupported("ABC BTOR2 lowering needs a named assertion monitor")
            # The delayed bad signal already sampled the property at a legal
            # input. Allow that signal through ABC fold even if the state it
            # arrives in cannot satisfy the assumptions on the following cycle.
            body.append(f"always @* assume (!{monitor} || {_verilog_ref(args[0])});")
            continue
        width = sorts[args[0]]
        name = f"n{node}"
        if op == "input":
            ports.append(f"input [{width - 1}:0] {name}")
        elif op == "state":
            states[name] = (args[1], width)
            body.append(f"reg [{width - 1}:0] {name};")
            if args[1] == OK:
                monitor = name
        elif op == "init":
            target = f"n{args[1]}"
            bits = constants[args[2]]
            init[target] = int(bits, 2)
            body.append(f"initial {target} = {width}'b{bits};")
        elif op == "next":
            body.append(f"always @($global_clock) n{args[1]} <= {_verilog_ref(args[2])};")
        else:
            if op == "const":
                constants[node] = args[1]
                rhs = f"{width}'b{args[1]}"
            else:
                rhs = _verilog_expr(op, args[1:])
            body.append(f"wire [{width - 1}:0] {name} = {rhs};")
    if bads != 1 or monitor is None or init.keys() != states.keys():
        raise Unsupported("ABC BTOR2 lowering requires one delayed bad property and initialized state")
    verilog = "\n".join([f"module asiclib_checker({', '.join(ports)});", *body, "endmodule", ""])
    return verilog, {wire: (name, width, init[wire]) for wire, (name, width) in states.items()}
