"""Emit a `Model` as BTOR2, for untrusted model checkers (M4).

The BTOR2 file is written from the same IR as the Lean model, with the same
meaning per cell (`ASIClib.Cells`), and its state variables carry the Lean
`State` field names. A checker's inductive invariant therefore comes back as
a formula over those fields, ready to be stated and re-proved in Lean. The
translation needs no trust: if it diverged from `Cells`, the Lean proof of
the invariant would fail, never succeed wrongly.

Cells without a compact bit-vector form here (division, `$pow`, memories,
signed shift amounts, cut instances) are rejected with `Unsupported`.

The property is the conjunction of the model's `assert` checks; `bad` is its
negation. Its `assume` checks become `constraint`s. Inputs are named `in__<field>` so they can never be confused with a
state field.

The assertions read the inputs of the cycle, while a checker proves
properties of the state, so the property is delayed into one extra register
`asiclib__ok` (initially 1, next value the property of the cycle) and `bad` is
`!asiclib__ok`. From the checker's invariant `J(s, ok)` the Lean side takes
`inv s := J(s, 1)`. This is inductive and implies the property: `J(s, 1)` gives
`J(next s i, prop s i)`, and `J` implies `ok`. `bv_decide` re-proves all of it.
"""

from __future__ import annotations

from asiclib.errors import Unsupported
from asiclib.ir import Bus, Model, Node, Piece, Ref

OK = "asiclib__ok"


class _Btor:
    def __init__(self, model: Model):
        self.m = model
        self.lines: list[str] = []
        self.n = 0
        self.sorts: dict[int, int] = {}
        self.refs: dict[tuple[str, str], int] = {}
        self.width: dict[tuple[str, str], int] = {}
        self.consts: dict[tuple[int, int], int] = {}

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

    def build(self) -> str:
        m = self.m
        if m.instances:
            raise Unsupported("the model checker runs on the flat model (no cut instances)")
        if m.memories:
            raise Unsupported(f"memories ({', '.join(x.name for x in m.memories)}) are not supported by "
                              f"the model checker yet")
        asserts = m.asserts()
        if not asserts:
            raise Unsupported("the design has no assertions to prove")
        for sig in m.inputs:
            self.width[("i", sig.name)] = sig.width
            self.refs[("i", sig.name)] = self.emit(f"input {self.sort(sig.width)} in__{sig.name}")
        inits = {v.name: self.const(v.width, v.init) for v in m.states}  # pono: before the states
        one = self.const(1, 1)
        for v in m.states:
            self.width[("s", v.name)] = v.width
            self.refs[("s", v.name)] = self.emit(f"state {self.sort(v.width)} {v.name}")
        okv = self.emit(f"state {self.sort(1)} {OK}")
        self.emit(f"init {self.sort(1)} {okv} {one}")
        for v in m.states:
            sid = self.refs[("s", v.name)]
            self.emit(f"init {self.sort(v.width)} {sid} {inits[v.name]}")
        assumes = m.assumes()
        roots = [v.next for v in m.states if v.next] +             [b for c in asserts + assumes for b in (c.en, c.a)]
        for n in m.cone(roots):
            self.width[("w", n.name)] = n.width
            self.refs[("w", n.name)] = self.node(n)
        for v in m.states:
            nid = self.refs[("w", v.next)] if v.next else self.refs[("s", v.name)]
            self.emit(f"next {self.sort(v.width)} {self.refs[('s', v.name)]} {nid}")
        ok = None
        for c in asserts:
            (en, wen), (av, wa) = self.bus(c.en), self.bus(c.a)
            one = self.op(1, "or", self.op(1, "not", self.bool1(en, wen)), self.bool1(av, wa))
            ok = one if ok is None else self.op(1, "and", ok, one)
        for c in assumes:  # every step of a trace satisfies the assumptions
            (en, wen), (av, wa) = self.bus(c.en), self.bus(c.a)
            self.emit(f"constraint {self.op(1, 'or', self.op(1, 'not', self.bool1(en, wen)), self.bool1(av, wa))}")
        # the property reads inputs: a checker wants a property of the state,
        # so it is delayed into the register `OK` (see the module docstring)
        self.emit(f"next {self.sort(1)} {okv} {ok}")
        self.emit(f"bad {self.op(1, 'not', okv)}")
        return "\n".join(self.lines) + "\n"


def emit(model: Model) -> str:
    return _Btor(model).build()
