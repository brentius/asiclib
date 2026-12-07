"""The pure-Python simulator (`asiclib.sim`) against `ASIClib.Cells` and the Lean model.

Without tools: the spot checks written under `lean/ASIClib/Cells.lean`, more
hand-computed vectors, and a random cross-check against the cutpoint evaluator
(an independent implementation of the same cells). With Yosys and Lean: the
register and probe traces of `sim.state_probe_trace` and of the emitted Lean
model (`difftest.state_probe_trace` with `ASICLIB_LEAN_TRACE=1`) must be equal,
string for string, on several designs and on a model holding every cell kind.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import random

import pytest

from asiclib import config, cutpoints, difftest, ir, sim, tools
from asiclib.errors import Unsupported
from asiclib.ir import Memory, Model, Node, Piece, Ref, Signal, StateVar

REPO = Path(__file__).resolve().parents[2]
needs_lean = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")


# ---------------------------------------------------------------------------
# Building models by hand


def C(value: int, length: int) -> Piece:
    return Piece(length, None, 0, value)


def W(name: str, lo: int = 0, length: int = 1) -> Piece:
    return Piece(length, Ref("w", name), lo)


def S(name: str, lo: int = 0, length: int = 1) -> Piece:
    return Piece(length, Ref("s", name), lo)


def I(name: str, lo: int = 0, length: int = 1) -> Piece:
    return Piece(length, Ref("i", name), lo)


def mk_model(name, inputs, states, nodes, outputs=(), memories=()) -> Model:
    return Model(name, name, "0" * 8, "", "clk", [Signal(n, w, n) for n, w in inputs],
                 [(Signal(n, w, n), bus) for n, w, bus in outputs],
                 [StateVar(n, w, n, init, nxt, n, ()) for n, w, init, nxt in states],
                 list(memories), list(nodes))


def eval_node(op: str, width: int, args: list) -> int:
    """The value of one node over constant operands, read back through probes."""
    m = mk_model("c", [], [], [Node("w", width, op, args)])
    probes = {f"p{k}": (Ref("w", "w"), k) for k in range(width)}
    _, values = sim.state_probe_trace(m, [[]], probes)
    return sum(int(values[f"p{k}"][0]) << k for k in range(width))


# ---------------------------------------------------------------------------
# Cells semantics: the spot checks of `Cells.lean`, and more

VECTORS = [
    # (op, width, args, expected)
    ("add", 4, [False, 4, [C(15, 4)], [C(1, 4)]], 0),
    ("add", 8, [True, 8, [C(0xF, 4)], [C(1, 4)]], 0),                    # -1 + 1, sign-extended
    ("lt", 1, [True, 1, [C(0xF, 4)], [C(0, 4)]], 1),                     # -1 < 0
    ("lt", 1, [False, 1, [C(0xF, 4)], [C(0, 4)]], 0),
    ("sshr", 4, [True, 4, [C(0x8, 4)], [C(2, 2)]], 0xE),
    ("shr", 4, [True, 4, [C(0x8, 4)], [C(2, 2)]], 0x2),
    ("shift", 4, [False, True, 4, [C(0x1, 4)], [C(0xF, 4)]], 0x2),       # B = -1 shifts left
    ("shiftx", 2, [False, 2, [C(0b1011, 4)], [C(3, 2)]], 0b01),
    ("shl", 4, [False, 4, [C(1, 4)], [C(0xFFFF, 16)]], 0),
    ("pmux", 2, [2, [C(3, 2)], [C(0b0110, 4)], [C(0b00, 2)]], 3),
    ("pmux", 2, [2, [C(3, 2)], [C(0b0110, 4)], [C(0b10, 2)]], 1),
    ("bmux", 2, [2, [C(0b11100100, 8)], [C(2, 2)]], 0b10),
    ("reduceXor", 1, [1, [C(0b0111, 4)]], 1),
    ("not", 8, [True, 8, [C(0x5, 4)]], 0xFA),                            # ~(sign-extended 0101)
    ("neg", 4, [False, 4, [C(1, 4)]], 0xF),
    ("div", 4, [True, 4, [C(0x9, 4)], [C(2, 4)]], 0xD),                  # -7 / 2 = -3
    ("mod", 4, [True, 4, [C(0x9, 4)], [C(2, 4)]], 0xF),                  # -7 % 2 = -1
    ("divfloor", 4, [True, 4, [C(0x9, 4)], [C(2, 4)]], 0xC),             # floor(-7 / 2) = -4
    ("modfloor", 4, [True, 4, [C(0x9, 4)], [C(2, 4)]], 0x1),             # -7 mod 2 = 1
    ("div", 4, [False, 4, [C(0x9, 4)], [C(0, 4)]], 0),
    ("mod", 4, [False, 4, [C(0x9, 4)], [C(0, 4)]], 0x9),
    ("pow", 8, [False, False, 8, [C(3, 4)], [C(4, 3)]], 81),
    ("pow", 4, [True, True, 4, [C(0xF, 4)], [C(0x5, 3)]], 0xF),          # (-1) ** (-3) = -1
    ("pow", 4, [False, True, 4, [C(2, 4)], [C(0x7, 3)]], 0),             # 2 ** (-1) = 0
    ("pow", 4, [False, False, 4, [C(0, 4)], [C(0, 3)]], 1),
    ("pow", 2, [False, True, 2, [C(3, 2)], [C(3, 2)]], 0),               # unsigned 3 ** -1
    ("lut", 1, [1, 0b0110, [C(0b01, 2)]], 1),
    ("sop", 1, [1, 2, 1, 0b0110, [C(0b01, 2)]], 1),                      # a0 & !a1
    ("sop", 1, [1, 2, 1, 0b0110, [C(0b11, 2)]], 0),
    # beyond the spot checks
    ("div", 4, [True, 4, [C(0x7, 4)], [C(0xE, 4)]], 0xD),                # 7 / -2 = -3
    ("mod", 4, [True, 4, [C(0x7, 4)], [C(0xE, 4)]], 0x1),                # 7 % -2 = 1
    ("divfloor", 4, [True, 4, [C(0x7, 4)], [C(0xE, 4)]], 0xC),           # floor(7 / -2) = -4
    ("modfloor", 4, [True, 4, [C(0x7, 4)], [C(0xE, 4)]], 0xF),           # 7 mod -2 = -1
    ("divfloor", 4, [True, 4, [C(0x9, 4)], [C(0, 4)]], 0),
    ("modfloor", 4, [True, 4, [C(0x9, 4)], [C(0, 4)]], 0x9),             # A, masked
    ("mod", 6, [True, 6, [C(0x9, 4)], [C(0, 4)]], 0x39),                 # -7 at 6 bits
    ("div", 4, [True, 4, [C(0x8, 4)], [C(0xF, 4)]], 0x8),                # -8 / -1 = 8, wraps
    ("pow", 4, [True, True, 4, [C(0xF, 4)], [C(0x6, 3)]], 1),            # (-1) ** (-2) = 1
    ("pow", 4, [True, True, 4, [C(1, 4)], [C(0x4, 3)]], 1),              # 1 ** (-4) = 1
    ("pow", 4, [True, True, 4, [C(0, 4)], [C(0x7, 3)]], 0),              # 0 ** (-1): x-choice 0
    ("pow", 8, [True, False, 8, [C(0xE, 4)], [C(3, 2)]], 0xF8),          # (-2) ** 3 = -8
    ("pow", 4, [False, False, 4, [C(3, 2)], [C(0xFF, 8)]], 11),          # 3 ** 255 mod 16
    ("shift", 8, [True, True, 8, [C(0x9, 4)], [C(0xE, 4)]], 0xE4),       # sext(1001) << 2
    ("shift", 8, [True, False, 8, [C(0x9, 4)], [C(0x1, 4)]], 0x7C),      # sext(1001) >> 1, 0 in
    ("shiftx", 4, [True, 4, [C(0x3, 4)], [C(0xF, 4)]], 0x6),             # B = -1: shift left
    ("shiftx", 4, [True, 4, [C(0x3, 4)], [C(0x8, 4)]], 0x0),             # B = -8: all out
    ("shiftx", 4, [False, 4, [C(0xC, 4)], [C(0xF, 4)]], 0x0),            # unsigned 15: all out
    ("sshr", 4, [True, 4, [C(0x8, 4)], [C(0xFF, 8)]], 0xF),
    ("sshr", 6, [True, 6, [C(0x8, 4)], [C(1, 2)]], 0x3C),                # sext then >>> 1
    ("sshr", 4, [False, 4, [C(0x8, 4)], [C(1, 2)]], 0x4),
    ("shr", 2, [True, 2, [C(0x8, 4)], [C(2, 2)]], 0x2),                  # wide A, narrow Y
    ("sshl", 8, [True, 8, [C(0x9, 4)], [C(1, 2)]], 0xF2),
    ("demux", 8, [8, [C(0x3, 2)], [C(2, 2)]], 0x30),
    ("demux", 8, [8, [C(0x3, 2)], [C(3, 2)]], 0xC0),
    ("bmux", 2, [2, [C(0b11100100, 8)], [C(7, 3)]], 0),                  # past the end
    ("pmux", 2, [2, [C(3, 2)], [C(0b0110, 4)], [C(0b11, 2)]], 3),        # OR of both cases
    ("lut", 1, [1, 0b0110, [C(0b11, 2)]], 0),
    ("sop", 1, [1, 2, 2, 0b1001_0110, [C(0b10, 2)]], 1),                 # second term: !a0 & a1
    ("sop", 1, [1, 2, 2, 0b1001_0110, [C(0b00, 2)]], 0),
    ("sop", 1, [1, 1, 1, 0b11, [C(0, 1)]], 0),                           # a0 & !a0
    ("sop", 1, [1, 2, 0, 0, [C(0, 2)]], 0),                              # no terms
    ("reduceAnd", 1, [1, [C(0xF, 4)]], 1),
    ("reduceXnor", 2, [2, [C(0b0111, 4)]], 0),
    ("logicNot", 3, [3, [C(0, 4)]], 1),
    ("logicAnd", 1, [1, [C(2, 2)], [C(1, 3)]], 1),
    ("logicOr", 1, [1, [C(0, 2)], [C(0, 3)]], 0),
    ("eq", 1, [True, 1, [C(0xF, 4)], [C(0xFF, 8)]], 1),                  # -1 == -1 when signed
    ("eq", 1, [False, 1, [C(0xF, 4)], [C(0xFF, 8)]], 0),
    ("ge", 1, [True, 1, [C(0x7, 4)], [C(0x80, 8)]], 1),
    ("xnor", 4, [False, 4, [C(0b1010, 4)], [C(0b0110, 4)]], 0b0011),
    ("mul", 8, [True, 8, [C(0xF, 4)], [C(0xF, 4)]], 1),                  # -1 * -1
    ("sub", 6, [True, 6, [C(0x1, 4)], [C(0x2, 4)]], 0x3F),
    ("bwmux", 4, [[C(0b1100, 4)], [C(0b1010, 4)], [C(0b0110, 4)]], 0b1010),
    ("mux", 4, [[C(5, 4)], [C(9, 4)], [C(1, 1)]], 9),
    ("arst", 4, [False, [C(0, 1)], C(0xA, 4), [C(3, 4)]], 0xA),
    ("arst", 4, [True, [C(0, 1)], C(0xA, 4), [C(3, 4)]], 3),
]


@pytest.mark.parametrize("op, width, args, expected", VECTORS)
def test_cells_vectors(op, width, args, expected):
    assert eval_node(op, width, args) == expected


def test_can_simulate():
    m = mk_model("m", [("a", 2)], [], [Node("x", 2, "add", [False, 2, [I("a", 0, 2)], [C(1, 2)]])])
    assert sim.can_simulate(m)
    m2 = mk_model("m", [], [], [Node("x", 0, "cutIn", [])])
    assert not sim.can_simulate(m2)
    with pytest.raises(Unsupported):
        sim.state_probe_trace(m2, [[]])


def test_counter_trace_format():
    """Registers are reported before each step, MSB first, from their (masked) init."""
    m = mk_model("ctr", [("en", 1)], [("q", 3, 0x1E, "n"), ("z", 0, 0, "nz")],
                 [Node("inc", 3, "add", [False, 3, [S("q", 0, 3)], [C(1, 3)]]),
                  Node("n", 3, "mux", [[S("q", 0, 3)], [W("inc", 0, 3)], [I("en")]]),
                  Node("nz", 0, "bus", [[]])])
    rows, probes = sim.state_probe_trace(m, [[1], [0], [1], [3], []],
                                         {"b0": (Ref("w", "inc"), 0), "q2": (Ref("s", "q"), 2)})
    assert [r["q"] for r in rows] == ["110", "111", "111", "000", "001"]
    assert all(r["z"] == "" for r in rows)
    assert probes == {"b0": ["1", "0", "0", "1", "0"], "q2": ["1", "1", "1", "0", "0"]}


def test_memory_copy_on_write():
    """A read of the pre-write array placed after the write still sees old data,
    and the model's own `init` list is never changed."""
    mem = Memory("mem", "mem", 4, 4, 2, [1, 2, 3, 4], next="wr")
    m = mk_model("memt", [("a", 3), ("d", 4)], [("q", 4, 0, "rd_old"), ("p", 4, 0, "rd_new")], [
        Node("wr", 0, "memWrite", [Ref("s", "mem"), 2, [I("a", 0, 3)], [I("d", 0, 4)], [C(0xF, 4)]]),
        Node("rd_old", 4, "memRead", [Ref("s", "mem"), 2, [I("a", 0, 3)]]),
        Node("rd_new", 4, "memRead", [Ref("w", "wr"), 2, [I("a", 0, 3)]]),
    ], memories=[mem])
    rows, _ = sim.state_probe_trace(m, [[2, 9], [2, 7], [1, 5], [5, 6], [6, 1], [5, 0]])
    assert [int(r["q"], 2) for r in rows] == [0, 1, 9, 0, 4, 0]
    assert [int(r["p"], 2) for r in rows] == [0, 9, 7, 0, 6, 0]
    assert mem.init == [1, 2, 3, 4]


def test_input_row_handling():
    """Inputs are masked to their width; missing values are 0 (as the Lean driver reads them)."""
    m = mk_model("io", [("a", 3), ("b", 2)], [("q", 5, 0, "n")],
                 [Node("n", 5, "bus", [[I("a", 0, 3), I("b", 0, 2)]])])
    rows, _ = sim.state_probe_trace(m, [[0xF, 0x7], [5], [], [1, 1, 99]])
    assert [r["q"] for r in rows] == ["00000", "11111", "00101", "00000"]


# ---------------------------------------------------------------------------
# Random models against the cutpoint evaluator (an independent implementation)

_EVAL_OPS = ["not", "pos", "neg", "and", "or", "xor", "xnor", "add", "sub", "mul", "lt", "le",
             "gt", "ge", "eq", "ne", "reduceAnd", "reduceOr", "reduceBool", "reduceXor",
             "reduceXnor", "logicNot", "logicAnd", "logicOr", "shl", "sshl", "shr", "sshr",
             "shift", "shiftx", "mux", "bwmux", "pmux", "bmux", "demux", "lut", "sop"]


def _random_node(rng: random.Random, name: str, pool: list[tuple[Ref, int]], op: str) -> Node:
    def bus(width=None):
        ref, w = rng.choice(pool)
        if width is None:
            width = rng.randint(1, w)
        if width <= w and rng.random() < 0.8:
            lo = rng.randint(0, w - width)
            return [Piece(width, ref, lo)]
        return [Piece(min(width, w), ref, 0)] + ([C(rng.getrandbits(width - w), width - w)]
                                                  if width > w else [])
    s, y = rng.random() < 0.5, rng.randint(1, 9)
    if op in ("not", "pos", "neg"):
        return Node(name, y, op, [s, y, bus()])
    if op in ("reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor", "logicNot"):
        return Node(name, y, op, [y, bus()])
    if op in ("logicAnd", "logicOr"):
        return Node(name, y, op, [y, bus(), bus()])
    if op in ("shift",):
        return Node(name, y, op, [s, rng.random() < 0.5, y, bus(), bus()])
    if op == "shiftx":
        return Node(name, y, op, [rng.random() < 0.5, y, bus(), bus()])
    if op == "mux":
        return Node(name, y, op, [bus(y), bus(y), bus(1)])
    if op == "bwmux":
        return Node(name, y, op, [bus(y), bus(y), bus(y)])
    if op == "pmux":
        n = rng.randint(1, 3)
        return Node(name, y, op, [y, bus(y), bus(n * y), bus(n)])
    if op == "bmux":
        n = rng.randint(1, 2)
        return Node(name, y, op, [y, bus(y << n), bus(n)])
    if op == "demux":
        n = rng.randint(1, 2)
        a = bus()
        width = sum(p.length for p in a) << n
        return Node(name, width, op, [width, a, bus(n)])
    if op == "lut":
        n = rng.randint(1, 3)
        return Node(name, 1, op, [1, rng.getrandbits(1 << n), bus(n)])
    if op == "sop":
        width, depth = rng.randint(1, 3), rng.randint(0, 3)
        return Node(name, 1, op, [1, width, depth, rng.getrandbits(2 * width * depth + 1), bus(width)])
    return Node(name, y, op, [s, y, bus(), bus()])


def test_random_models_match_cutpoint_evaluator():
    rng = random.Random(5)
    for trial in range(40):
        inputs = [(f"in{k}", rng.randint(1, 8)) for k in range(3)]
        regs = [(f"r{k}", rng.randint(1, 8)) for k in range(3)]
        pool = [(Ref("i", n), w) for n, w in inputs] + [(Ref("s", n), w) for n, w in regs]
        nodes = []
        for k in range(30):
            node = _random_node(rng, f"n{k}", pool, rng.choice(_EVAL_OPS))
            nodes.append(node)
            pool.append((Ref("w", node.name), node.width))
        states = []
        for k, (n, w) in enumerate(regs):
            src_ref, src_w = rng.choice(pool[len(inputs):])
            nxt = Node(f"nx{k}", w, "bus", [[Piece(min(w, src_w), src_ref, 0)]
                                            + ([C(0, w - src_w)] if w > src_w else [])])
            nodes.append(nxt)
            states.append((n, w, rng.getrandbits(w), nxt.name))
        m = mk_model(f"r{trial}", inputs, states, nodes)
        rows = [[rng.getrandbits(w) for _, w in inputs] for _ in range(60)]
        probes = {f"p_{n.name}_{b}": (Ref("w", n.name), b)
                  for n in nodes for b in range(n.width)}
        st, pv = sim.state_probe_trace(m, rows, probes)
        ev = cutpoints.ModelEval(m, st, rows, max_cycles=1000)
        for n in nodes:
            words = ev.words(n.name)
            assert words is not None, n
            for b in range(n.width):
                got = "".join(pv[f"p_{n.name}_{b}"])
                want = "".join(str((x >> b) & 1) for x in words)
                assert got == want, (trial, n, b)


# ---------------------------------------------------------------------------
# Against the Lean model


def _registerize(model: Model) -> Model:
    """The model with every input registered first and every output registered
    after: each combinational node is then a function of the state alone (so
    any of its bits can be probed), and every output shows in the state trace."""
    def sub(arg):
        if isinstance(arg, Piece):
            return replace(arg, ref=sub(arg.ref)) if arg.ref is not None else arg
        if isinstance(arg, list):
            return [sub(a) for a in arg]
        if isinstance(arg, Ref) and arg.space == "i":
            return Ref("s", f"rg_{arg.name}")
        return arg
    nodes = [Node(n.name, n.width, n.op, [sub(a) for a in n.args], n.origin, n.ty)
             for n in model.nodes]
    states = [replace(v) for v in model.states]
    for sig in model.inputs:
        nodes.append(Node(f"nrg_{sig.name}", sig.width, "bus", [[I(sig.name, 0, sig.width)]]))
        states.append(StateVar(f"rg_{sig.name}", sig.width, sig.origin, 0, f"nrg_{sig.name}"))
    outputs = []
    for sig, bus in model.outputs:
        bus = sub(bus)
        nodes.append(Node(f"nqo_{sig.name}", sig.width, "bus", [bus]))
        states.append(StateVar(f"qo_{sig.name}", sig.width, sig.origin, 0, f"nqo_{sig.name}"))
        outputs.append((sig, bus))
    return Model(model.name + "Reg", model.top, model.digest, model.script, model.clock or "clk",
                 list(model.inputs), outputs, states, list(model.memories), nodes,
                 negedge=model.negedge)


def _state_only(model: Model, name: str) -> bool:
    return not any(p.ref is not None and p.ref.space == "i"
                   for n in model.cone([name]) for a in n.args if isinstance(a, list) for p in a)


def _probes(model: Model, limit: int = 48) -> dict[str, tuple[Ref, int]]:
    """Up to `limit` probes on state-only nodes: bit 0 and the top bit, spread over the model."""
    cands = [n for n in model.nodes if n.width > 0 and n.op not in ("bus",) and _state_only(model, n.name)]
    step = max(1, len(cands) // max(1, limit // 2))
    out = {}
    for k, n in enumerate(cands[::step]):
        for b in sorted({0, n.width - 1}):
            out[f"pr{k}_{b}"] = (Ref("w", n.name), b)
    return out


def _compare(model: Model, rows, probes, tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setenv("ASICLIB_LEAN_TRACE", "1")
    work = tmp_path / "lean"
    work.mkdir(parents=True, exist_ok=True)
    lean_rows, lean_probes = difftest.state_probe_trace(model, rows, work, probes)
    py_rows, py_probes = sim.state_probe_trace(model, rows, probes)
    assert len(lean_rows) == len(rows)
    for c, (lr, pr) in enumerate(zip(lean_rows, py_rows)):
        assert lr == pr, f"cycle {c}: Lean {lr} vs sim {pr}"
    assert list(py_probes) == list(lean_probes)
    for name in probes:
        assert py_probes[name] == lean_probes[name], name


def _design(tmp_path: Path, top: str, text: str, **kw) -> config.Design:
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(src)], [])
    for k, v in kw.items():
        setattr(design, k, v)
    return design


def _load(which: str, tmp_path: Path) -> tuple[config.Design, Model]:
    from asiclib.yosys import elaborate
    from test_difftest import CELLS_V, NEG_V, SEQ_V
    if which in ("uart_tx", "rr_arbiter"):
        design = config.load(REPO / "examples" / which / "design.toml")
    else:
        text, kw = {"cells": (CELLS_V, {}),
                    "seq": (SEQ_V, {"reset": "rst", "reset_active_low": False}),
                    "neg": (NEG_V, {"reset": "arst", "reset_active_low": False})}[which]
        design = _design(tmp_path, which, text, **kw)
    return design, ir.build(elaborate(design, tmp_path / "yosys"), design)


@needs_lean
@pytest.mark.parametrize("which", ["cells", "seq", "neg", "uart_tx", "rr_arbiter"])
def test_designs_match_lean(tmp_path, monkeypatch, which):
    design, model = _load(which, tmp_path)
    assert sim.can_simulate(model)
    if which == "cells":   # combinational: register it so the trace shows every output
        model = _registerize(model)
    rows = difftest.stimulus(model, 400, 11, design.reset, design.reset_active_low)
    _compare(model, rows, _probes(model), tmp_path, monkeypatch)


@needs_lean
@pytest.mark.parametrize("which", ["seq", "neg", "uart_tx", "rr_arbiter"])
def test_designs_registered_match_lean(tmp_path, monkeypatch, which):
    """Memories and resets with registered inputs: every node probeable (an
    asynchronous reset's cone reads an input, so the plain designs have few probes)."""
    design, model = _load(which, tmp_path)
    model = _registerize(model)
    rows = difftest.stimulus(model, 300, 12)
    _compare(model, rows, _probes(model, 80), tmp_path, monkeypatch)


def _ops_model() -> Model:
    """Every arithmetic, shift and selection cell at mixed widths and signedness,
    fed from registers (see `_registerize`)."""
    ins = [("a", 5), ("b", 3), ("c", 4), ("d", 8), ("e", 2), ("s", 1)]
    A, B, Cc, D, E = (I(n, 0, w) for n, w in ins[:5])
    Sel = I("s", 0, 1)
    nodes: list[Node] = []

    def add(op, y, args):
        nodes.append(Node(f"x{len(nodes)}", y, op, args))

    for op in ("div", "mod", "divfloor", "modfloor"):
        for sgn in (False, True):
            add(op, 5, [sgn, 5, [A], [B]])
            add(op, 3, [sgn, 3, [Cc], [Cc]])                  # x / x, and 0 / 0
            add(op, 9, [sgn, 9, [D], [E]])                    # wide y, frequent zeros
            add(op, 2, [sgn, 2, [B], [A]])                    # narrow y
    for sa in (False, True):
        for sb in (False, True):
            add("pow", 6, [sa, sb, 6, [E], [B]])              # small bases (incl. -1, 0, 1)
            add("pow", 4, [sa, sb, 4, [A], [E]])
            add("pow", 9, [sa, sb, 9, [Cc], [E]])
            add("pow", 1, [sa, sb, 1, [B], [Cc]])
    for sa in (False, True):
        for sb in (False, True):
            add("shift", 6, [sa, sb, 6, [A], [B]])
            add("shift", 3, [sa, sb, 3, [D], [Cc]])
            add("shift", 9, [sa, sb, 9, [Cc], [E]])
        add("shiftx", 4, [sa, 4, [D], [B]])
        add("shiftx", 7, [sa, 7, [A], [Cc]])
        add("shiftx", 2, [sa, 2, [Cc], [A]])
        for op in ("shl", "sshl", "shr", "sshr"):
            add(op, 7, [sa, 7, [A], [B]])
            add(op, 3, [sa, 3, [D], [E]])
            add(op, 6, [sa, 6, [Cc], [D]])                    # shift amounts past the width
    add("lut", 1, [1, 0b1001_0110_1110_0001, [Cc]])
    add("lut", 3, [3, 0x5A, [B]])
    add("lut", 1, [1, 0b0110, [B]])                            # table shorter than the index range
    add("sop", 1, [1, 3, 2, 0b10_00_01_11_01_10, [B]])
    add("sop", 2, [2, 4, 3, rng_table(4, 3), [Cc]])
    add("sop", 1, [1, 5, 1, 0b01_00_10_00_01, [A]])
    add("bmux", 2, [2, [D], [E]])
    add("bmux", 3, [3, [D, A], [E]])
    add("bmux", 4, [4, [D], [I("s", 0, 1)]])
    add("demux", 20, [20, [A], [E]])
    add("demux", 6, [6, [B], [Sel]])
    add("pmux", 3, [3, [B], [D, Piece(4, Ref("i", "c"), 0)], [Cc]])
    add("pmux", 4, [4, [Cc], [D], [E]])
    add("bwmux", 5, [[A], [Piece(5, Ref("i", "d"), 2)], [Piece(5, Ref("i", "d"), 3)]])
    add("mux", 8, [[D], [A, B], [Sel]])
    for op in ("lt", "le", "gt", "ge", "eq", "ne"):
        add(op, 1, [True, 1, [A], [B]])
        add(op, 2, [False, 2, [D], [Cc]])
    add("neg", 7, [True, 7, [B]])
    add("not", 3, [False, 3, [D]])
    add("mul", 10, [True, 10, [A], [Cc]])
    add("sub", 9, [True, 9, [B], [D]])
    add("reduceXnor", 1, [1, [D]])
    add("reduceAnd", 2, [2, [E]])
    add("logicAnd", 1, [1, [A], [E]])
    q = [(f"q_{n.name}", n.width, [Piece(n.width, Ref("w", n.name), 0)]) for n in nodes]
    return mk_model("OpsAll", ins, [], nodes, outputs=q)


def rng_table(width: int, depth: int) -> int:
    return random.Random(width * 31 + depth).getrandbits(2 * width * depth)


@needs_lean
def test_every_op_matches_lean(tmp_path, monkeypatch):
    model = _registerize(_ops_model())
    assert sim.can_simulate(model)
    rng = random.Random(3)
    rows = [[rng.getrandbits(w) for w in (5, 3, 4, 8, 2, 1)] for _ in range(300)]
    # corners: zeros, all ones, sign bits
    rows[:6] = [[0] * 6, [31, 7, 15, 255, 3, 1], [16, 4, 8, 128, 2, 1], [1, 1, 1, 1, 1, 0],
                [16, 7, 0, 0, 3, 1], [15, 3, 7, 127, 1, 0]]
    probes = {f"p_{n.name}_{b}": (Ref("w", n.name), b)
              for n in model.nodes if n.name.startswith("x") for b in sorted({0, n.width - 1})}
    _compare(model, rows, probes, tmp_path, monkeypatch)
