"""Cutpoint discovery (M5): the Python IR evaluator, `propose_cutpoints`,
`compute_cone_reg_support` and the Lean cutpoint section.

The evaluator is checked three ways: against the spot checks written under
`lean/ASIClib/Cells.lean`, against a per-cycle reference on random 1-bit
circuits, and (with Yosys and Lean) against the Lean model's own value trace on
an RTL design and its synthesised gate netlist.
"""

from __future__ import annotations

from pathlib import Path
import random

import pytest

from asiclib import config, cutpoints, difftest, netlist_eq, tools
from asiclib.cuts import Generated, bundle
from asiclib.cutpoints import (Cutpoint, ModelEval, WordCutpointGroup, compute_cone_reg_support,
                               emit_cutpoint_section, eval_model_traces, propose_cutpoints,
                               sample_indices)
from asiclib import emit_lean
from asiclib.ir import Model, Node, Piece, Ref, Signal, StateVar
from asiclib.netlist_eq import FlopMatch, Traces

REPO = Path(__file__).resolve().parents[2]
LIB = REPO / "examples" / "lib" / "demo.lib"
needs_tools = pytest.mark.skipif(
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


def model(name, inputs, states, nodes, outputs=()) -> Model:
    return Model(name, name, "0" * 8, "", "clk", [Signal(n, w, n) for n, w in inputs],
                 [(Signal(n, w, n), bus) for n, w, bus in outputs],
                 [StateVar(n, w, n, 0, nxt, n, ()) for n, w, nxt in states], [], list(nodes))


def const_node(op: str, width: int, args: list) -> Node:
    return Node("w", width, op, args)


def run_const(node: Node) -> int | None:
    m = model("c", [], [], [node])
    got = ModelEval(m, [{}], [[]]).words("w")
    return None if got is None else got[0]


# ---------------------------------------------------------------------------
# Cells semantics: the spot checks of `Cells.lean`, and more

VECTORS = [
    # (op, width, args, expected)
    ("add", 8, [True, 8, [C(0xF, 4)], [C(1, 4)]], 0),                    # -1 + 1, sign-extended
    ("add", 4, [False, 4, [C(15, 4)], [C(1, 4)]], 0),
    ("sub", 4, [False, 4, [C(1, 4)], [C(2, 4)]], 0xF),
    ("mul", 8, [False, 8, [C(15, 4)], [C(15, 4)]], 225),
    ("lt", 1, [True, 1, [C(0xF, 4)], [C(0, 4)]], 1),                     # -1 < 0
    ("lt", 1, [False, 1, [C(0xF, 4)], [C(0, 4)]], 0),
    ("le", 1, [True, 1, [C(0x8, 4)], [C(0x7, 4)]], 1),
    ("ge", 1, [False, 1, [C(7, 4)], [C(7, 4)]], 1),
    ("gt", 1, [True, 1, [C(7, 4)], [C(0x8, 4)]], 1),
    ("eq", 1, [True, 1, [C(0xF, 4)], [C(0xFF, 8)]], 1),                  # -1 == -1 after extension
    ("eq", 1, [False, 1, [C(0xF, 4)], [C(0xFF, 8)]], 0),
    ("ne", 1, [False, 1, [C(3, 4)], [C(4, 4)]], 1),
    ("sshr", 4, [True, 4, [C(0x8, 4)], [C(2, 2)]], 0xE),
    ("sshr", 4, [False, 4, [C(0x8, 4)], [C(2, 2)]], 0x2),
    ("shr", 4, [True, 4, [C(0x8, 4)], [C(2, 2)]], 0x2),
    ("shift", 4, [False, True, 4, [C(0x1, 4)], [C(0xF, 4)]], 0x2),        # B = -1 shifts left
    ("shift", 4, [False, False, 4, [C(0x8, 4)], [C(3, 4)]], 0x1),
    ("shiftx", 2, [False, 2, [C(0b1011, 4)], [C(3, 2)]], 0b01),
    ("shiftx", 4, [True, 4, [C(0b0011, 4)], [C(0xF, 4)]], 0b0110),
    ("shl", 4, [False, 4, [C(1, 4)], [C(0xFFFF, 16)]], 0),
    ("shl", 4, [False, 4, [C(1, 4)], [C(3, 4)]], 8),
    ("pmux", 2, [2, [C(3, 2)], [C(0b0110, 4)], [C(0b00, 2)]], 3),
    ("pmux", 2, [2, [C(3, 2)], [C(0b0110, 4)], [C(0b10, 2)]], 1),
    ("pmux", 2, [2, [C(3, 2)], [C(0b0110, 4)], [C(0b11, 2)]], 3),         # several set: their OR
    ("bmux", 2, [2, [C(0b11100100, 8)], [C(2, 2)]], 0b10),
    ("demux", 4, [4, [C(0b11, 2)], [C(1, 1)]], 0b1100),
    ("reduceXor", 1, [1, [C(0b0111, 4)]], 1),
    ("reduceXnor", 1, [1, [C(0b0111, 4)]], 0),
    ("reduceAnd", 1, [1, [C(0xF, 4)]], 1),
    ("reduceOr", 1, [1, [C(0, 4)]], 0),
    ("reduceBool", 1, [1, [C(2, 4)]], 1),
    ("logicNot", 1, [1, [C(0, 4)]], 1),
    ("logicAnd", 1, [1, [C(2, 4)], [C(0, 4)]], 0),
    ("logicOr", 1, [1, [C(2, 4)], [C(0, 4)]], 1),
    ("not", 8, [True, 8, [C(0x5, 4)]], 0xFA),                             # ~(sign-extended 0101)
    ("not", 8, [False, 8, [C(0x5, 4)]], 0xFA),
    ("neg", 4, [False, 4, [C(1, 4)]], 0xF),
    ("pos", 8, [True, 8, [C(0x9, 4)]], 0xF9),
    ("and", 4, [False, 4, [C(0b1100, 4)], [C(0b1010, 4)]], 0b1000),
    ("xnor", 4, [False, 4, [C(0b1100, 4)], [C(0b1010, 4)]], 0b1001),
    ("mux", 4, [[C(3, 4)], [C(9, 4)], [C(1, 1)]], 9),
    ("mux", 4, [[C(3, 4)], [C(9, 4)], [C(0, 1)]], 3),
    ("bwmux", 4, [[C(0b0011, 4)], [C(0b1100, 4)], [C(0b0110, 4)]], 0b0101),
    ("arst", 4, [True, [C(1, 1)], C(5, 4), [C(9, 4)]], 5),
    ("arst", 4, [True, [C(0, 1)], C(5, 4), [C(9, 4)]], 9),
    ("arst", 4, [False, [C(0, 1)], C(5, 4), [C(9, 4)]], 5),
    ("lut", 1, [1, 0b0110, [C(0b01, 2)]], 1),
    ("sop", 1, [1, 2, 1, 0b0110, [C(0b01, 2)]], 1),                       # a0 & !a1
    ("sop", 1, [1, 2, 1, 0b0110, [C(0b11, 2)]], 0),
    ("bus", 4, [[C(0b01, 2), C(0b11, 2)]], 0b1101),
]


@pytest.mark.parametrize("op, width, args, expected", VECTORS,
                         ids=[f"{v[0]}-{k}" for k, v in enumerate(VECTORS)])
def test_cells_vectors(op, width, args, expected):
    assert run_const(const_node(op, width, args)) == expected


@pytest.mark.parametrize("op, args", [
    ("div", [False, 4, [C(9, 4)], [C(2, 4)]]),
    ("mod", [False, 4, [C(9, 4)], [C(2, 4)]]),
    ("divfloor", [False, 4, [C(9, 4)], [C(2, 4)]]),
    ("modfloor", [False, 4, [C(9, 4)], [C(2, 4)]]),
    ("pow", [False, False, 4, [C(3, 4)], [C(2, 3)]]),
    ("cutIn", [[C(1, 1)]]),
])
def test_unsupported_ops_have_no_value(op, args):
    assert run_const(const_node(op, 4, args)) is None


def test_skipped_operand_skips_the_reader():
    nodes = [Node("d", 4, "div", [False, 4, [C(9, 4)], [C(2, 4)]]),
             Node("r", 4, "not", [False, 4, [W("d", 0, 4)]]),
             Node("ok", 4, "not", [False, 4, [C(1, 4)]])]
    ev = ModelEval(model("m", [], [], nodes), [{}], [[]])
    assert ev.words("d") is None and ev.words("r") is None and ev.words("ok") == [0xE]
    sigs, mask = eval_model_traces(model("m", [], [], nodes), [{}], [[]])
    assert mask == 1 and sorted(sigs) == [("ok", b) for b in range(4)]


# ---------------------------------------------------------------------------
# Sampling, signatures, and the bit-parallel path


def test_sample_indices_even_and_bounded():
    assert sample_indices(10, 3, 128) == list(range(3, 10))
    assert sample_indices(100, 4, 8) == [4 + (c * 96) // 8 for c in range(8)]
    assert sample_indices(5, 5, 8) == [] and sample_indices(3, 0, 0) == []
    idx = sample_indices(1000, 7, 128)
    assert len(idx) == 128 and idx[0] == 7 and idx[-1] < 1000 and idx == sorted(set(idx))


def test_signatures_follow_the_sampled_cycles():
    m = model("m", [], [("r", 4, None)], [Node("n", 4, "not", [False, 4, [S("r", 0, 4)]])])
    rows = [{"r": format(c % 16, "04b")} for c in range(20)]
    sigs, mask = eval_model_traces(m, rows, [[] for _ in rows], skip=3, max_cycles=5)
    idx = sample_indices(20, 3, 5)
    assert mask == 0b11111
    for b in range(4):
        want = sum((((~(idx[c] % 16)) >> b) & 1) << c for c in range(5))
        assert sigs[("n", b)] == want
    sigs, mask = eval_model_traces(m, rows, [[] for _ in rows], skip=3)    # every cycle from 3
    assert mask == (1 << 17) - 1 and sigs[("n", 0)] == sum(((~((c + 3) % 16)) & 1) << c for c in range(17))


ONE_BIT = {  # op -> (argument count, function of 0/1 arguments)
    "not": (1, lambda a: 1 - a), "pos": (1, lambda a: a),
    "reduceAnd": (1, lambda a: a), "reduceOr": (1, lambda a: a), "reduceBool": (1, lambda a: a),
    "reduceXor": (1, lambda a: a), "reduceXnor": (1, lambda a: 1 - a), "logicNot": (1, lambda a: 1 - a),
    "and": (2, lambda a, b: a & b), "or": (2, lambda a, b: a | b), "xor": (2, lambda a, b: a ^ b),
    "xnor": (2, lambda a, b: 1 - (a ^ b)), "eq": (2, lambda a, b: int(a == b)),
    "ne": (2, lambda a, b: int(a != b)), "logicAnd": (2, lambda a, b: a & b),
    "logicOr": (2, lambda a, b: a | b),
    "mux": (3, lambda a, b, s: b if s else a), "bwmux": (3, lambda a, b, s: b if s else a),
    "arst": (3, None),
}


def _one_bit_node(rng: random.Random, name: str, sources: list[str], pol: bool) -> tuple[Node, object]:
    op = rng.choice(sorted(ONE_BIT))
    count, fn = ONE_BIT[op]
    refs = [rng.choice(sources) for _ in range(count)]
    buses = [[Piece(1, Ref("w" if r.startswith("n") else "s", r), 0)] for r in refs]
    if op in ("not", "pos"):
        args = [False, 1, buses[0]]
    elif op in ("reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor", "logicNot"):
        args = [1, buses[0]]
    elif op in ("logicAnd", "logicOr"):
        args = [1, *buses]
    elif op == "arst":
        args = [pol, buses[0], Piece(1, None, 0, 1), buses[2]]
        fn = lambda r, _v, x: 1 if r == int(pol) else x
        return Node(name, 1, op, args), (refs, fn)
    elif op in ("mux", "bwmux"):
        args = buses
    else:
        args = [False, 1, *buses]
    return Node(name, 1, op, args), (refs, fn)


@pytest.mark.parametrize("seed", range(4))
def test_bit_parallel_matches_per_cycle_reference(seed):
    rng = random.Random(seed)
    regs = ["r0", "r1", "r2", "r3"]
    nodes, ref, names = [], {}, list(regs)
    for k in range(60):
        node, (refs, fn) = _one_bit_node(rng, f"n{k}", names, rng.random() < 0.5)
        if node.op == "arst":
            refs = [refs[0], refs[0], refs[2]]   # (rst, rv, held); the reset value is constant 1
            fn2 = fn
            fn = lambda r, _v, x, fn2=fn2: fn2(r, 1, x)
        nodes.append(node)
        ref[node.name] = (refs, fn)
        names.append(node.name)
    m = model("rand", [], [(r, 1, None) for r in regs], nodes)
    cycles = 70
    rows = [{r: str(rng.getrandbits(1)) for r in regs} for _ in range(cycles)]
    sigs, mask = eval_model_traces(m, rows, [[] for _ in rows], skip=2, max_cycles=40)
    idx = sample_indices(cycles, 2, 40)
    assert mask == (1 << 40) - 1
    for c, i in enumerate(idx):
        vals = {r: int(rows[i][r]) for r in regs}
        for node in nodes:
            refs, fn = ref[node.name]
            vals[node.name] = fn(*[vals[r] for r in refs]) if node.op != "arst" else \
                fn(vals[refs[0]], 1, vals[refs[2]])
            assert (sigs[(node.name, 0)] >> c) & 1 == vals[node.name], (node.name, node.op, c)


# ---------------------------------------------------------------------------
# A small RTL / gate pair: a 4-bit adder stage feeding a comparator and a mux


def rtl_dp() -> Model:
    nodes = [
        Node("n_ra", 4, "bus", [[I("a", 0, 4)]]),
        Node("n_rb", 4, "bus", [[I("b", 0, 4)]]),
        Node("sum", 4, "add", [False, 4, [S("ra", 0, 4)], [S("rb", 0, 4)]]),
        Node("cmp", 1, "ge", [False, 1, [W("sum", 0, 4)], [C(5, 4)]]),
        Node("n_q", 1, "and", [False, 1, [W("cmp")], [I("en")]]),
        Node("ymux", 4, "mux", [[S("ra", 0, 4)], [S("rb", 0, 4)], [W("cmp")]]),
    ]
    return model("dp", [("a", 4), ("b", 4), ("en", 1)],
                 [("ra", 4, "n_ra"), ("rb", 4, "n_rb"), ("q", 1, "n_q")], nodes,
                 [("y", 4, [W("ymux", 0, 4)])])


def gate_dp() -> Model:
    nodes = []

    def add(name, op, *buses, sign=False):
        args = [sign, 1, *buses] if op in ("and", "or", "xor", "xnor") else \
            ([False, 1, *buses] if op == "not" else list(buses))
        nodes.append(Node(name, 1, op, args))

    for k in range(4):
        nodes.append(Node(f"nra{k}", 1, "bus", [[I("a", k)]]))
        nodes.append(Node(f"nrb{k}", 1, "bus", [[I("b", k)]]))
    ra = [[S(f"ra{k}")] for k in range(4)]
    rb = [[S(f"rb{k}")] for k in range(4)]
    add("s0", "xor", ra[0], rb[0])                      # sum bit 0 (a shallow net)
    add("c0", "and", ra[0], rb[0])
    carry = [[W("c0")]]
    for k in (1, 2, 3):                                 # sum bits 1..3 stored inverted
        add(f"t{k}", "xor", ra[k], rb[k])
        add(f"n{k}", "xnor", [W(f"t{k}")], carry[-1])
        if k < 3:
            add(f"g{k}", "and", ra[k], rb[k])
            add(f"h{k}", "and", [W(f"t{k}")], carry[-1])
            add(f"c{k}", "or", [W(f"g{k}")], [W(f"h{k}")])
            carry.append([W(f"c{k}")])
    add("ns0", "not", [W("s0")])                        # cmp = s >= 5 = s3 | (s2 & (s1 | s0))
    add("a1", "and", [W("n1")], [W("ns0")])
    add("o12", "or", [W("n2")], [W("a1")])
    add("a3", "and", [W("n3")], [W("o12")])
    add("gt_g", "not", [W("a3")])
    add("nz", "not", ra[0])
    add("zero", "and", ra[0], [W("nz")])                # constant 0
    add("nq", "and", [W("gt_g")], [I("en")])
    add("nqz", "or", [W("nq")], [W("zero")])
    for k in range(4):
        nodes.append(Node(f"y{k}", 1, "mux", [ra[k], rb[k], [W("gt_g")]]))
    states = [(f"ra{k}", 1, f"nra{k}") for k in range(4)] + [(f"rb{k}", 1, f"nrb{k}") for k in range(4)]
    return model("dp", [("a", 4), ("b", 4), ("en", 1)], states + [("q", 1, "nqz")], nodes,
                 [("y", 4, [W(f"y{k}") for k in range(4)])])


def dp_matches() -> list[FlopMatch]:
    out = [FlopMatch(f"ra{k}", f"ra{k}", "ra", k, False, "") for k in range(4)]
    out += [FlopMatch(f"rb{k}", f"rb{k}", "rb", k, False, "") for k in range(4)]
    return out + [FlopMatch("q", "q", "q", 0, False, "")]


def simulate(m: Model, rows: list[list[int]]) -> list[dict[str, str]]:
    """The register trace of `m` under `rows` (the evaluator, one cycle at a time)."""
    state = {v.name: "0" * v.width for v in m.states}
    out = []
    for row in rows:
        out.append(dict(state))
        ev = ModelEval(m, [state], [row])
        state = {v.name: format(ev.words(v.next)[0], f"0{v.width}b") for v in m.states}
    return out


@pytest.fixture(scope="module")
def dp():
    rtl, gate = rtl_dp(), gate_dp()
    rng = random.Random(7)
    rows = [[rng.getrandbits(4), rng.getrandbits(4), rng.getrandbits(1)] for _ in range(90)]
    tra = Traces(simulate(rtl, rows), simulate(gate, rows), rows=rows, skip=3)
    # the two models agree: the same output and the same flop values every cycle
    for r, g in zip(tra.rt, tra.gt):
        assert g["q"] == r["q"] and all(g[f"ra{k}"] == r["ra"][3 - k] for k in range(4))
    return rtl, gate, dp_matches(), tra


LOOSE = dict(min_nodes=10, min_gate_cone=1, min_parent_cone=5)


def test_propose_finds_normal_inverted_and_word_cutpoints(dp):
    rtl, gate, matches, tra = dp
    cps, groups, per_cone = propose_cutpoints(rtl, gate, matches, tra, **LOOSE)
    by_gate = {cp.gate_node: cp for cp in cps}
    for name in ("s0", "n1", "n2", "n3", "gt_g", "y0", "y1", "y2", "y3"):
        assert name in by_gate, (name, sorted(by_gate))
    assert [by_gate[n].inverted for n in ("s0", "n1", "n2", "n3", "gt_g", "y0")] == \
        [False, True, True, True, False, False]
    assert (by_gate["n2"].rtl_node, by_gate["n2"].rtl_bit, by_gate["n2"].rtl_width) == ("sum", 2, 4)
    assert (by_gate["gt_g"].rtl_node, by_gate["gt_g"].rtl_width) == ("cmp", 1)
    assert all(cp.rtl_node != "cmp" or cp.gate_node == "gt_g" for cp in cps)   # one cutpoint per RTL bit
    # constants, flop next roots, and nets with no RTL counterpart are not cutpoints
    for name in ("zero", "nqz", "nra0", "t1", "c0", "o12", "ns0", "a3"):
        assert name not in by_gate
    assert "nq" in by_gate and by_gate["nq"].rtl_node == "n_q"
    # strictly the gate's dependency order, and the index is the position
    order = {n.name: k for k, n in enumerate(gate.nodes)}
    assert [cp.index for cp in cps] == list(range(len(cps)))
    assert [order[cp.gate_node] for cp in cps] == sorted(order[cp.gate_node] for cp in cps)
    assert all(cp.gate_cone_size >= 1 and cp.rtl_cone_size >= 1 for cp in cps)
    assert by_gate["gt_g"].rtl_cone_size > by_gate["s0"].rtl_cone_size


def test_propose_word_groups(dp):
    rtl, gate, matches, tra = dp
    cps, groups, _ = propose_cutpoints(rtl, gate, matches, tra, **LOOSE)
    names = {g.rtl_node: g for g in groups}
    assert set(names) == {"sum", "ymux"}
    sg = names["sum"]
    assert sg.rtl_width == 4
    assert [cps[k].gate_node for k in sg.bit_cutpoints] == ["s0", "n1", "n2", "n3"]
    assert [cps[k].rtl_bit for k in sg.bit_cutpoints] == [0, 1, 2, 3]
    assert [cps[k].gate_node for k in names["ymux"].bit_cutpoints] == ["y0", "y1", "y2", "y3"]


def test_propose_deps_and_target_cones(dp):
    rtl, gate, matches, tra = dp
    cps, _, per_cone = propose_cutpoints(rtl, gate, matches, tra, **LOOSE)
    by_gate = {cp.gate_node: cp for cp in cps}
    assert by_gate["gt_g"].deps == tuple(sorted(by_gate[n].index for n in ("s0", "n1", "n2", "n3")))
    assert by_gate["nq"].deps == (by_gate["gt_g"].index,)
    assert all(by_gate[f"y{k}"].deps == (by_gate["gt_g"].index,) for k in range(4))
    assert by_gate["n2"].deps == () and by_gate["s0"].deps == ()
    assert all(d < cp.index for cp in cps for d in cp.deps)
    # the step cone of q sees `gt_g` first; the output cone sees its own bits
    assert set(per_cone) == {"next.q", "out.y"}
    assert per_cone["next.q"] == [by_gate["nq"].index]
    assert per_cone["out.y"] == sorted(by_gate[f"y{k}"].index for k in range(4))


def test_propose_thresholds_and_caps(dp, monkeypatch):
    rtl, gate, matches, tra = dp
    # shallow nets are ignored: `s0` has one gate in its cone
    cps, groups, _ = propose_cutpoints(rtl, gate, matches, tra, min_nodes=10, min_gate_cone=3,
                                       min_parent_cone=5)
    got = {cp.gate_node for cp in cps}
    assert "s0" not in got and {"n1", "n2", "n3", "gt_g"} <= got
    assert "sum" not in {g.rtl_node for g in groups}          # bit 0 is missing
    # too small, or no trace, or too short a trace: nothing
    assert propose_cutpoints(rtl, gate, matches, tra, **{**LOOSE, "min_nodes": 10_000}) == ([], [], {})
    assert propose_cutpoints(rtl, gate, matches, tra, **{**LOOSE, "min_parent_cone": 10_000}) == ([], [], {})
    assert propose_cutpoints(rtl, gate, matches, Traces(tra.rt, tra.gt, rows=None, skip=3), **LOOSE) \
        == ([], [], {})
    short = Traces(tra.rt[:6], tra.gt[:6], rows=tra.rows[:6], skip=3)
    assert propose_cutpoints(rtl, gate, matches, short, **LOOSE) == ([], [], {})
    # a cap keeps the dependency order
    cps, _, per_cone = propose_cutpoints(rtl, gate, matches, tra, **LOOSE, max_cutpoints=3)
    order = {n.name: k for k, n in enumerate(gate.nodes)}
    assert len(cps) == 3 and [cp.index for cp in cps] == [0, 1, 2]
    assert [order[cp.gate_node] for cp in cps] == sorted(order[cp.gate_node] for cp in cps)
    assert all(d < cp.index for cp in cps for d in cp.deps)
    monkeypatch.setattr(cutpoints, "MAX_CUTPOINTS_PER_CONE", 2)
    _, _, per_cone = propose_cutpoints(rtl, gate, matches, tra, **LOOSE)
    assert len(per_cone["out.y"]) == 2


def test_propose_uses_trace_not_names(dp):
    """A gate net that is wrong on the trace is not proposed."""
    rtl, gate, matches, tra = dp
    bad = gate_dp()
    node = next(n for n in bad.nodes if n.name == "n2")
    node.op = "and"                                  # no longer the complement of sum bit 2
    rows = tra.rows
    tra2 = Traces(tra.rt, simulate(bad, rows), rows=rows, skip=3)
    cps, groups, _ = propose_cutpoints(rtl, bad, matches, tra2, **LOOSE)
    assert "n2" not in {cp.gate_node for cp in cps}
    assert "sum" not in {g.rtl_node for g in groups}


# ---------------------------------------------------------------------------
# Register support


def test_support_follows_both_cones(dp):
    rtl, gate, matches, _ = dp
    sup = compute_cone_reg_support(rtl, gate, matches)
    assert sup["next.q"] == frozenset({"ra", "rb"})
    assert sup["out.y"] == frozenset({"ra", "rb"})
    assert sup["next.ra0"] == frozenset() and sup["next.rb3"] == frozenset()
    assert set(sup) == {f"next.{m.path}" for m in matches} | {"out.y"}


def test_support_decoder_net_and_register_matches():
    rtl = model("r", [("d", 1)], [("st", 2, "nst"), ("r1", 1, "nr1")],
                [Node("nst", 2, "add", [False, 2, [S("st", 0, 2)], [C(1, 2)]]),
                 Node("nr1", 1, "bus", [[I("d")]]),
                 Node("isz", 1, "eq", [False, 1, [S("st", 0, 2)], [C(0, 2)]])],
                [("o", 1, [W("isz")])])
    gate = model("r", [("d", 1)], [("d0", 1, "nd0"), ("d1", 1, "nd1"), ("f2", 1, "nf2")],
                 [Node("nd0", 1, "bus", [[S("d1")]]),
                  Node("nd1", 1, "bus", [[S("d0")]]),
                  Node("nf2", 1, "or", [False, 1, [S("f2")], [S("d0")]]),
                  Node("go", 1, "pos", [False, 1, [S("d1")]])],
                 [("o", 1, [W("go")])])
    matches = [FlopMatch("d0", "d0", "st", 0, False, "", decoder=("st", 2)),
               FlopMatch("d1", "d1", "isz", 0, False, "", net=("w", "isz", 0), defname="x"),
               FlopMatch("f2", "f2", "r1", 0, False, "")]
    sup = compute_cone_reg_support(rtl, gate, matches)
    assert sup["next.d0"] == frozenset({"st"})          # RTL: st's own next; gate: d1 -> st
    assert sup["next.d1"] == frozenset({"st"})
    assert sup["next.f2"] == frozenset({"r1", "st"})    # RTL: r1's next reads no register; gate: f2, d0
    assert sup["out.o"] == frozenset({"st"})


# ---------------------------------------------------------------------------
# The Lean section


def test_emit_section_text(dp):
    rtl, gate, matches, tra = dp
    cps, groups, _ = propose_cutpoints(rtl, gate, matches, tra, **LOOSE)
    lines, defs, info, words = emit_cutpoint_section(
        rtl, gate, "Gen.dp", "Gen.dp.Netlist", "Gen.dp.NetlistEq", cps, groups, "abs, Gen.dp.next")
    text = "\n".join(lines)
    by_gate = {cp.gate_node: cp for cp in cps}
    for cp in cps:
        k = cp.index
        assert f"def cp_rtl_{k} (s : Gen.dp.State) (i : Gen.dp.Netlist.Input) : BitVec 1 :=" in text
        assert f"def cp_gate_{k} (s : Gen.dp.Netlist.State) (i : Gen.dp.Netlist.Input) : BitVec 1 :=" in text
        assert info[k] == (f"cp_eq_{k}", f"Gen.dp.NetlistEq.cp_gate_{k}", f"Gen.dp.NetlistEq.cp_rtl_{k}")
        assert (cp.thm_name, cp.def_gate, cp.def_rtl) == info[k]
        rhs = f"~~~(cp_rtl_{k} s i)" if cp.inverted else f"cp_rtl_{k} s i"
        assert f"    cp_gate_{k} (abs s) i = {rhs} := by" in text
        assert f"Gen.dp.NetlistEq.cp_gate_{k}" in defs and f"Gen.dp.NetlistEq.cp_rtl_{k}" in defs
    # a bit of a multi-bit RTL net is cut with `Cells.sliceF`, as the emitter writes slices
    assert "(Cells.sliceF 2 1 sum)" in text and "extractLsb'" not in text
    # the bit of a 1-bit net is the net itself
    gt_k = by_gate["gt_g"].index
    assert f"def cp_rtl_{gt_k} " in text and "(Cells.sliceF 0 1 cmp)" not in text
    # a cutpoint with dependencies uses their lemmas
    assert "  have hcp_%d := cp_eq_%d s i" % (by_gate["n1"].index, by_gate["n1"].index) in text
    assert "apply_cutpoints [" in text and text.count("  cone_eq") == len(cps)
    # words
    assert words == {g.rtl_node: f"Gen.dp.NetlistEq.cp_rtl_w_{k}" for k, g in enumerate(groups)}
    assert "def cp_rtl_w_0 (s : Gen.dp.State) (i : Gen.dp.Netlist.Input) : BitVec 4 :=" in text
    assert [g.def_rtl_word for g in groups] == list(words.values())


def test_emit_section_with_invariant(dp):
    rtl, gate, matches, tra = dp
    cps, groups, _ = propose_cutpoints(rtl, gate, matches, tra, **LOOSE)
    gt_k = next(cp.index for cp in cps if cp.gate_node == "gt_g")
    lines, _, _, _ = emit_cutpoint_section(rtl, gate, "R", "R.Netlist", "R.NetlistEq", cps, groups,
                                           ["abs", "inv"], inv_present=True,
                                           inv_clauses_by_cp={gt_k: [0, 2]})
    text = "\n".join(lines)
    assert f"    inv s = true → cp_gate_{gt_k} (abs s) i = cp_rtl_{gt_k} s i := by" in text
    assert "  have hc_0 := inv_proj_0 s h" in text and "  have hc_2 := inv_proj_2 s h" in text
    dep = cps[gt_k].deps[0]
    assert f"  have hcp_{dep} := cp_eq_{dep} s i h" in text
    assert text.count("  intro h") == len(cps) and text.count("  clear h") == len(cps)
    assert text.count("  cone_eq_inv") == 1 and text.count("  cone_eq\n") == len(cps) - 1
    assert text.index("have hc_0") < text.index("clear h", text.index("have hc_0"))
    assert "model_reduce [abs, inv, " in text


@needs_tools
def test_emit_section_definitions_elaborate(dp, tmp_path):
    """The generated `cp_rtl_*`/`cp_gate_*` definitions type-check against the models."""
    rtl, gate, matches, tra = dp
    cps, groups, _ = propose_cutpoints(rtl, gate, matches, tra, **LOOSE)
    rns, gns, ens = "Gen.dp", "Gen.dp.Netlist", "Gen.dp.NetlistEq"
    lines, _, _, _ = emit_cutpoint_section(rtl, gate, rns, gns, ens, cps, groups, "abs")
    defs, skipping = [], False
    for line in lines:                   # the lemmas need `abs` and the tactics; keep the definitions
        if line.startswith("/-- The gate net"):
            skipping = True
        elif skipping and line == "":
            skipping = False
        elif not skipping:
            defs.append(line)
    rtext, _ = emit_lean.emit_full(rtl, rns)
    gtext, _ = emit_lean.emit_full(gate, gns, io_alias=rns, imports=())
    eq = "\n".join(["set_option autoImplicit false", "set_option maxRecDepth 100000",
                    f"namespace {ens}", "open ASIClib", *defs, f"end {ens}", ""])
    src = tmp_path / "Section.lean"
    src.write_text(bundle(Generated(rtl, gate, rtext, gtext, eq)), encoding="utf-8")
    result = tools.run([tools.require("lake"), "env", "lean", src], tools.lean_root(), timeout=900)
    assert result.returncode == 0 and "error" not in result.stdout, result.stdout[-3000:]


# ---------------------------------------------------------------------------
# Against the Lean value trace, on Yosys-elaborated RTL and a synthesised gate netlist

ALU = """
module alu(input clk, input rst_n, input [7:0] ia, input [7:0] ib, input [2:0] ish, input [2:0] iop,
           input isel, output [8:0] y_add, output [7:0] y_sub, output [15:0] y_mul, output [9:0] y_cmp,
           output [7:0] y_shl, output [7:0] y_shr, output [7:0] y_sshr, output y_bit,
           output [6:0] y_red, output [7:0] y_mux, output [7:0] y_case, output [7:0] y_neg,
           output [7:0] y_bw, output [3:0] y_cat, output [3:0] y_cnt);
  reg [7:0] ra, rb; reg [2:0] sh, op; reg sel;
  // no reset: the datapath nets depend on the state alone, so Lean can probe them
  always @(posedge clk) begin ra <= ia; rb <= ib; sh <= ish; op <= iop; sel <= isel; end
  // a reset register: its `arst` nodes read the input, and are checked through next-state values
  reg [3:0] cnt;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) cnt <= 4'd0; else cnt <= cnt + {3'b0, ia[0]};
  assign y_cnt = cnt;
  wire signed [7:0] sa = ra;
  wire signed [7:0] sb = rb;
  assign y_add = {1'b0, ra} + {1'b0, rb};
  assign y_sub = ra - rb;
  assign y_mul = ra * rb;
  assign y_cmp = {ra < rb, ra <= rb, ra > rb, ra >= rb, ra == rb, ra != rb, sa < sb, sa <= sb, sa > sb, sa >= sb};
  assign y_shl = ra << sh;
  assign y_shr = ra >> sh;
  assign y_sshr = sa >>> sh;
  assign y_bit = ra[sh];
  assign y_red = {&ra, |ra, ^ra, ~^ra, !ra, ra && rb, ra || rb};
  assign y_mux = sel ? ra : rb;
  reg [7:0] c;
  always @* case (op)
    3'd0: c = ra; 3'd1: c = rb; 3'd2: c = ra + rb; 3'd3: c = ra ^ rb; 3'd5: c = ~ra; default: c = 8'hA5;
  endcase
  assign y_case = c;
  assign y_neg = -sa;
  assign y_bw = (ra & rb) | (ra ^ {rb[3:0], rb[7:4]}) | ~(ra | rb);
  assign y_cat = {ra[1:0], rb[7], sel};
endmodule
"""


def _synth(tmp_path: Path, top: str, rtl: Path) -> Path:
    out = tmp_path / f"{top}_gl.v"
    script = (f'read_verilog -sv "{rtl.as_posix()}"; synth -top {top} -flatten; '
              f'dfflibmap -liberty "{LIB.as_posix()}"; abc -liberty "{LIB.as_posix()}"; opt_clean; '
              f'write_verilog -noattr "{out.as_posix()}"')
    r = tools.run([tools.require("yosys"), "-q", "-p", script], tmp_path)
    assert r.returncode == 0, r.stdout
    return out


def _probes(m: Model, limit: int, bits: bool) -> dict[str, tuple[Ref, int]]:
    """Probes of nets that depend on the state alone (a probe def takes no input)."""
    out: dict[str, tuple[Ref, int]] = {}
    for node in m.nodes:
        if node.width == 0 or netlist_eq._input_dependent(m, ("w", node.name, 0)):
            continue
        for b in range(node.width if bits else 1):
            if len(out) < limit:
                out[f"p{len(out)}"] = (Ref("w", node.name), b)
    return out


@needs_tools
def test_evaluator_matches_the_lean_trace(tmp_path):
    src = tmp_path / "alu.v"
    src.write_text(ALU, encoding="utf-8")
    design = config.from_files("alu", [str(src)])
    design.netlist = [_synth(tmp_path, "alu", src)]
    design.liberty = [LIB]
    design.reset, design.reset_active_low = "rst_n", True
    rtl, _, gate, _ = netlist_eq.build_pair(design, None, tmp_path / "w")
    rows = difftest.stimulus(rtl, 90, 5, design.reset, design.reset_active_low)

    for label, m, limit, bits in (("rtl", rtl, 400, True), ("gate", gate, 200, False)):
        work = tmp_path / label
        work.mkdir()
        probes = _probes(m, limit, bits)
        assert len(probes) > (60 if label == "rtl" else 30), (label, len(probes))
        trace, values = difftest.state_probe_trace(m, rows, work, probes, timeout=1800)
        ev = ModelEval(m, trace, rows, skip=0, max_cycles=len(rows))
        sigs = ev.signatures()
        assert ev.K == len(rows)
        # every probed net bit, on every cycle, equals the Lean model's
        for p, (ref, bit) in probes.items():
            assert (ref.name, bit) in sigs, (label, ref.name)
            got = "".join(str((sigs[(ref.name, bit)] >> c) & 1) for c in range(len(rows)))
            assert got == "".join(values[p]), (label, ref.name, bit)
        # and every register's next value, input-dependent logic included
        checked = 0
        for var in m.states:
            words = ev.words(var.next)
            assert words is not None, (label, var.name)
            for c in range(len(rows) - 1):
                assert words[c] == int(trace[c + 1][var.name], 2), (label, var.name, c)
            checked += 1
        assert checked == len(m.states) > 0
        if label == "rtl":
            ops = {n.op for n in m.nodes}
            assert {"add", "sub", "mul", "lt", "shl", "shr"} <= ops, ops
        else:
            assert all(n.width == 1 for n in m.nodes)       # the bit-parallel path
