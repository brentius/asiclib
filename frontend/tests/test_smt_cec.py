"""SMT solver protocol, cell semantics, and equivalence discovery."""

from dataclasses import dataclass
import gc
from pathlib import Path
import random
import sys

import pytest

from asiclib import difftest, smt_cec, tools
from asiclib.errors import Unsupported
from asiclib.ir import Model, Node, Piece, Ref, Signal, StateVar
from asiclib.netlist_eq import FlopMatch


SOLVERS = ("bitwuzla", "z3", "yices-smt2")


@pytest.fixture
def solver():
    found = smt_cec.find_smt_solver()
    if found is None:
        pytest.skip("needs Bitwuzla, Z3, or Yices")
    return found


@pytest.mark.parametrize("kind", SOLVERS)
def test_session_push_pop_and_get_values(kind, monkeypatch):
    path = tools.find(kind)
    if path is None:
        pytest.skip(f"needs {kind}")
    monkeypatch.setenv("ASICLIB_SMT_SOLVER", str(path))
    assert smt_cec.find_smt_solver() == (kind, path.resolve())
    with smt_cec.SmtSession() as session:
        session.send("(declare-const x (_ BitVec 8))")
        session.push()
        session.assert_expr("(= x #xa5)")
        assert session.check_sat() == "sat"
        assert session.get_values(["x"]) == {"x": 165}
        session.push()
        session.assert_expr("(= x #x00)")
        assert session.check_sat() == "unsat"
        session.pop()
        assert session.check_sat() == "sat"
        session.pop()
        session.assert_expr("(= x #x00)")
        assert session.check_sat() == "sat"
        assert session.get_values(["x"]) == {"x": 0}


def _fake_solver(monkeypatch, program):
    monkeypatch.setattr(smt_cec, "_solver_command",
                        lambda kind, path: [sys.executable, "-u", "-c", program])
    return smt_cec.SmtSession(("z3", Path(sys.executable)))


def test_multiline_get_values(monkeypatch):
    program = r"""
import sys
for line in sys.stdin:
    if line.startswith('(check-sat'):
        print('sat')
    if line.startswith('(get-value'):
        print('((a #b1101)\n (b #x2f)\n (|c d| (_ bv77 9)))')
"""
    with _fake_solver(monkeypatch, program) as session:
        assert session.check_sat() == "sat"
        assert session.get_values(["a", "b", "|c d|"]) == {"a": 13, "b": 47, "|c d|": 77}


def test_timeout_kills_solver(monkeypatch):
    program = """
import sys
import time
for line in sys.stdin:
    if line.startswith('(check-sat'):
        time.sleep(60)
"""
    with _fake_solver(monkeypatch, program) as session:
        assert session.check_sat(timeout=0.1) == "unknown"
        assert session.dead
        assert session.check_sat() == "unknown"
    assert session.proc.poll() is not None


def test_garbage_collection_reaps_solver(monkeypatch):
    session = _fake_solver(monkeypatch, "import sys; sys.stdin.read()")
    proc = session.proc
    del session
    gc.collect()
    assert proc.poll() is not None


def _ref(space, name, width=1, lo=0):
    return [Piece(width, Ref(space, name), lo)]


def _const(width, value):
    return [Piece(width, value=value)]


def _model(name, *, inputs=(), states=(), nodes=(), outputs=(), **kwargs):
    return Model(name, name, "", "", None,
                 [Signal(n, w, n) for n, w in inputs],
                 [(Signal(n, sum(p.length for p in bus), n), bus) for n, bus in outputs],
                 list(states), [], list(nodes), **kwargs)


@pytest.mark.parametrize("op", ["div", "mod", "divfloor", "modfloor", "pow",
                                "memRead", "memWrite", "cutNext"])
def test_unsupported_cells(op):
    with pytest.raises(Unsupported, match=op):
        smt_cec.ModelSmtEncoder(_model("R", nodes=[Node("bad", 1, op, [])])).encode()


def test_cell_semantics_against_lean(solver, tmp_path):
    if tools.find("lake") is None:
        pytest.skip("needs Lake")

    nodes = []

    def add(op, y, *args):
        nodes.append(Node(f"cell{len(nodes)}", y, op, list(args)))

    a, b, t = _ref("i", "a", 3), _ref("i", "b", 5), _ref("i", "t", 7)
    lo = _ref("i", "b", 2)
    one = _ref("i", "b", lo=4)
    wide = a + t + _const(2, 2)
    add("bus", 12, wide)
    for signed in (False, True):
        for op in ("not", "pos", "neg"):
            add(op, 6, signed, 6, a)
        for op in ("and", "or", "xor", "xnor", "add", "sub", "mul"):
            add(op, 4, signed, 4, a, b)
        for op in ("lt", "le", "gt", "ge", "eq", "ne"):
            add(op, 3, signed, 3, a, b)
        for op in ("shl", "sshl", "shr", "sshr"):
            add(op, 4, signed, 4, b, t)
            add(op, 6, signed, 6, a, lo)
        for amount_signed in (False, True):
            add("shift", 4, signed, amount_signed, 4, a, t)
            add("shift", 2, signed, amount_signed, 2, b, lo)
    for amount_signed in (False, True):
        add("shiftx", 4, amount_signed, 4, a, t)
        add("shiftx", 2, amount_signed, 2, b, lo)
    for op in ("reduceAnd", "reduceOr", "reduceBool", "reduceXor", "reduceXnor", "logicNot"):
        add(op, 3, 3, b)
    for op in ("logicAnd", "logicOr"):
        add(op, 3, 3, a, b)
    add("mux", 3, a, _ref("i", "b", 3), one)
    add("bwmux", 3, a, _ref("i", "b", 3), _ref("i", "t", 3))
    add("pmux", 3, 3, a, wide, _ref("i", "b", 5))
    add("bmux", 4, 4, b, t)
    add("demux", 8, 8, a, t)
    add("arst", 3, False, one, Piece(3, value=5), a)
    add("arst", 3, True, one, Piece(3, value=5), a)
    add("lut", 2, 2, 0b110100, a)
    add("sop", 2, 2, 4, 4, (0b11 << 24) | (1 << 22) | (0b1010 << 8) | 0b0110, a)

    # Keep one output field so the differential runner needs no split-record paths.
    model = _model("Cells", inputs=[("a", 3), ("b", 5), ("t", 7)], nodes=nodes,
                   outputs=[("result", [Piece(n.width, Ref("w", n.name)) for n in nodes])])
    rng = random.Random(23)
    rows = [[a, b, t] for a in (0, 3, 4, 7) for b in (0, 1, 16, 31)
            for t in (0, 1, 4, 8, 63, 64, 124, 127)]
    rows += [[rng.randrange(8), rng.randrange(32), rng.randrange(128)] for _ in range(32)]
    expected = difftest.run_lean(model, rows, tmp_path)
    assert len(expected) == len(rows)
    encoder = smt_cec.ModelSmtEncoder(model, "r__")
    with smt_cec.SmtSession(solver) as session:
        for command in encoder.encode():
            session.send(command)
        for row, (result,) in zip(rows, expected):
            session.push()
            for signal, value in zip(model.inputs, row):
                session.assert_expr(f"(= in__{signal.name} (_ bv{value} {signal.width}))")
            assert session.check_sat() == "sat"
            values = session.get_values([f"r__w_{n.name}" for n in nodes])
            # Compare every node separately for a diagnostic that names the operation.
            offset = 0
            for node in nodes:
                bits = result[len(result) - offset - node.width:len(result) - offset]
                assert values[f"r__w_{node.name}"] == int(bits, 2), (node, row)
                offset += node.width
            session.pop()


@dataclass
class _Candidate:
    smt: object


def test_houdini_filters_bad_init_and_rechecks_after_pruning(solver):
    a, b, c = (_ref("s", n, 2) for n in ("a", "b", "c"))
    rtl = _model("RTL", inputs=[("i", 1)], states=[
        StateVar("a", 2, "a", next="step_a"),
        StateVar("b", 2, "b", next="step_b"),
        StateVar("c", 2, "c", next="step_c"),
        StateVar("d", 2, "d", next="step_d"),
    ], nodes=[Node("step_a", 2, "xor", [False, 2, a, _const(2, 1)]),
              Node("step_b", 2, "xor", [False, 2, b, _const(2, 1)]),
              Node("step_c", 2, "bus", [_const(2, 3)]),
              Node("step_d", 2, "bus", [c])])
    merged = _Candidate(lambda s: f"(= {s('a')} {s('b')})")
    value_set = _Candidate(lambda s: f"(or (= {s('a')} #b00) (= {s('a')} #b01))")
    bad_init = _Candidate(lambda s: f"(= {s('b')} #b01)")
    bad_step = _Candidate(lambda s: f"(= {s('c')} #b00)")
    needs_bad_step = _Candidate(lambda s: f"(= {s('d')} #b00)")
    assert smt_cec.smt_houdini(rtl, [bad_init, needs_bad_step, merged, bad_step, value_set]) == [
        merged, value_set]
    with pytest.raises(Unsupported, match="SMT"):
        smt_cec.smt_houdini(rtl, [object()])


def _match(field, reg, bit=0, **kwargs):
    return FlopMatch(field, field, reg, bit, kwargs.pop("inverted", False), "test", **kwargs)


def test_probe_counterexamples_and_zero_invariant_pass(solver):
    rtl = _model("RTL", states=[StateVar("a", 2, "a"), StateVar("unused", 3, "unused")],
                 outputs=[("independent", _const(1, 0)), ("dependent", _ref("s", "a", lo=1))])
    gate = _model("Gate", outputs=[("dependent", _const(1, 0)), ("independent", _const(1, 0))])
    failing, cex, report, needed = smt_cec.smt_probe_obligations(rtl, gate, [])
    assert failing == ["out.dependent"]
    assert cex["a"] and cex["a"] <= {2, 3}
    assert set(cex) == {"a"}
    assert len(report) == 1 and "out.dependent" in report[0]
    assert needed == {}
    base = [_Candidate(lambda s: f"(bvult {s('a')} #b10)")]
    assert smt_cec.smt_probe_obligations(rtl, gate, [], base) == (
        [], {}, [], {"out.independent": []})


def test_probe_decoders_inversion_and_wire_after_step(solver):
    rtl = _model("RTL", states=[StateVar("a", 2, "a", next="step")],
                 nodes=[Node("step", 2, "bus", [_const(2, 2)]),
                        Node("probe", 1, "xor", [False, 1, _ref("s", "a"), _ref("s", "a", lo=1)])],
                 outputs=[("o", _ref("w", "probe"))])
    gate = _model("Gate", states=[StateVar("direct", 1, "direct", next="zero"),
                                  StateVar("decoder", 1, "decoder", next="one"),
                                  StateVar("probe", 1, "probe", next="zero")],
                  nodes=[Node("zero", 1, "bus", [_const(1, 0)]),
                         Node("one", 1, "bus", [_const(1, 1)]),
                         Node("neg", 1, "not", [False, 1, _ref("s", "probe")])],
                  outputs=[("o", _ref("w", "neg"))])
    matches = [_match("direct", "a"),
               _match("decoder", "a", decoder=("a", 2)),
               _match("probe", "a", net=("w", "probe", 0), inverted=True)]
    assert smt_cec.smt_probe_obligations(rtl, gate, matches) == ([], {}, [], {})
    gate.states[2].next = "one"
    assert smt_cec.smt_probe_obligations(rtl, gate, matches)[0] == ["next.probe"]


@dataclass
class _Cutpoint:
    index: int
    rtl_node: str
    rtl_bit: int
    rtl_width: int
    gate_node: str
    inverted: bool = False
    deps: tuple[int, ...] = ()


def test_verify_cutpoints_keep_true_and_reject_false_and_unsafe(solver):
    x = _ref("i", "x", 2)
    inputs = [("x", 2)]
    rtl = _model("RTL", inputs=inputs, nodes=[
        Node("word", 2, "bus", [x]),
        Node("low_via_word", 1, "pos", [False, 1, _ref("w", "word", 2)]),
        Node("cancel", 1, "xor", [False, 1, _ref("w", "word"), _ref("w", "low_via_word")]),
    ], outputs=[("safe", _ref("w", "word")), ("unsafe", _ref("w", "cancel"))])
    gate = _model("Gate", inputs=inputs, nodes=[
        Node("low", 1, "not", [False, 1, _ref("i", "x")]),
        Node("high", 1, "bus", [_ref("i", "x", lo=1)]),
        Node("positive", 1, "not", [False, 1, _ref("w", "low")]),
        Node("cancel", 1, "xor", [False, 1, _ref("w", "positive"), _ref("w", "positive")]),
    ], outputs=[("safe", _ref("w", "positive")), ("unsafe", _ref("w", "cancel"))])
    true = _Cutpoint(7, "word", 0, 2, "low", True)
    false = _Cutpoint(8, "word", 0, 2, "high")
    confirmed, safe = smt_cec.smt_verify_cutpoints(
        rtl, gate, [], [true, false], target_cones={"out.safe": [7, 8], "out.unsafe": [7]})
    assert confirmed == [true]
    assert safe == {"out.safe": [7], "out.unsafe": []}


def test_verify_cutpoints_keep_complete_word_group(solver):
    inputs = [("x", 2)]
    rtl = _model("RTL", inputs=inputs, nodes=[Node("word", 2, "bus", [_ref("i", "x", 2)])],
                 outputs=[("o", _ref("w", "word", 2))])
    gate = _model("Gate", inputs=inputs,
                  nodes=[Node("low", 1, "bus", [_ref("i", "x")]),
                         Node("high", 1, "not", [False, 1, _ref("i", "x", lo=1)]),
                         Node("invert", 1, "not", [False, 1, _ref("w", "high")])],
                  outputs=[("o", _ref("w", "low") + _ref("w", "invert"))])
    cuts = [_Cutpoint(1, "word", 0, 2, "low"), _Cutpoint(2, "word", 1, 2, "high", True)]
    assert smt_cec.smt_verify_cutpoints(
        rtl, gate, [], cuts, target_cones={"out.o": [1, 2]}
    ) == (cuts, {"out.o": [1, 2]})


def test_cutpoint_dependencies_must_abstract_safely(solver):
    inputs = [("x", 1)]
    x = _ref("i", "x")
    rtl = _model("RTL", inputs=inputs, nodes=[
        Node("wire", 1, "bus", [x]),
        Node("via", 1, "not", [False, 1, _ref("w", "wire")]),
        Node("zero", 1, "bus", [_const(1, 0)]),
    ])
    gate = _model("Gate", inputs=inputs, nodes=[
        Node("first", 1, "bus", [x]),
        Node("safe", 1, "not", [False, 1, _ref("w", "first")]),
        Node("unsafe", 1, "xor", [False, 1, _ref("w", "first"), x]),
    ])
    cuts = [_Cutpoint(1, "wire", 0, 1, "first"),
            _Cutpoint(2, "via", 0, 1, "safe"),
            _Cutpoint(3, "zero", 0, 1, "unsafe")]
    assert smt_cec.smt_verify_cutpoints(rtl, gate, [], cuts) == (cuts, {})
    assert [cp.deps for cp in cuts] == [(), (1,), ()]


def test_houdini_timeout_raises_unsupported_for_fallback(solver, monkeypatch):
    rtl = _model("RTL", states=[StateVar("a", 2, "a", next="same")],
                 nodes=[Node("same", 2, "bus", [_ref("s", "a", 2)])])
    cands = [_Candidate(lambda s: f"(= {s('a')} #b00)")]
    monkeypatch.setattr(smt_cec.SmtSession, "check_sat", lambda self, timeout=10.0: "unknown")
    with pytest.raises(Unsupported, match="timed out"):
        smt_cec.smt_houdini(rtl, cands, timeout=-1.0)
