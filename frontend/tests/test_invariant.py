"""Invariant certificates (M4): pono finds an invariant, Lean re-proves it.

These run Yosys, pono and Lean, so they are skipped when a tool is missing.
"""

from __future__ import annotations

from pathlib import Path
from subprocess import TimeoutExpired

import pytest

from asiclib import config, invariant, ir, tools
from asiclib.errors import Unsupported
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "pono", "lake")),
    reason="needs yosys, pono and lake")

COUNTER_V = """
module cnt (input clk, input rst_n, input en, output [3:0] q);
  reg [3:0] c;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) c <= 0;
    else if (en) c <= (c == 9) ? 4'd0 : c + 1;
  assign q = c;
  always @* if (rst_n) assert (c != 4'd12);
  always @(posedge clk) assert (c <= 4'd%d);
endmodule
"""

ASSUME_V = """
module hold (input clk, input [1:0] d, output reg [1:0] r);
  initial r = 0;
  always @(posedge clk) r <= d;
  always @* begin
%s    assert (r != 2'd3);
  end
endmodule
"""


def _model(tmp_path: Path, top: str, text: str, **kw) -> ir.Model:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(src)])
    for k, v in kw.items():
        setattr(design, k, v)
    return ir.build(elaborate(design, tmp_path / "yosys"), design)


def test_checker_timeout_retains_engine_output(tmp_path, monkeypatch):
    monkeypatch.setattr(invariant, "find_pono", lambda: Path("pono"))
    monkeypatch.setattr(invariant.btor, "emit", lambda _: "")

    def time_out(command, cwd, timeout):
        raise TimeoutExpired(command, timeout, output=b"engine progress\n")

    monkeypatch.setattr(tools, "run", time_out)
    result = invariant.run_checker(None, tmp_path, timeout=0.5, engines=("ic3bits",))
    assert result.status == "unknown"
    assert "[ic3bits]" in result.log and "timed out after 0.5 seconds" in result.log
    assert result.log.splitlines()[-1] == "engine progress"


@needs_tools
def test_counter_proves(tmp_path):
    model = _model(tmp_path, "cnt", COUNTER_V % 9, clock="clk")
    assert len(model.asserts()) == 2
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_counter_refuted(tmp_path):
    model = _model(tmp_path, "cnt", COUNTER_V % 8, clock="clk")
    result = invariant.prove(model, tmp_path / "w")
    assert result.status == "refuted", result.render()


@needs_tools
def test_ic3bits_invariant_translates(tmp_path):
    """`ic3bits` prints `let`s and bit extracts: the translation must cover them."""
    model = _model(tmp_path, "cnt", COUNTER_V % 9, clock="clk")
    work = tmp_path / "w"
    work.mkdir()
    res = invariant.run_checker(model, work, engines=("ic3bits",))
    assert res.status == "proved" and res.invariant
    lean = invariant.to_lean(model, res.invariant)
    assert "extractLsb'" in lean


@needs_tools
def test_assumptions(tmp_path):
    with_assume = _model(tmp_path / "a", "hold", ASSUME_V % "    assume (d != 2'd3);\n")
    assert with_assume.assumes()
    result = invariant.prove(with_assume, tmp_path / "wa")
    assert result.ok, result.render()
    assert "assm s i = true →" in result.lean_text
    without = _model(tmp_path / "b", "hold", ASSUME_V % "")
    assert invariant.prove(without, tmp_path / "wb").status == "refuted"


@needs_tools
def test_arbiter_example(tmp_path):
    design = config.load(REPO / "examples" / "rr_arbiter" / "design.toml")
    model = ir.build(elaborate(design, tmp_path / "yosys"), design)
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_oversize_memories_rejected(tmp_path):
    text = """module m (input clk, input we, input [7:0] a, input [7:0] d, output [7:0] q);
      reg [7:0] mem [0:255];
      always @(posedge clk) if (we) mem[a] <= d;
      assign q = mem[a];
      always @* assert (q != 8'd255 || 1'b1);
    endmodule"""
    model = _model(tmp_path, "m", text)
    with pytest.raises(Unsupported, match="expansion limit"):
        invariant.prove(model, tmp_path / "w")


def test_smt_translation():
    """Pure translation, no tools: sorts, indexed operators and `let`."""
    m = ir.Model("T", "t", "", "", None, [], [], [ir.StateVar("x", 4, "x"), ir.StateVar("y", 2, "y")],
                 [], [])
    term = "(let (($e1 ((_ extract 1 0) x))) (bvand asiclib__ok (ite (and (bvult x #b1010) (= $e1 y)) #b1 #b0)))"
    lean = invariant.to_lean(m, term)
    assert lean.startswith("((") and "BitVec.extractLsb' 0 2 s.x" in lean and "(1#1)" in lean
    assert invariant.to_lean(m, "(not (= x #x3))") == "(!((s.x == (3#4))))"


def test_invariant_over_inputs_falls_back(tmp_path, monkeypatch):
    """An engine whose invariant mentions an input (pono promoted it to state) is not
    a state invariant: the next engine is asked. No tools: pono is faked."""
    m = ir.Model("T", "t", "", "", None, [], [], [ir.StateVar("x", 4, "x")], [], [])
    answers = {"mbic3": "unsat\nINVAR: (= in__ack #b1)\n", "ic3bits": "unsat\nINVAR: (bvult x #b1010)\n"}
    monkeypatch.setattr(invariant, "find_pono", lambda: "pono")
    monkeypatch.setattr(invariant.btor, "emit", lambda model: "")
    monkeypatch.setattr(invariant.tools, "run",
                        lambda cmd, cwd, timeout=None: type("R", (), {"stdout": answers[cmd[2]]})())
    res = invariant.run_checker(m, tmp_path)
    assert res.status == "proved" and res.engine == "ic3bits", res.log
    assert "in__ack" in res.log and "not usable" in res.log
    answers["ic3bits"] = answers["mbic3"]
    assert invariant.run_checker(m, tmp_path, timeout=5).status == "unknown"


@needs_tools
def test_contracts_between_cuts(tmp_path):
    from asiclib import cuts
    design = config.load(REPO / "examples" / "guarded_acc" / "design.toml")
    certs, result = cuts.check_contracts(design, tmp_path)
    assert [c.sub.top for c in certs] == ["sat_acc"] and certs[0].result.ok
    assert result.ok, result.render()


@needs_tools
def test_internal_assume_is_an_obligation(tmp_path):
    """A submodule's `assume` constrains its environment: flattened, it must be
    proved, so a parent that violates it is refuted, not assumed correct."""
    text = """
    module sub (input [3:0] d, output [3:0] y);
      assign y = d;
      always @* assume (d < 4'd8);
    endmodule
    module top (input clk, input [3:0] x, output [3:0] y);
      sub u (.d(x), .y(y));
    endmodule"""
    model = _model(tmp_path, "top", text)
    assert [c.internal for c in model.checks] == [True]
    assert model.asserts() and not model.assumes()
    assert invariant.prove(model, tmp_path / "w").status == "refuted"


def test_btormc_counterexample_matches_pono_depth(tmp_path, monkeypatch):
    if any(tools.find(t) is None for t in ("yosys", "btormc", "pono")):
        pytest.skip("needs yosys, btormc and pono")
    model = _model(tmp_path, "hold", ASSUME_V % "")
    (tmp_path / "model.btor").write_text(invariant.btor.emit(model), encoding="utf-8")
    for engine in ("btormc", "pono"):
        monkeypatch.setattr(invariant, "BMC_ENGINES", (engine,))
        witness = invariant.counterexample(model, tmp_path, bound=2)
        assert "sat\nb0" in witness
        assert {"@0", "@1", "@2"} <= set(witness.splitlines())
        assert "@3" not in witness.splitlines()


@pytest.mark.parametrize(("constrained", "corrupt"), [(False, False), (True, False), (False, True)])
def test_abc_pdr_invariant_reproves_in_lean(tmp_path, monkeypatch, constrained, corrupt):
    if any(tools.find(t) is None for t in ("yosys", "yosys-abc", "lake")):
        pytest.skip("needs yosys, yosys-abc and lake")
    text = """
module hold(input clk, input [1:0] d, output reg [1:0] r);
  initial r = 2'd1;
  always @(posedge clk) r <= %s;
  always @* begin
    %s
    assert (r != 2'd3);
  end
endmodule
"""
    text %= ("d", "assume (d != 2'd3);") if constrained else ("r == 2'd2 ? 2'd0 : r + 2'd1", "")
    model = _model(tmp_path, "hold", text, clock="clk")
    original = invariant.run_checker
    monkeypatch.setattr(invariant, "run_checker",
                        lambda model, work, timeout: original(model, work, timeout, engines=("abc-pdr",)))
    if corrupt:
        run = tools.run

        def remove_clauses(command, cwd, **kwargs):
            result = run(command, cwd, **kwargs)
            pla = cwd / "inv.pla"
            if command[0] == tools.find("yosys-abc") and pla.exists():
                fields = [line for line in pla.read_text(encoding="utf-8").splitlines() if line.startswith(".")]
                pla.write_text("\n".join(".p 0" if line.startswith(".p ") else line for line in fields),
                               encoding="utf-8")
            return result

        monkeypatch.setattr(tools, "run", remove_clauses)
    result = invariant.prove(model, tmp_path / "w", timeout=15, check_vacuity=False)
    if corrupt:
        assert result.status == "lean-failed", result.render()
        assert result.invariant == "true"
        return
    assert result.ok, result.render()
    assert result.engine == "abc-pdr"
    assert "theorem inv_step" in result.lean_text
    assert "extractLsb'" in result.lean_text


def test_abc_pdr_declines_when_yosys_latch_mapping_is_missing(tmp_path, monkeypatch):
    if any(tools.find(t) is None for t in ("yosys", "yosys-abc")):
        pytest.skip("needs yosys and yosys-abc")
    model = _model(tmp_path, "hold", ASSUME_V % "assume (d != 2'd3);")
    run = tools.run

    def drop_latch_map(command, cwd, **kwargs):
        result = run(command, cwd, **kwargs)
        vmap = cwd / "design.vmap"
        if command[0] == tools.find("yosys") and vmap.exists():
            vmap.write_text("", encoding="utf-8")
        return result

    monkeypatch.setattr(tools, "run", drop_latch_map)
    result = invariant.run_checker(model, tmp_path, timeout=15, engines=("abc-pdr",))
    assert result.status == "unknown", result.log
    assert "latch map" in result.log
