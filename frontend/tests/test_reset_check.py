"""The `reset` step: with the reset held, registers reach constants, proved in Lean.

These run Yosys and Lean, so they are skipped when a tool is missing.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import check, config, ir, reset_check, tools
from asiclib.errors import ASIClibError
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
needs_yosys = pytest.mark.skipif(tools.find("yosys") is None, reason="needs yosys")
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")

SPLIT_V = """
module split (input clk, input rst, input [3:0] d, output reg [3:0] q, output reg [3:0] data);
  always @(posedge clk) if (rst) q <= 4'h5; else q <= d;
  always @(posedge clk) data <= d;   // no reset: ordinary datapath
endmodule
"""

DEPENDS_V = """
module depends (input clk, input rst, input [3:0] d, output reg [3:0] q);
  always @(posedge clk) if (rst) q <= d; else q <= q;   // reset value is an input
endmodule
"""

CHAIN_V = """
module chain (input clk, input rst, input [3:0] d, output reg [3:0] a, output reg [3:0] b);
  always @(posedge clk) if (rst) a <= 4'h3; else a <= d;
  always @(posedge clk) b <= a;   // no reset, but two cycles after reset it is 3
endmodule
"""


def _design(tmp_path: Path, name: str, text: str, **kw) -> config.Design:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{name}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(name, [str(src)])
    design.clock = "clk"
    for k, v in kw.items():
        setattr(design, k, v)
    return design


def _model(tmp_path: Path, design: config.Design) -> ir.Model:
    return ir.build(elaborate(design, tmp_path / "yosys"), design)


@needs_tools
def test_rr_arbiter_all_bits_reset(tmp_path):
    """An async active-low reset pins every one of the 16 register bits."""
    design = config.load(REPO / "examples" / "rr_arbiter" / "design.toml")
    model = _model(tmp_path, design)
    result = reset_check.prove(model, design, tmp_path / "w", 2)
    assert result.ok, result.render()
    assert result.analysis.total_bits == 16
    assert result.analysis.reset_bits == 16
    assert not result.analysis.not_reset
    assert "16 of 16 register bits reset to constants in 2 cycles" in result.summary()
    assert "reset_ptr" in (result.lean_text or "")


@needs_yosys
def test_split_reset_and_datapath_analysis(tmp_path):
    """A synchronous reset pin is a constant; a register without reset is not."""
    design = _design(tmp_path, "split", SPLIT_V, reset="rst", reset_active_low=False)
    model = _model(tmp_path, design)
    reset = reset_check.find_reset(model, design)
    one = reset_check.analyse(model, reset, design.reset_active_low, 1)
    assert one.reset_bits == 4 and one.total_bits == 8
    assert [c.var.name for c in one.constants] == ["q"]
    assert one.constants[0].value == 5 and one.constants[0].cycle == 1
    assert [v.name for v in one.not_reset] == ["data"]
    two = reset_check.analyse(model, reset, design.reset_active_low, 2)
    assert two.reset_bits == 4 and [v.name for v in two.not_reset] == ["data"]


@needs_tools
def test_split_reset_and_datapath_proved(tmp_path):
    design = _design(tmp_path, "split", SPLIT_V, reset="rst", reset_active_low=False)
    model = _model(tmp_path, design)
    result = reset_check.prove(model, design, tmp_path / "w", 1)
    assert result.ok, result.render()
    assert "4 of 8 register bits reset to constants in 1 cycle" in result.summary()
    assert "not reset: data" in result.summary()
    text = result.lean_text or ""
    assert "theorem reset_q" in text and "(5#4)" in text
    assert "reset_data" not in text


@needs_yosys
def test_input_dependent_reset_is_not_a_pass(tmp_path):
    """The reset value depends on an input: the register is reported, not proved."""
    design = _design(tmp_path, "depends", DEPENDS_V, reset="rst", reset_active_low=False)
    model = _model(tmp_path, design)
    result = reset_check.prove(model, design, tmp_path / "w", 2)
    assert result.ok  # nothing false was proved
    assert result.analysis.reset_bits == 0
    assert [v.name for v in result.analysis.not_reset] == ["q"]
    assert "0 of 4 register bits reset to constants" in result.summary()
    assert "not reset: q" in result.summary()
    assert result.lean_text is None


@needs_yosys
def test_missing_reset_port_is_an_error(tmp_path):
    design = _design(tmp_path, "split", SPLIT_V, reset="nope", reset_active_low=False)
    model = _model(tmp_path, design)
    with pytest.raises(ASIClibError, match="not an input"):
        reset_check.find_reset(model, design)


@needs_yosys
def test_two_cycles_reach_a_register_behind_an_unreset_one(tmp_path):
    """`b` has no reset, but it samples the reset register `a`: constant at cycle 2."""
    design = _design(tmp_path, "chain", CHAIN_V, reset="rst", reset_active_low=False)
    model = _model(tmp_path, design)
    reset = reset_check.find_reset(model, design)
    one = reset_check.analyse(model, reset, False, 1)
    assert one.reset_bits == 4 and [v.name for v in one.not_reset] == ["b"]
    two = reset_check.analyse(model, reset, False, 2)
    assert two.reset_bits == 8 and not two.not_reset
    assert {(c.var.name, c.value, c.cycle) for c in two.constants} == {("a", 3, 1), ("b", 3, 2)}


@needs_tools
def test_check_runs_reset_after_difftest(tmp_path):
    """`[reset]` makes `check` run the step; ordering is difftest then reset then prove."""
    (tmp_path / "design.toml").write_text("""
[design]
name = "chain"
top = "chain"
sources = ["chain.v"]

[clock]
port = "clk"

[reset]
port = "rst"
active_low = false

[check]
reset_cycles = 2
skip = ["difftest", "prove", "interfaces", "cuts", "netlist", "equiv"]
""", encoding="utf-8")
    (tmp_path / "chain.v").write_text(CHAIN_V, encoding="utf-8")
    report = check.run(tmp_path / "design.toml", tmp_path / "work")
    names = [s.name for s in report.steps]
    assert names.index("difftest") < names.index("reset") < names.index("prove")
    step = next(s for s in report.steps if s.name == "reset")
    assert step.status == check.PASS, step.log
    assert "8 of 8 register bits reset to constants in 2 cycles" in step.summary


@needs_tools
def test_check_skips_reset_without_section(tmp_path):
    (tmp_path / "design.toml").write_text("""
[design]
name = "depends"
top = "depends"
sources = ["depends.v"]

[clock]
port = "clk"

[check]
skip = ["difftest", "prove", "interfaces", "cuts", "netlist", "equiv"]
""", encoding="utf-8")
    (tmp_path / "depends.v").write_text(DEPENDS_V, encoding="utf-8")
    report = check.run(tmp_path / "design.toml", tmp_path / "work")
    step = next(s for s in report.steps if s.name == "reset")
    assert step.status == check.SKIP and "[reset]" in step.summary


def test_reset_is_a_config_step():
    assert "reset" in config.STEPS
