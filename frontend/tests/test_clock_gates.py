"""Clock gates (M6): a flip-flop on a gated clock is a flip-flop on the root
clock with an enable. Difftested against iverilog running the gate's own
latch-based model."""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, difftest, ir, tools
from asiclib.errors import Unsupported
from asiclib.yosys import elaborate

needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
    reason="needs yosys, iverilog and lake")

ICG = """
// A latch-based integrated clock gate, as a library's behavioural model.
module ICG (input CLK, input EN, input SE, output GCLK);
  reg en_l;
  always @* if (!CLK) en_l = EN | SE;
  assign GCLK = CLK & en_l;
endmodule
"""

DESIGN = """
module cg (input clk, input rst, input load, input [7:0] d, output [7:0] q, output [7:0] c);
  wire gclk;
  ICG u_cg (.CLK(clk), .EN(load), .SE(1'b0), .GCLK(gclk));
  reg [7:0] r, cnt;
  always @(posedge gclk) r <= d ^ cnt;          // only when load
  always @(posedge clk) if (rst) cnt <= 0; else cnt <= cnt + 1;
  assign q = r;
  assign c = cnt;
endmodule
"""

GATES = {"ICG": {"clock": "CLK", "enable": ["EN", "SE"], "gated": "GCLK"}}


def _design(tmp_path: Path, text: str) -> config.Design:
    src = tmp_path / "cg.v"
    src.write_text(ICG + text, encoding="utf-8")
    d = config.from_files("cg", [str(src)])
    d.clock, d.reset, d.reset_active_low, d.clock_gates = "clk", "rst", False, GATES
    return d


@needs_tools
def test_gated_register_matches_iverilog(tmp_path):
    design = _design(tmp_path, DESIGN)
    model = ir.build(elaborate(design, tmp_path / "y"), design)
    assert any("clock gate u_cg" in a for a in model.assumptions)
    assert not model.inputs or all("ICG" not in s.origin for s in model.inputs)  # not a blackbox
    result = difftest.difftest(design, model, 400, 3, tmp_path / "d")
    assert result.ok, result.render()


@needs_tools
def test_gated_clock_as_data_rejected(tmp_path):
    text = DESIGN.replace("assign c = cnt;", "assign c = {7'b0, gclk};")
    design = _design(tmp_path, text)
    with pytest.raises(Unsupported, match="gated clock"):
        ir.build(elaborate(design, tmp_path / "y"), design)


@needs_tools
def test_undeclared_gate_is_two_clock_domains(tmp_path):
    design = _design(tmp_path, DESIGN)
    design.clock_gates = {}
    with pytest.raises(Unsupported):
        ir.build(elaborate(design, tmp_path / "y"), design)
