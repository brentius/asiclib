"""`^vec` / `~^vec` in a proved cone: the Lean re-proof must see through
`Cells.reduceXor` / `reduceXnor` (`cells_bv` rewrites in `ASIClib.Equiv`), not
treat them as opaque atoms (which used to end in LEAN FAILED).

These run Yosys, pono and Lean, so they are skipped when a tool is missing.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, invariant, ir, tools
from asiclib.yosys import elaborate

needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "pono", "lake")),
    reason="needs yosys, pono and lake")

# Two registers always loaded with the same value: their parities agree. The
# checker's invariant is `a == b`; the assertion's cone is `^a == ^b`, which Lean
# only closes if it can unfold the XOR reduction.
SAME_PARITY_V = """
module same (input clk, input [%(w)d:0] d, output [%(w)d:0] qa, output [%(w)d:0] qb);
  reg [%(w)d:0] a, b;
  initial begin a = 0; b = 0; end
  always @(posedge clk) begin a <= d; b <= d; end
  assign qa = a; assign qb = b;
  always @* begin
    assert (^a == ^b);
    assert (~^a == ~^b);
  end
endmodule
"""

# A Gray code of n has parity n[0]. %s is the Gray register's next value.
GRAY_V = """
module gray (input clk, input en, output [3:0] g);
  reg [3:0] bin, gr;
  initial begin bin = 0; gr = 0; end
  always @(posedge clk) if (en) begin
    bin <= bin + 4'd1;
    gr <= %s;
  end
  assign g = gr;
  always @* assert (^gr == bin[0]);
endmodule
"""
GRAY_OK = "(bin + 4'd1) ^ ((bin + 4'd1) >> 1)"
GRAY_BAD = "(bin + 4'd1) ^ ((bin + 4'd1) << 1)"


def _model(tmp_path: Path, top: str, text: str) -> ir.Model:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(src)])
    design.clock = "clk"
    return ir.build(elaborate(design, tmp_path / "yosys"), design)


@needs_tools
@pytest.mark.parametrize("width", [8, 64])
def test_parity_of_equal_registers_proves(tmp_path, width):
    model = _model(tmp_path, "same", SAME_PARITY_V % {"w": width - 1})
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_gray_counter_parity_proves(tmp_path):
    model = _model(tmp_path, "gray", GRAY_V % GRAY_OK)
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_broken_gray_counter_refuted(tmp_path):
    model = _model(tmp_path, "gray", GRAY_V % GRAY_BAD)
    result = invariant.prove(model, tmp_path / "w")
    assert result.status == "refuted", result.render()
