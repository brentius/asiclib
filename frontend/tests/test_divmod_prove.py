"""Division, modulo and signed shift amounts in a proved cone: the BTOR2
emitter encodes them (they used to be `Unsupported`), and the Lean re-proof
sees through `Cells.div`/`mod`/`divfloor`/`modfloor` via the `cells_bv`
rewrites in `ASIClib.Equiv` (`div_u_ge`, `div_s`, ...).

These run Yosys, pono and Lean, so they are skipped when a tool is missing.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import btor, config, invariant, ir, tools
from asiclib.yosys import elaborate

needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "pono", "lake")),
    reason="needs yosys, pono and lake")

needs_yosys = pytest.mark.skipif(tools.find("yosys") is None, reason="needs yosys")

# A modulo-N counter kept in range with `%`, and quotient/remainder identities.
# %(n)d is the modulus; %(bad)s optionally breaks the range assertion.
UNSIGNED_V = """
module umod (input clk, input [7:0] d, input [3:0] k, output [3:0] q);
  reg [3:0] c;
  initial c = 0;
  always @(posedge clk) c <= (c + 4'd1) %% 4'd%(n)d;
  assign q = c;
  wire [7:0] quo = d / k;
  wire [7:0] rem = d %% k;
  always @* begin
    assert (c < 4'd%(bound)d);
    if (k != 0) assert (quo * k + rem == d);
    if (k != 0) assert (rem < k);
    if (k == 0) assert (quo == 0);
  end
endmodule
"""

# Signed division truncates toward zero and the remainder takes the dividend's
# sign; the quotient output is wider than both operands.
SIGNED_V = """
module sdivm (input clk, input signed [5:0] a, input signed [3:0] b, output signed [9:0] q);
  reg signed [5:0] r;
  initial r = 0;
  always @(posedge clk) r <= a;
  wire signed [9:0] quo = r / b;
  wire signed [5:0] rem = r % b;
  assign q = quo;
  always @* begin
    if (b != 0) assert (quo * b + rem == r);
    if (b != 0 && r >= 0) assert (rem >= 0);
    if (b != 0 && r < 0) assert (rem <= 0);
  end
endmodule
"""

# An indexed part-select with a signed base is `$shiftx` with a signed amount
# (a negative base shifts left; bits from outside `r` are x, chosen 0).
SIGNED_SHIFT_V = """
module sshift (input clk, input [7:0] d, input signed [3:0] k, output [3:0] q);
  reg [7:0] r;
  initial r = 0;
  always @(posedge clk) r <= d;
  wire [3:0] y = r[k +: 4];
  wire [15:0] wide = {8'd0, r};
  assign q = y;
  always @* begin
    if (k >= 0 && k <= 4) assert (y == wide[k[2:0] +: 4]);
    if (k == -1) assert (y == {r[2:0], 1'b0});
    if (k == -2) assert (y == {r[1:0], 2'b0});
  end
endmodule
"""


def _model(tmp_path: Path, top: str, text: str) -> ir.Model:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{top}.sv"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(src)])
    design.clock = "clk"
    return ir.build(elaborate(design, tmp_path / "yosys"), design)


@needs_yosys
def test_divmod_has_btor2_form(tmp_path):
    model = _model(tmp_path, "umod", UNSIGNED_V % {"n": 10, "bound": 10})
    text = btor.emit(model)
    assert "udiv" in text and "urem" in text


@needs_tools
def test_unsigned_divmod_proves(tmp_path):
    model = _model(tmp_path, "umod", UNSIGNED_V % {"n": 10, "bound": 10})
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_unsigned_mod_counter_out_of_range_refuted(tmp_path):
    model = _model(tmp_path, "umod", UNSIGNED_V % {"n": 10, "bound": 9})
    result = invariant.prove(model, tmp_path / "w")
    assert result.status == "refuted", result.render()


@needs_tools
def test_signed_divmod_proves(tmp_path):
    model = _model(tmp_path, "sdivm", SIGNED_V)
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_signed_shift_amount_proves(tmp_path):
    model = _model(tmp_path, "sshift", SIGNED_SHIFT_V)
    signed = [n for n in model.nodes if n.op == "shift" and n.args[1] or n.op == "shiftx" and n.args[0]]
    assert signed, sorted({n.op for n in model.nodes})
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()


# Mixed-width comparison and right shift with no division: `$lt` on 8 and 4 bits
# and a `$shr` whose output is wider than `A` used to leave `setWidth (max 8 4)`,
# which `bv_decide` abstracts (LEAN FAILED on a correct design).
MIXED_WIDTH_V = """
module mixed (input clk, input [7:0] d, input [3:0] k, output [11:0] q);
  reg [7:0] r;
  initial r = 0;
  always @(posedge clk) r <= d;
  wire [11:0] s = r >> k;
  assign q = s;
  always @* begin
    if (r < k) assert (r[7:4] == 4'd0);
    assert (s[11:8] == 4'd0);
    if (k == 0) assert (s == {4'd0, r});
  end
endmodule
"""


@needs_tools
def test_mixed_width_compare_and_shift_proves(tmp_path):
    model = _model(tmp_path, "mixed", MIXED_WIDTH_V)
    result = invariant.prove(model, tmp_path / "w")
    assert result.ok, result.render()
