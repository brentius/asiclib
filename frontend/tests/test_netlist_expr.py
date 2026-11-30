"""A netlist flop holding an RTL expression, not an RTL register bit.

Synthesis can slide a register through combinational logic (LibreLane does it
through ROM lookups): the RTL has a wire `g = table[c]` and the netlist has a
flop holding `g`, so the flop is a *function of the RTL state*. `match_flops`
finds the input-free RTL net behind the flop's name, checks it against the
value trace, and `generate` gives `abs` the Lean expression for it. The Lean
step lemma stays the authority: a wrong function is rejected by the proof.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, netlist_eq, tools
from asiclib.errors import ASIClibError

REPO = Path(__file__).resolve().parents[2]
LIB = REPO / "examples" / "lib" / "demo.lib"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")

# `g` is a table (a ROM lookup): netlist flops fg0/fg1 hold `g` itself, their D
# inputs are `g` of the *next* `c` (`d`), exactly as retiming across the ROM
# leaves them. The `c` flops stay for the other uses of `c`.
RTL = """
module romflop(input clk, input [1:0] d, output [1:0] q, output [1:0] c_out);
  reg [1:0] c;
  wire [1:0] g;
  assign g[0] = c[0] | c[1];
  assign g[1] = c[0] & ~c[1];
  always @(posedge clk) c <= d;
  assign q = g;
  assign c_out = c;
endmodule
"""

GL = """
module romflop(clk, d, q, c_out);
  input clk;
  input [1:0] d;
  output [1:0] q;
  output [1:0] c_out;
  wire [1:0] g;
  wire ng0, nc1, ng1;
  DFFRx1 fc0 (.CLK(clk), .D(d[0]), .RN(1'b1), .Q(c_out[0]));
  DFFRx1 fc1 (.CLK(clk), .D(d[1]), .RN(1'b1), .Q(c_out[1]));
  OR2x1 og (.A(d[0]), .B(d[1]), .Y(ng0));
  INVx1 iv (.A(d[1]), .Y(nc1));
  AND2x1 ag (.A(d[0]), .B(nc1), .Y(ng1));
  DFFRx1 fg0 (.CLK(clk), .D(ng0), .RN(1'b1), .Q(g[0]));
  DFFRx1 fg1 (.CLK(clk), .D(ng1), .RN(1'b1), .Q(g[1]));
  assign q = g;
endmodule
"""

# fg0's D is a wrong function of `d` (and so of the next `c`): no RTL net or
# register has its values, so matching must fail closed.
GL_WRONG = GL.replace("OR2x1 og (.A(d[0]), .B(d[1]), .Y(ng0));",
                      "XNOR2x1 og (.A(d[0]), .B(d[1]), .Y(ng0));")


def _design(tmp_path: Path, gl: str = GL) -> config.Design:
    rtl = tmp_path / "romflop.v"
    rtl.write_text(RTL, encoding="utf-8")
    net = tmp_path / "romflop_gl.v"
    net.write_text(gl, encoding="utf-8")
    d = config.from_files("romflop", [str(rtl)])
    d.netlist = [net]
    d.liberty = [LIB]
    return d


@needs_tools
def test_flop_holding_an_rtl_expression(tmp_path):
    design = _design(tmp_path)
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    assert sorted(m.via for m in matches if m.net is not None) == ["g[0]", "g[1]"]
    assert not any(m.inverted for m in matches)
    # the register flops still match by name, and the expression flops are not
    # smuggled in as register bits
    assert sorted(m.reg for m in matches if m.net is None) == ["c", "c"]


@needs_tools
def test_named_expression_precedes_indistinguishable_register(tmp_path):
    design = _design(tmp_path)
    # With d[1] held low, both lookup outputs agree with c[0] on the whole
    # trace. They are different functions of c when d[1] can change.
    design.netlist_stimulus = tmp_path / "stimulus.txt"
    design.netlist_stimulus.write_text("d\n" + "0\n1\n" * 8, encoding="utf-8")
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert sorted(m.via for m in matches if m.defname) == ["g[0]", "g[1]"]
    assert result.ok, result.render()


@needs_tools
def test_wrong_function_fails_closed(tmp_path):
    design = _design(tmp_path, GL_WRONG)
    with pytest.raises(ASIClibError, match="matches no RTL register"):
        netlist_eq.prove(design, tmp_path / "w")


@needs_tools
def test_wrong_expression_map_is_rejected_by_lean(tmp_path):
    """The value trace only proposes the map. Here the match is corrupted to a
    plain RTL bit after matching: the Lean step lemma must reject it."""
    design = _design(tmp_path)
    rtl, rtl_net, gate, gate_net = netlist_eq.build_pair(design, None, tmp_path / "w")
    matches = netlist_eq.match_flops(rtl, rtl_net, gate, gate_net, design, tmp_path / "w")
    expr = next(m for m in matches if m.net is not None)
    expr.net, expr.defname, expr.init, expr.reg, expr.bit, expr.inverted = None, None, None, "c", 0, False
    _, result = netlist_eq.prove(design, tmp_path / "w2", matches=matches)
    assert not result.ok
