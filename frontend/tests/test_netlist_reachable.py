"""RTL ≡ netlist on *reachable* states (M5): what synthesis merged or re-encoded.

Two things that synthesis does break the all-states step lemma, and both are
true only on reachable states:

- **Merged duplicate registers.** The RTL has two identical reset synchronisers;
  synthesis merges each pair into one flop. The state map maps the merged flop
  to one copy, but the netlist logic it drives belongs to the other copy, so the
  step lemma needs the copies to be equal: a register-correspondence invariant.
  `match_flops` proposes the equalities (they hold on the whole value trace),
  Houdini with Lean as the oracle keeps the inductive ones, and the proof states
  the step lemmas under `inv s = true`, proving `rtl_eq_netlist` from `init`.
- **FSM re-encoding.** LibreLane's `FSM_RECODE` turns a binary state into
  one-hot flops that keep the RTL bit names (`st[0]`, ...). The name match is
  wrong (they are decoders `st == k`); the value trace rejects it and the flop is
  matched to the decoder instead.

The netlists below are hand-written on `examples/lib/demo.lib`, so the tests are
self-contained.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, netlist_eq, tools

REPO = Path(__file__).resolve().parents[2]
LIB = REPO / "examples" / "lib" / "demo.lib"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")


# Two identical reset synchronisers, each m -> s (the second stage). A netlist
# that merged each pair into one flop keeps the top m's name and the config s's
# name, and drives the x/z flops from the merged second stage.
MERGE_RTL = """
module merge(input clk, input d, output q, output y);
  reg m1, s1, m2, s2, x, z;
  always @(posedge clk) begin
    m1 <= 1'b1;
    s1 <= m1;
    m2 <= 1'b1;
    s2 <= m2;
    x <= s1 & d;
    z <= s2 & d;
  end
  assign q = x;
  assign y = z;
endmodule
"""

MERGE_GL = """
module merge(clk, d, q, y);
  input clk;
  input d;
  output q;
  output y;
  wire xd, zd;
  DFFRx1 fm (.CLK(clk), .D(1'b1), .RN(1'b1), .Q(m1));
  DFFRx1 fs (.CLK(clk), .D(m1), .RN(1'b1), .Q(s2));
  AND2x1 ax (.A(s2), .B(d), .Y(xd));
  DFFRx1 fx (.CLK(clk), .D(xd), .RN(1'b1), .Q(x));
  AND2x1 az (.A(s2), .B(d), .Y(zd));
  DFFRx1 fz (.CLK(clk), .D(zd), .RN(1'b1), .Q(z));
  assign q = x;
  assign y = z;
endmodule
"""

# A 3-bit binary FSM over five states; the netlist is its one-hot recode, with
# the flops keeping the RTL names st[0] ... st[4] (each is `st == k`). State 0's
# flop is stored inverted (a Q -> inverter -> st[0]) so that its power-on value,
# 0, is the decoder's 1: the one-hot netlist then starts one-hot, as the RTL does.
FSM_RTL = """
module fsm3(input clk, input [1:0] d, output q, output r);
  reg [2:0] st;
  always @(posedge clk) begin
    case (st)
      3'd0: st <= (d == 2'd0) ? 3'd4 : 3'd1;
      3'd1: st <= 3'd0;
      3'd2: st <= 3'd3;
      3'd3: st <= 3'd1;
      3'd4: st <= 3'd2;
      default: st <= 3'd0;
    endcase
  end
  assign q = (st == 3'd3);
  assign r = (st == 3'd1);
endmodule
"""

FSM_GL = """
module fsm3(clk, d, q, r);
  input clk;
  input [1:0] d;
  output q;
  output r;
  wire [4:0] st;
  wire st0n, o01, o23, oall, none, nd0, nd1, dz, dnz, t1, t4, e0t, e0n;
  wire e1, e2, e3, e4;
  DFFRx1 f0 (.CLK(clk), .D(e0n), .RN(1'b1), .Q(st0n));
  INVx1 i0 (.A(st0n), .Y(st[0]));
  DFFRx1 f1 (.CLK(clk), .D(e1), .RN(1'b1), .Q(st[1]));
  DFFRx1 f2 (.CLK(clk), .D(e2), .RN(1'b1), .Q(st[2]));
  DFFRx1 f3 (.CLK(clk), .D(e3), .RN(1'b1), .Q(st[3]));
  DFFRx1 f4 (.CLK(clk), .D(e4), .RN(1'b1), .Q(st[4]));
  OR2x1 o1 (.A(st[0]), .B(st[1]), .Y(o01));
  OR2x1 o2 (.A(st[2]), .B(st[3]), .Y(o23));
  OR2x1 o3 (.A(o01), .B(o23), .Y(oall));
  NOR2x1 n1g (.A(oall), .B(st[4]), .Y(none));
  OR2x1 e0g (.A(none), .B(st[1]), .Y(e0t));
  INVx1 i1 (.A(e0t), .Y(e0n));
  NOR2x1 dzg (.A(d[0]), .B(d[1]), .Y(dz));
  OR2x1 dnzg (.A(d[0]), .B(d[1]), .Y(dnz));
  AND2x1 t1g (.A(st[0]), .B(dnz), .Y(t1));
  OR2x1 e1g (.A(t1), .B(st[3]), .Y(e1));
  assign e2 = st[4];
  assign e3 = st[2];
  AND2x1 t4g (.A(st[0]), .B(dz), .Y(t4));
  assign e4 = t4;
  assign q = st[3];
  assign r = st[1];
endmodule
"""

# A netlist that really is different: the same decoders, but q reads st[1].
FSM_GL_BAD = FSM_GL.replace("  assign q = st[3];", "  assign q = st[1];")


def _design(tmp_path: Path, name: str, rtl: str, gl: str) -> config.Design:
    rtl_path = tmp_path / f"{name}.v"
    rtl_path.write_text(rtl, encoding="utf-8")
    net = tmp_path / f"{name}_gl.v"
    net.write_text(gl, encoding="utf-8")
    d = config.from_files(name, [str(rtl_path)])
    d.netlist = [net]
    d.liberty = [LIB]
    return d


@needs_tools
def test_merged_registers_need_reachable_state_invariant(tmp_path):
    design = _design(tmp_path, "merge", MERGE_RTL, MERGE_GL)
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    # the merged flops are mapped to the top m and the config s, and the other
    # copies are equal to them only on reachable states (Yosys aliases the
    # x/z registers with the output ports q/y)
    assert sorted(m.reg for m in matches) == ["m1", "q", "s2", "y"]
    assert {"m1", "s2"} <= {m.reg for m in matches}
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "def inv (s :" in text and "BoundedRefines.ofInv" in text
    assert "inv_init" in text and "inv_step" in text
    # and each step lemma is stated under the invariant
    assert "inv s = true →" in text


@needs_tools
def test_merged_registers_with_grouped_step_lemmas(tmp_path, monkeypatch):
    """A large netlist proves its registers `GROUP` at a time; the invariant
    must be threaded through the group lemma's projections."""
    from asiclib import cuts
    monkeypatch.setattr(cuts, "GROUP_ABOVE", 0)  # force the grouped path
    design = _design(tmp_path, "merge", MERGE_RTL, MERGE_GL)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "next_group0" in text and "fun h =>" in text


@needs_tools
def test_fsm_recoding_matches_decoders(tmp_path):
    design = _design(tmp_path, "fsm3", FSM_RTL, FSM_GL)
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    decoders = sorted(m.decoder[1] for m in matches if m.decoder is not None)
    assert decoders == [0, 1, 2, 3, 4]
    assert {m.decoder[0] for m in matches if m.decoder is not None} == {"st"}
    # every decoder is a function of the RTL state, not a register bit
    assert all(m.net is None for m in matches)


@needs_tools
def test_different_netlist_fails(tmp_path):
    design = _design(tmp_path, "fsm3", FSM_RTL, FSM_GL_BAD)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert not result.ok
    assert "FAILED" in result.render()
