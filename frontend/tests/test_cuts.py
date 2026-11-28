"""Cuts (M3): composed models, `composed_eq_flat`, and its failure on a mutant.

These run Yosys and Lean (and iverilog for the difftests), so they are
skipped when a tool is missing.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, cuts, difftest, emit_lean, tools
from asiclib.cli import main
from asiclib.errors import Unsupported
from asiclib.ir import Node

REPO = Path(__file__).resolve().parents[2]
ACC = REPO / "examples" / "acc_pair" / "design.toml"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
    reason="needs yosys, iverilog and lake")

# Nested cuts, two parameterisations of one module, a Moore cut, a memory in a
# cut, a cut below a flattened module, unconnected outputs (dead logic in the
# composed model only), and a constant input folded away in the flat netlist.
HIER_V = r"""
module leaf #(parameter W = 4) (input clk, input [W-1:0] a, output reg [W-1:0] y);
  always @(posedge clk) y <= y + a;
endmodule
module ram (input clk, input we, input [2:0] wa, input [2:0] ra, input [7:0] wd,
            output [7:0] rd, output reg [7:0] last);
  reg [7:0] mem [0:7];
  always @(posedge clk) begin if (we) mem[wa] <= wd; last <= mem[ra]; end
  assign rd = mem[ra];
endmodule
module mid (input clk, input [3:0] a, output [3:0] y, output [5:0] z);
  leaf #(.W(4)) l0 (.clk(clk), .a(a), .y(y));
  leaf #(.W(6)) l1 (.clk(clk), .a({2'b0, a}), .y(z));
endmodule
module plain (input clk, input [3:0] a, output [3:0] y);
  mid m (.clk(clk), .a(a ^ 4'h5), .y(y), .z());
endmodule
module top (input clk, input [3:0] a, input we, input [7:0] wd,
            output [3:0] y, output [3:0] y2, output [7:0] rd, output [7:0] last);
  plain p (.clk(clk), .a(a), .y(y));
  mid m2 (.clk(clk), .a(4'h3), .y(y2), .z());
  ram r (.clk(clk), .we(we), .wa(a[2:0]), .ra(y[2:0]), .wd(wd), .rd(rd), .last(last));
endmodule
"""


def _hier(tmp_path: Path) -> config.Design:
    src = tmp_path / "hier.v"
    src.write_text(HIER_V, encoding="utf-8")
    design = config.from_files("top", [str(src)])
    design.cuts = ["leaf", "mid", "ram"]
    return design


@needs_tools
def test_acc_pair_proves(tmp_path):
    result = cuts.prove(config.load(ACC), tmp_path)
    assert result.ok, result.render()
    assert result.registers == 5


@needs_tools
def test_hierarchy_proves_and_agrees(tmp_path):
    design = _hier(tmp_path)
    flat, comp = cuts.build_both(design, workdir=tmp_path / "y")
    assert {m.top for m in comp.submodels()} >= {"mid", "ram"}
    assert len([m for m in comp.submodels() if "leaf" in m.top]) == 2   # W=4 and W=6
    assert any(m.moore() for m in comp.submodels())
    assert any(m.memories for m in comp.submodels())
    result = cuts.check_bundle(cuts.generate(flat, comp, "T.Hier"), tmp_path / "lean")
    assert result.ok, result.render()
    agree = difftest.difftest(design, comp, 300, 5, tmp_path / "diff")
    assert agree.ok, agree.render()


@needs_tools
def test_mutant_composed_fails(tmp_path):
    """Swap the accumulator's adder for a subtractor in the *cut* only: the
    proof must fail, with a counterexample from `bv_decide`."""
    flat, comp = cuts.build_both(config.load(ACC), workdir=tmp_path / "y")
    sub = comp.instances[0].model
    for k, n in enumerate(sub.nodes):
        if n.op == "add":
            sub.nodes[k] = Node(n.name, n.width, "sub", n.args, n.origin)
            break
    else:
        pytest.fail("no add node in the cut")
    sub.__post_init__()
    result = cuts.check_bundle(cuts.generate(flat, comp, "T.Mut"), tmp_path / "lean")
    assert not result.ok
    assert "counterexample" in result.log


@needs_tools
def test_chunked_and_split(tmp_path, monkeypatch):
    """Tiny chunks and tiny structures: carry structures, `Part` structures and
    their ext lemmas all on the proof path."""
    monkeypatch.setattr(emit_lean, "CHUNK_LETS", 3)
    monkeypatch.setattr(emit_lean, "CHUNK", 2)
    result = cuts.prove(config.load(ACC), tmp_path)
    assert result.ok, result.render()


@needs_tools
def test_cut_rejections(tmp_path):
    src = tmp_path / "bb.v"
    src.write_text("module bb(input a, output y); endmodule\n"
                   "module c(input clk, input a, output y); bb u(.a(a), .y(y)); endmodule\n"
                   "module t(input clk, input a, output y); c k(.clk(clk), .a(a), .y(y)); endmodule\n",
                   encoding="utf-8")
    design = config.from_files("t", [str(src)])
    design.cuts, design.blackboxes = ["c"], ["bb"]
    with pytest.raises(Unsupported, match="contains blackboxes"):
        cuts.build_both(design, workdir=tmp_path / "y")


@needs_tools
def test_checked_in_cut_models_are_fresh(tmp_path):
    """`lean/ASIClibTest/Gen/AccPair*.lean` are exactly what `asiclib gen` emits."""
    root = tmp_path / "lean"
    out = root / "ASIClibTest" / "Gen" / "AccPair.lean"
    assert main(["gen", str(ACC), "-o", str(out)]) == 0
    checked = REPO / "lean" / "ASIClibTest" / "Gen"
    for name in ("AccPair.lean", "AccPairCut.lean", "AccPairCutEq.lean", "AccPair.manifest.json"):
        assert (out.parent / name).read_text(encoding="utf-8") == (checked / name).read_text(encoding="utf-8"), name


@needs_tools
def test_grouped_register_lemmas(tmp_path, monkeypatch):
    """Large models prove registers in groups sharing one reduction."""
    monkeypatch.setattr(cuts, "GROUP_ABOVE", 1)
    monkeypatch.setattr(cuts, "GROUP", 2)
    result = cuts.prove(config.load(ACC), tmp_path)
    assert result.ok, result.render()
