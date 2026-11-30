"""The generated model against iverilog: per cell kind, per design, and a mutant.

These run Yosys, Lean and iverilog, so they are skipped when a tool is missing.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, difftest, ir, tools
from asiclib.errors import Unsupported
from asiclib.ir import Node
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
    reason="needs yosys, iverilog and lake")

# Every combinational cell kind the emitter accepts, at mixed widths and
# signedness (Verilog's own rules decide; Yosys must agree with iverilog).
CELLS_V = r"""
module cells (
  input [4:0] a, input [2:0] b, input signed [4:0] sa, input signed [2:0] sb,
  input c, input [7:0] d, input signed [7:0] sd, input [1:0] sel,
  output [6:0] y_add, output signed [6:0] y_adds, output [3:0] y_sub, output signed [9:0] y_subs,
  output [7:0] y_mul, output signed [9:0] y_muls, output [6:0] y_neg, output signed [6:0] y_negs,
  output [6:0] y_not, output signed [6:0] y_nots,
  output [5:0] y_and, output signed [6:0] y_or, output [4:0] y_xor, output [5:0] y_xnor,
  output [6:0] y_mixed,
  output y_rand, output y_ror, output y_rxor, output y_rxnor, output [2:0] y_lnot,
  output y_land, output y_lor,
  output y_lt, output y_lts, output [3:0] y_le, output y_ges, output y_gts, output y_eq,
  output y_nes, output y_eqx,
  output [9:0] y_shl, output [7:0] y_shr, output signed [7:0] y_sshr, output signed [9:0] y_sshl,
  output signed [5:0] y_sshr2, output [7:0] y_shl_big,
  output [2:0] y_part, output [1:0] y_part2, output y_bit, output signed [3:0] y_spart,
  output [7:0] y_mux, output reg [7:0] y_case, output reg [4:0] y_case2,
  output [10:0] y_cat, output [11:0] y_nest
);
  assign y_add = a + b;
  assign y_adds = sa + sb;
  assign y_sub = a - d;
  assign y_subs = sa - sd;
  assign y_mul = a * b;
  assign y_muls = sa * sb;
  assign y_neg = -a;
  assign y_negs = -sb;
  assign y_not = ~b;
  assign y_nots = ~sb;
  assign y_and = a & d;
  assign y_or = sa | sb;
  assign y_xor = a ^ sb;
  assign y_xnor = a ~^ b;
  assign y_mixed = sa + b;
  assign y_rand = &a;
  assign y_ror = |b;
  assign y_rxor = ^d;
  assign y_rxnor = ~^d;
  assign y_lnot = !a;
  assign y_land = a && b;
  assign y_lor = a || c;
  assign y_lt = a < b;
  assign y_lts = sa < sb;
  assign y_le = a <= d;
  assign y_ges = sa >= sd;
  assign y_gts = sa > sb;
  assign y_eq = a == b;
  assign y_nes = sa != sb;
  assign y_eqx = a === d;
  assign y_shl = d << b;
  assign y_shr = d >> b;
  assign y_sshr = sd >>> b;
  assign y_sshl = sd <<< b;
  assign y_sshr2 = sa >>> sel;
  assign y_shl_big = a << d;
  assign y_part = d[b +: 3];
  assign y_part2 = d[sel*2 +: 2];
  assign y_bit = d[b];
  assign y_spart = sd[sel +: 4];
  assign y_mux = c ? a : d;
  always @* begin
    case (sel)
      2'd0: y_case = a;
      2'd1: y_case = b;
      2'd2: y_case = d;
      default: y_case = 8'h5a;
    endcase
    casez ({c, sel})
      3'b1??: y_case2 = 5'd1;
      3'b01?: y_case2 = a;
      3'b001: y_case2 = 5'd7;
      default: y_case2 = b;
    endcase
  end
  assign y_cat = {a, b, {3{c}}};
  assign y_nest = (a + b) * sel - (d >> 1) + {sd[3:0], a[1]};
endmodule
"""

SEQ_V = r"""
module seq (
  input clk, input rst, input we, input [3:0] wa, input [7:0] wd, input [3:0] ra,
  input [3:0] be, input [7:0] din,
  output [7:0] rd, output reg [7:0] rq, output reg [3:0] cnt, output reg [7:0] acc
);
  reg [7:0] m [0:15];
  initial cnt = 4'd5;
  always @(posedge clk) begin
    if (we) m[wa] <= wd;
    rq <= m[ra];
    cnt <= cnt + 4'd3;
    if (rst) acc <= 8'h11;
    else if (be[0]) acc <= acc + din;
  end
  assign rd = m[ra];
endmodule
"""

NEG_V = r"""
module neg (input clk, input arst, input [3:0] d, input [1:0] a, input we,
            output reg [3:0] q, output [3:0] qn, output [3:0] rd);
  reg [3:0] m [0:3];
  always @(negedge clk or posedge arst)
    if (arst) q <= 4'ha; else q <= q ^ d;
  always @(negedge clk) if (we) m[a] <= d;
  assign qn = ~q;
  assign rd = m[a];
endmodule
"""


def _design(tmp_path: Path, top: str, text: str, **kw) -> config.Design:
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(src)], [])
    for k, v in kw.items():
        setattr(design, k, v)
    return design


def _run(design: config.Design, tmp_path: Path, cycles: int = 300, seed: int = 7):
    model = ir.build(elaborate(design, tmp_path / "yosys"), design)
    return model, difftest.difftest(design, model, cycles, seed, tmp_path / "diff")


@needs_tools
def test_every_cell_kind(tmp_path):
    model, result = _run(_design(tmp_path, "cells", CELLS_V), tmp_path, cycles=400)
    kinds = {n.op for n in model.nodes}
    for op in ("add", "sub", "mul", "neg", "not", "and", "or", "xor", "xnor", "reduceAnd",
               "reduceOr", "reduceXor", "reduceXnor", "logicNot", "logicAnd", "logicOr", "lt",
               "le", "ge", "gt", "eq", "ne", "shl", "shr", "sshr", "shiftx", "mux", "pmux"):
        assert op in kinds, f"{op} not exercised"
    assert result.ok, result.render()
    # only the out-of-range part select reads x (the model's recorded $shiftx choice)
    assert result.wild_outputs <= {"y_part"}, result.render()


@needs_tools
def test_memory_counter_sync_reset(tmp_path):
    design = _design(tmp_path, "seq", SEQ_V, reset="rst", reset_active_low=False)
    model, result = _run(design, tmp_path)
    assert model.memories and any("rd" in v.name for v in model.states)
    assert result.ok, result.render()


@needs_tools
def test_negedge_async_reset(tmp_path):
    design = _design(tmp_path, "neg", NEG_V, reset="arst", reset_active_low=False)
    model, result = _run(design, tmp_path)
    assert model.negedge and model.memories
    assert result.ok, result.render()


@needs_tools
def test_uart_example(tmp_path):
    design = config.load(REPO / "examples" / "uart_tx" / "design.toml")
    _, result = _run(design, tmp_path, cycles=1000)
    assert result.ok, result.render()


@needs_tools
def test_mutant_is_caught(tmp_path):
    """Swap one `sub` for an `add`: difftest must disagree."""
    design = config.load(REPO / "examples" / "uart_tx" / "design.toml")
    model = ir.build(elaborate(design, tmp_path / "yosys"), design)
    for k, node in enumerate(model.nodes):
        if node.op == "sub":
            model.nodes[k] = Node(node.name, node.width, "add", node.args, node.origin)
            break
    else:
        pytest.fail("no sub node")
    model.__post_init__()
    result = difftest.difftest(design, model, 400, 3, tmp_path / "diff")
    assert not result.ok


@needs_tools
@pytest.mark.parametrize("text, message", [
    ("module t(input clk, input set, input reset, input d, output reg q);"
     " always @(posedge clk or posedge set or posedge reset)"
     "   if (set) q <= 1'b1; else if (reset) q <= 1'b0; else q <= d; endmodule",
     r"cell kind \$dffsr is not modelled"),
    ("module t(input c1, input c2, input d, output reg q, output reg r);"
     " always @(posedge c1) q <= d; always @(posedge c2) r <= d; endmodule", "clock"),
    ("module t(input a, output y); wire w; assign w = ~(w & a); assign y = w; endmodule",
     "loop"),
])
def test_rejections(tmp_path, text, message):
    design = _design(tmp_path, "t", text)
    with pytest.raises(Unsupported, match=message):
        ir.build(elaborate(design, tmp_path / "yosys"), design)


@needs_tools
@pytest.mark.parametrize("which", ["cells", "seq", "neg", "uart"])
def test_chunked_cones(tmp_path, monkeypatch, which):
    """Large cones are split into chunk defs joined by carry structures; force
    tiny chunks so every design here takes that path, and difftest it."""
    from asiclib import emit_lean
    monkeypatch.setattr(emit_lean, "CHUNK_LETS", 3)
    if which == "uart":
        design = config.load(REPO / "examples" / "uart_tx" / "design.toml")
    else:
        text, kw = {"cells": (CELLS_V, {}),
                    "seq": (SEQ_V, {"reset": "rst", "reset_active_low": False}),
                    "neg": (NEG_V, {"reset": "arst", "reset_active_low": False})}[which]
        design = _design(tmp_path, which, text, **kw)
    model, result = _run(design, tmp_path, cycles=300)
    assert "Chunk1" in emit_lean.emit(model)
    assert result.ok, result.render()
