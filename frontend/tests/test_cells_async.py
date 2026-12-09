"""Flip-flops with asynchronous set/clear or load, and set/reset latches.

`$dffsr`/`$dffsre` (per-bit SET/CLR, clear over set), `$aldff`/`$aldffe`
(ALOAD/AD), `$dlatchsr` and `$sr` are lowered in the IR onto the existing
nodes: the asynchronous controls are level-sensitive and sampled with the
inputs, like an `$adff`'s reset (Yosys `async2sync`), and the set/reset latches
are general latches. Each design is checked by difftest against iverilog with
random stimulus that toggles the asynchronous controls, by `prove` of an
embedded assertion that depends on the asynchronous behaviour (with the Lean
re-proof), and by `rtl_equiv` (latches are skipped there, as `$dlatch` is).

Most designs are RTL that `proc` turns into these cells. The cells it never
produces (`$sr`, `$dlatchsr`, and `$dffsr` with a set and a clear asserted
together at the cell) are instantiated directly, read with `read_verilog
-icells` (patched in for the test); iverilog gets a copy of their `simlib.v`
model, which Yosys never reads (`YOSYS` is defined there). Assertions are
Yosys-only too, so an iverilog glitch within a time step never prints an
assertion failure.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, difftest, inventory, invariant, ir, rtl_equiv, tools, yosys
from asiclib.errors import Unsupported
from asiclib.ir import Node
from asiclib.yosys import elaborate

needs_sim = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
    reason="needs yosys, iverilog and lake")
needs_prove = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake", "pono")),
    reason="needs yosys, lake and pono")
needs_yosys = pytest.mark.skipif(tools.find("yosys") is None, reason="needs yosys")

# `techlibs/common/simlib.v` models of the instantiated cells, for iverilog only.
SIMLIB = r"""
`ifndef YOSYS
module \$dffsr (CLK, SET, CLR, D, Q);
parameter WIDTH = 0;
parameter CLK_POLARITY = 1'b1;
parameter SET_POLARITY = 1'b1;
parameter CLR_POLARITY = 1'b1;
input CLK;
input [WIDTH-1:0] SET, CLR, D;
output reg [WIDTH-1:0] Q;
wire pos_clk = CLK == CLK_POLARITY;
wire [WIDTH-1:0] pos_set = SET_POLARITY ? SET : ~SET;
wire [WIDTH-1:0] pos_clr = CLR_POLARITY ? CLR : ~CLR;
genvar i;
generate
  for (i = 0; i < WIDTH; i = i+1) begin:bitslices
    always @(posedge pos_set[i], posedge pos_clr[i], posedge pos_clk)
      if (pos_clr[i]) Q[i] <= 0;
      else if (pos_set[i]) Q[i] <= 1;
      else Q[i] <= D[i];
  end
endgenerate
endmodule

module \$dffsre (CLK, SET, CLR, EN, D, Q);
parameter WIDTH = 0;
parameter CLK_POLARITY = 1'b1;
parameter SET_POLARITY = 1'b1;
parameter CLR_POLARITY = 1'b1;
parameter EN_POLARITY = 1'b1;
input CLK, EN;
input [WIDTH-1:0] SET, CLR, D;
output reg [WIDTH-1:0] Q;
wire pos_clk = CLK == CLK_POLARITY;
wire [WIDTH-1:0] pos_set = SET_POLARITY ? SET : ~SET;
wire [WIDTH-1:0] pos_clr = CLR_POLARITY ? CLR : ~CLR;
genvar i;
generate
  for (i = 0; i < WIDTH; i = i+1) begin:bitslices
    always @(posedge pos_set[i], posedge pos_clr[i], posedge pos_clk)
      if (pos_clr[i]) Q[i] <= 0;
      else if (pos_set[i]) Q[i] <= 1;
      else if (EN == EN_POLARITY) Q[i] <= D[i];
  end
endgenerate
endmodule

module \$aldffe (CLK, ALOAD, AD, EN, D, Q);
parameter WIDTH = 0;
parameter CLK_POLARITY = 1'b1;
parameter EN_POLARITY = 1'b1;
parameter ALOAD_POLARITY = 1'b1;
input CLK, ALOAD, EN;
input [WIDTH-1:0] D;
input [WIDTH-1:0] AD;
output reg [WIDTH-1:0] Q;
wire pos_clk = CLK == CLK_POLARITY;
wire pos_aload = ALOAD == ALOAD_POLARITY;
always @(posedge pos_clk, posedge pos_aload) begin
  if (pos_aload) Q <= AD;
  else if (EN == EN_POLARITY) Q <= D;
end
endmodule

module \$dlatchsr (EN, SET, CLR, D, Q);
parameter WIDTH = 0;
parameter EN_POLARITY = 1'b1;
parameter SET_POLARITY = 1'b1;
parameter CLR_POLARITY = 1'b1;
input EN;
input [WIDTH-1:0] SET, CLR, D;
output reg [WIDTH-1:0] Q;
wire pos_en = EN == EN_POLARITY;
wire [WIDTH-1:0] pos_set = SET_POLARITY ? SET : ~SET;
wire [WIDTH-1:0] pos_clr = CLR_POLARITY ? CLR : ~CLR;
genvar i;
generate
  for (i = 0; i < WIDTH; i = i+1) begin:bitslices
    always @*
      if (pos_clr[i]) Q[i] = 0;
      else if (pos_set[i]) Q[i] = 1;
      else if (pos_en) Q[i] = D[i];
  end
endgenerate
endmodule

module \$sr (SET, CLR, Q);
parameter WIDTH = 0;
parameter SET_POLARITY = 1'b1;
parameter CLR_POLARITY = 1'b1;
input [WIDTH-1:0] SET, CLR;
output reg [WIDTH-1:0] Q;
wire [WIDTH-1:0] pos_set = SET_POLARITY ? SET : ~SET;
wire [WIDTH-1:0] pos_clr = CLR_POLARITY ? CLR : ~CLR;
genvar i;
generate
  for (i = 0; i < WIDTH; i = i+1) begin:bitslices
    always @*
      if (pos_clr[i]) Q[i] <= 0;
      else if (pos_set[i]) Q[i] <= 1;
  end
endgenerate
endmodule
`endif
"""

# RTL `proc` turns into `$dffsr`: set over an active-low clear in the RTL, per
# bit a set for one bit and a clear for the other, and an enable.
DFFSR_RTL = """
module dffsr_rtl (input clk, input s, input rn, input en, input [1:0] d, output reg [1:0] q);
  always @(posedge clk or posedge s or negedge rn)
    if (s) q <= 2'b10; else if (!rn) q <= 2'b01; else if (en) q <= d;
`ifdef YOSYS
  always @* if (s) assert (q == 2'b10);
  always @* if (!s && !rn) assert (q == 2'b01);
`endif
endmodule
"""

# Per-bit RTL: an active-high set under an active-low clear on each bit of `q`,
# an active-low set under an active-high clear on `q2`; a set and a clear can
# be asserted together (the RTL gives the clear priority).
DFFSR_BITS = """
module dffsr_bits (input clk, input [3:0] set, input [3:0] clrn, input [3:0] d,
                   input [1:0] setn, input [1:0] clr, output reg [3:0] q, output reg [1:0] q2);
  genvar i;
  generate
    for (i = 0; i < 4; i = i + 1) begin : g
      always @(posedge clk or posedge set[i] or negedge clrn[i])
        if (!clrn[i]) q[i] <= 1'b0; else if (set[i]) q[i] <= 1'b1; else q[i] <= d[i];
    end
    for (i = 0; i < 2; i = i + 1) begin : h
      always @(posedge clk or negedge setn[i] or posedge clr[i])
        if (clr[i]) q2[i] <= 1'b0; else if (!setn[i]) q2[i] <= 1'b1; else q2[i] <= q[i] ^ d[i + 2];
    end
  endgenerate
`ifdef YOSYS
  always @* assert ((q & ~clrn) == 4'b0);
  always @* assert (((set & clrn) & ~q) == 4'b0);
  always @* assert ((q2 & clr) == 2'b0);
  always @* assert (((~setn & ~clr) & ~q2) == 2'b0);
`endif
endmodule
"""

# The cell itself (`-icells`): an active-high set and an active-low clear on each
# bit, asserted together at the cell (simlib: the clear wins); and a second cell
# with the opposite polarities.
DFFSR_CELL = """
module dffsr_cell (input clk, input [3:0] set, input [3:0] clrn, input [3:0] d,
                   input [1:0] setn, input [1:0] clr, output [3:0] q, output [1:0] q2);
  \\$dffsr #(.WIDTH(4), .CLK_POLARITY(1'b1), .SET_POLARITY(1'b1), .CLR_POLARITY(1'b0))
    u (.CLK(clk), .SET(set), .CLR(clrn), .D(d), .Q(q));
  \\$dffsr #(.WIDTH(2), .CLK_POLARITY(1'b1), .SET_POLARITY(1'b0), .CLR_POLARITY(1'b1))
    u2 (.CLK(clk), .SET(setn), .CLR(clr), .D(q[1:0] ^ d[3:2]), .Q(q2));
`ifdef YOSYS
  always @* assert ((q & ~clrn) == 4'b0);           // a clear wins, even over a set
  always @* assert (((set & clrn) & ~q) == 4'b0);   // a set where nothing clears
  always @* assert ((q2 & clr) == 2'b0);
  always @* assert (((~setn & ~clr) & ~q2) == 2'b0);
`endif
endmodule
"""

ALDFF_RTL = """
module aldff_rtl (input clk, input al, input aln, input [3:0] ad, input en, input [3:0] d,
                  output reg [3:0] q, output reg [1:0] q2);
  always @(posedge clk or posedge al)
    if (al) q <= ad; else if (en) q <= d;
  always @(posedge clk or negedge aln)
    if (!aln) q2 <= ad[3:2]; else q2 <= q[1:0];
`ifdef YOSYS
  always @* if (al) assert (q == ad);
  always @* if (!aln) assert (q2 == ad[3:2]);
`endif
endmodule
"""

# Enables: `proc` gives `$dffsr`/`$aldff` behind an enable mux; `opt_dff` folds
# the mux into `$dffsre`/`$aldffe` (`test_enable_cells_reach_the_ir`).
ENABLE_RTL = """
module en_rtl (input clk, input s, input c, input en, input [2:0] d,
               input al, input [2:0] ad, input enn, output reg [2:0] q, output reg [2:0] p);
  always @(posedge clk or posedge s or posedge c)
    if (c) q <= 3'b000; else if (s) q <= 3'b101; else if (en) q <= d;
  always @(posedge clk or posedge al)
    if (al) p <= ad; else if (!enn) p <= q ^ d;
`ifdef YOSYS
  always @* if (c) assert (q == 3'b000);
  always @* if (al) assert (p == ad);
`endif
endmodule
"""

# The enable cells themselves (`-icells`), against simlib.
ENABLE_CELLS = """
module en_cells (input clk, input [2:0] set, input [2:0] clr, input en, input [2:0] d,
                 input al, input [2:0] ad, input enn, output [2:0] q, output [2:0] p);
  \\$dffsre #(.WIDTH(3), .CLK_POLARITY(1'b1), .SET_POLARITY(1'b1), .CLR_POLARITY(1'b1), .EN_POLARITY(1'b1))
    u (.CLK(clk), .SET(set), .CLR(clr), .EN(en), .D(d), .Q(q));
  \\$aldffe #(.WIDTH(3), .CLK_POLARITY(1'b1), .ALOAD_POLARITY(1'b1), .EN_POLARITY(1'b0))
    v (.CLK(clk), .ALOAD(al), .AD(ad), .EN(enn), .D(q ^ d), .Q(p));
`ifdef YOSYS
  always @* assert ((q & clr) == 3'b0);
  always @* if (al) assert (p == ad);
`endif
endmodule
"""

# A set/reset latch whose D comes from a flip-flop (it settles after the edge).
DLATCHSR_CELL = """
module dlatchsr_cell (input clk, input en, input [2:0] set, input [2:0] clr, input [2:0] d,
                      output [2:0] q, output reg [2:0] r);
  initial r = 0;
  always @(posedge clk) r <= d;
  \\$dlatchsr #(.WIDTH(3), .EN_POLARITY(1'b1), .SET_POLARITY(1'b1), .CLR_POLARITY(1'b1))
    u (.EN(en), .SET(set), .CLR(clr), .D(r), .Q(q));
`ifdef YOSYS
  always @* assert ((q & clr) == 3'b0);
  always @* assert (((set & ~clr) & ~q) == 3'b0);
`endif
endmodule
"""

# A clockless set/reset latch.
SR_CELL = """
module sr_cell (input [3:0] s, input [3:0] rn, output [3:0] q);
  \\$sr #(.WIDTH(4), .SET_POLARITY(1'b1), .CLR_POLARITY(1'b0)) u (.SET(s), .CLR(rn), .Q(q));
`ifdef YOSYS
  always @* assert ((q & ~rn) == 4'b0);
  always @* assert (((s & rn) & ~q) == 4'b0);
`endif
endmodule
"""

# top -> (text, cell kinds after elaboration, instantiates cells directly)
DESIGNS = {
    "dffsr_rtl": (DFFSR_RTL, {"$dffsr"}, False),
    "dffsr_bits": (DFFSR_BITS, {"$dffsr"}, False),
    "dffsr_cell": (DFFSR_CELL, {"$dffsr"}, True),
    "aldff_rtl": (ALDFF_RTL, {"$aldff"}, False),
    "en_rtl": (ENABLE_RTL, {"$dffsr", "$aldff"}, False),
    "en_cells": (ENABLE_CELLS, {"$dffsr", "$aldff"}, True),
    "dlatchsr_cell": (DLATCHSR_CELL, {"$dlatchsr"}, True),
    "sr_cell": (SR_CELL, {"$sr"}, True),
}


def _use_icells(monkeypatch) -> None:
    """`read_verilog -icells`, in the elaboration and in rtl_equiv's own."""
    original_script, original_yosys = yosys.script, rtl_equiv._yosys

    def script(*args, **kw):
        return original_script(*args, **kw).replace("read_verilog -sv ", "read_verilog -sv -icells ")

    def run(work, name, commands, *args, **kw):
        commands = [c.replace("read_verilog -sv ", "read_verilog -sv -icells ") for c in commands]
        return original_yosys(work, name, commands, *args, **kw)

    monkeypatch.setattr(yosys, "script", script)
    monkeypatch.setattr(rtl_equiv, "_yosys", run)


@pytest.fixture(autouse=True)
def icells(request, monkeypatch):
    """`-icells` for the parametrised designs that instantiate internal cells."""
    params = getattr(getattr(request.node, "callspec", None), "params", {})
    top = params.get("top")
    if top in DESIGNS and DESIGNS[top][2]:
        _use_icells(monkeypatch)


def _design(tmp_path: Path, top: str, text: str | None = None, **kw) -> config.Design:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{top}.v"
    src.write_text(SIMLIB + (text if text is not None else DESIGNS[top][0]), encoding="utf-8")
    d = config.from_files(top, [str(src)])
    for k, v in kw.items():
        setattr(d, k, v)
    return d


def _build(tmp_path: Path, top: str, text: str | None = None, **kw):
    d = _design(tmp_path, top, text, **kw)
    net = elaborate(d, tmp_path / "y")
    return d, net, ir.build(net, d)


def _override_cycles(model, rows) -> tuple[int, int]:
    """Cycles with an asynchronous override active on some bit, and those where
    it makes the visible value differ from the stored one."""
    guard = difftest._AsyncGuard(model)
    active = acting = 0
    for row in rows:
        S, P = guard.stepper.peek(row)
        guard.stepper.commit()
        value = lambda spec: P[spec[1]] if spec[0] else spec[1]
        on = changed = False
        for st, visible, controls, per_bit in guard.layout:
            for i in range(len(visible)):
                if any(value(b[i] if per_bit else b[0]) == level for b, level in controls):
                    on = True
                    changed = changed or value(visible[i]) != (S[st] >> i) & 1
        active += on
        acting += changed
    return active, acting


def _column(model, rows, name: str) -> list[int]:
    k = next(k for k, s in enumerate(model.inputs) if s.origin == name)
    return [row[k] for row in rows]


@needs_yosys
@pytest.mark.parametrize("top", sorted(DESIGNS))
def test_inventory_models_the_cells(tmp_path, top):
    d = _design(tmp_path, top)
    net = elaborate(d, tmp_path / "y")
    inv = inventory.inventory(net, d)
    kinds = set(inv.modules[0].cells)
    assert DESIGNS[top][1] <= kinds, kinds
    assert inv.issues == [], inv.render()
    for kind in DESIGNS[top][1]:
        assert inventory.classify(kind) == "register"
    assert "ready" in inv.render()


@needs_sim
@pytest.mark.parametrize("top", sorted(DESIGNS))
def test_difftest_against_iverilog(tmp_path, top):
    d, _, model = _build(tmp_path, top)
    rows = difftest.stimulus(model, 400, 7)
    result = difftest.difftest(d, model, workdir=tmp_path / "diff", rows=rows)
    assert result.ok, result.render()
    if top in ("dffsr_bits", "dffsr_cell"):
        set_, clrn = _column(model, rows, "set"), _column(model, rows, "clrn")
        both = sum(1 for s, c in zip(set_, clrn) if s & ~c & 0xF)
        assert both > 40, "set and clear were rarely asserted together"
        released = sum(1 for a, b in zip(clrn, clrn[1:]) if b & ~a)
        assert released > 40, "clears were rarely released"
    if top == "aldff_rtl":
        al = _column(model, rows, "al")
        assert 80 < sum(al) < 320, "the load was not toggled"
    if model.async_watch:
        # the stimulus guard redraws rows; the overrides must still act often
        active, acting = _override_cycles(model, rows)
        assert active > 80 and acting > 40, (active, acting)


@needs_sim
@pytest.mark.parametrize("top", ["dffsr_bits", "dffsr_cell"])
def test_simultaneous_set_and_clear_value(tmp_path, top):
    """A set and a clear asserted together give 0 on that bit (the RTL's priority;
    simlib's at the cell), in the model and in iverilog, while the other bits
    follow their own controls."""
    d, _, model = _build(tmp_path, top)
    names = [s.origin for s in model.inputs]
    rows = []
    for set_, clrn, dval in [(0b0000, 0b1111, 0b1010), (0b1111, 0b0101, 0b0000),
                             (0b0000, 0b1111, 0b0000), (0b0000, 0b1111, 0b0110),
                             (0b0011, 0b1110, 0b1111), (0b0000, 0b1111, 0b0000)]:
        row = [0] * len(names)
        row[names.index("set")], row[names.index("clrn")], row[names.index("d")] = set_, clrn, dval
        row[names.index("setn")] = 0b11
        rows.append(row)
    trace = tmp_path / "trace.txt"
    result = difftest.difftest(d, model, workdir=tmp_path / "diff", rows=rows, trace_out=trace)
    assert result.ok, result.render()
    lines = trace.read_text().splitlines()
    q = lines[0].split().index("q")
    values = [line.split()[q] for line in lines[1:]]
    # cycle 1: bits 1 and 3 cleared under a set, bits 0 and 2 set
    assert values[1] == "0101"
    # cycle 2: both released together: the bits keep what the clears and sets left
    assert values[2] == "0101"
    # cycle 4: bit 0 cleared and set together, bit 1 set, bits 2-3 hold 01 (from d = 0110)
    assert values[4] == "0110"


@needs_sim
def test_wrong_load_semantics_is_caught(tmp_path):
    """Swap the async-load mux of the model: difftest must disagree."""
    d, _, model = _build(tmp_path, "aldff_rtl")
    swapped = 0
    for k, node in enumerate(model.nodes):
        if node.op == "mux" and node.name.startswith("q_"):
            a, b, s = node.args
            model.nodes[k] = Node(node.name, node.width, "mux", [b, a, s], node.origin)
            swapped += 1
    assert swapped
    model.__post_init__()
    result = difftest.difftest(d, model, 200, 3, tmp_path / "diff")
    assert not result.ok


@needs_prove
@pytest.mark.parametrize("top", sorted(DESIGNS))
def test_prove_async_assertions(tmp_path, top):
    """The embedded assertions hold only because the controls act asynchronously
    (they read the visible value in the cycle the control is asserted); the
    certificate is re-proved in Lean."""
    _, _, model = _build(tmp_path, top)
    assert model.asserts()
    proof = invariant.prove(model, tmp_path / "prove", timeout=300)
    assert proof.ok, proof.render()


@needs_prove
def test_set_over_clear_claim_is_refuted(tmp_path):
    """Claiming that a set beats a simultaneous clear is false in the model."""
    text = DFFSR_BITS.replace("always @* assert ((q & ~clrn) == 4'b0);",
                              "always @* assert ((set & ~q) == 4'b0);")
    _, _, model = _build(tmp_path, "dffsr_bits", text)
    proof = invariant.prove(model, tmp_path / "prove", timeout=300)
    assert proof.status == "refuted", proof.render()


@needs_prove
@pytest.mark.parametrize("top", ["dffsr_rtl", "dffsr_bits", "dffsr_cell", "aldff_rtl", "en_rtl",
                                 "en_cells"])
def test_rtl_equiv_proves_flops(tmp_path, top):
    d, _, model = _build(tmp_path, top)
    result = rtl_equiv.prove(d, model, tmp_path / "eq")
    assert result.status == "proved", result.render()


@needs_prove
@pytest.mark.parametrize("top", ["dlatchsr_cell", "sr_cell"])
def test_rtl_equiv_skips_set_reset_latches(tmp_path, top):
    d, _, model = _build(tmp_path, top)
    result = rtl_equiv.prove(d, model, tmp_path / "eq")
    assert result.status == "skipped" and "unsupported cell" in result.summary, result.render()


@needs_sim
@pytest.mark.parametrize("top", ["en_rtl", "en_cells"])
def test_enable_cells_reach_the_ir(tmp_path, monkeypatch, top):
    """`$dffsre`/`$aldffe` reach the IR when their enables are not unmapped (here
    `opt_dff` folds them in, as another flow may): the model applies EN itself
    and still matches iverilog."""
    original = yosys.script  # (already `-icells` for en_cells)

    def keep_enables(*args, **kw):
        return original(*args, **kw).replace("\ndffunmap\n", "\nopt_dff -nosdff\n")

    monkeypatch.setattr(yosys, "script", keep_enables)
    d, net, model = _build(tmp_path, top)
    kinds = {c.type for c in net.top_module.cells.values()}
    assert {"$dffsre", "$aldffe"} <= kinds, kinds
    assert inventory.inventory(net, d).issues == []
    result = difftest.difftest(d, model, 400, 5, tmp_path / "diff")
    assert result.ok, result.render()


MULTICLOCK = """
module mc_async (input clk_a, input clk_b, input s, input rn, input al, input [1:0] ad,
                 input [1:0] d, output reg [1:0] qa, output reg [1:0] qb);
  always @(posedge clk_a or posedge s or negedge rn)
    if (s) qa <= 2'b11; else if (!rn) qa <= 2'b00; else qa <= d;
  always @(posedge clk_b or posedge al)
    if (al) qb <= ad; else qb <= qa;
`ifdef YOSYS
  always @* if (s) assert (qa == 2'b11);
  always @* if (al) assert (qb == ad);
`endif
endmodule
"""


@needs_prove
def test_multiclock_async_flops(tmp_path):
    """Set/clear and load act whether or not their clock ticks; rtl_equiv's tick
    hold uses the visible value."""
    if any(tools.find(t) is None for t in ("iverilog", "vvp")):
        pytest.skip("needs iverilog")
    d, _, model = _build(tmp_path, "mc_async", MULTICLOCK, clock_ports=["clk_a", "clk_b"], clock="clk_a")
    assert model.tick_fields
    result = difftest.difftest(d, model, 300, 9, tmp_path / "diff")
    assert result.ok, result.render()
    proof = invariant.prove(model, tmp_path / "prove", timeout=300)
    assert proof.ok, proof.render()
    eq = rtl_equiv.prove(d, model, tmp_path / "eq")
    assert eq.status == "proved", eq.render()


@needs_yosys
def test_mixed_edges_rejected_with_both_named(tmp_path):
    text = """
module mixed (input clk, input d, output reg p, output reg n);
  always @(posedge clk) p <= d;
  always @(negedge clk) n <= d;
endmodule
"""
    d = _design(tmp_path, "mixed", text)
    with pytest.raises(Unsupported, match="both clock edges") as exc:
        ir.build(elaborate(d, tmp_path / "y"), d)
    message = str(exc.value)
    assert "rising" in message and "falling" in message and message.count("$dff") >= 2


@needs_yosys
def test_negedge_async_flops(tmp_path):
    """All flops on the falling edge: the async cells follow the model's one edge."""
    text = DFFSR_RTL.replace("posedge clk", "negedge clk").replace("dffsr_rtl", "neg_sr")
    d, _, model = _build(tmp_path, "neg_sr", text)
    assert model.negedge
    if all(tools.find(t) for t in ("iverilog", "vvp", "lake")):
        result = difftest.difftest(d, model, 300, 4, tmp_path / "diff")
        assert result.ok, result.render()
