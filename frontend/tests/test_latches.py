"""Latches on gated clocks (M6), the Yosys dropped-write guard, stimulus files."""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, difftest, ir, netlist, tools
from asiclib.errors import ASIClibError, Unsupported
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
    reason="needs yosys, iverilog and lake")


@needs_tools
def test_latch_bank_matches_iverilog(tmp_path):
    """Metronome's configuration bank: 32 latches behind 4 clock gates."""
    design = config.load(REPO / "examples/latch_bank/design.toml")
    model = ir.build(elaborate(design, tmp_path / "y"), design)
    latches = [v for v in model.states if v.width == 1 and "u_l" in v.cell]
    assert len(model.states) >= 32 and any("latch on a gated clock" in a for a in model.assumptions)
    trace = tmp_path / "trace.txt"
    result = difftest.difftest(design, model, 300, 5, tmp_path / "d", reset_cycles=3, trace_out=trace)
    assert result.ok, result.render()
    values = set(trace.read_text().splitlines()[1:])
    assert len(values) > 20, "the latches never changed: the test exercised nothing"
    del latches


@needs_tools
def test_latch_fed_by_logic_rejected(tmp_path):
    text = (REPO / "examples/latch_bank/rtl/cfg_latch_bank.v").read_text()
    text = text.replace(".D(data2[b])", ".D(data2[b] ^ we)")
    src = tmp_path / "bank.v"
    src.write_text(text)
    d = config.load(REPO / "examples/latch_bank/design.toml")
    d.sources = [d.sources[0], src, d.sources[2]]
    with pytest.raises(Unsupported, match="fed straight from flip-flops"):
        ir.build(elaborate(d, tmp_path / "y"), d)


def test_coarsen_maps_liberty_latches():
    from asiclib.netlist import Cell, Module
    cells = {"l": Cell("l", "$_DLATCH_PN1_", {}, {"E": (1,), "R": (2,), "D": (3,), "Q": (4,)},
                       {"Q": "output"}, {})}
    m = Module("t", {}, cells, {"n": (1, 2, 3, 4)}, {})
    assert netlist.coarsen(m) == 1
    c = m.cells["l"]
    assert c.type == "$adlatch" and c.parameters["EN_POLARITY"] == "1"
    assert c.parameters["ARST_POLARITY"] == "0" and c.parameters["ARST_VALUE"] == "1"


DROP = """
module r #(parameter int W = 8) (input logic clk, input logic [W-1:0] d, output logic [W-1:0] q);
  always_ff @(posedge clk) q <= d;
endmodule
module t (input logic clk, input logic [3:0] a, b, output logic [3:0] y, z);
  logic [3:0] x[2], w[2];
  for (genvar n = 0; n < 2; n++) begin : g
    r #(.W(8)) u (.clk(clk), .d({a, b}), .q({x[n], w[n]}));
  end
  assign y = x[0]; assign z = w[1];
endmodule
"""


@needs_tools
def test_dropped_array_writes_rejected(tmp_path):
    """Yosys silently drops writes to unpacked-array elements through a
    concatenated output port connection; ASIClib must not model that."""
    src = tmp_path / "t.sv"
    src.write_text(DROP)
    with pytest.raises(ASIClibError, match="never written"):
        elaborate(config.from_files("t", [src]), tmp_path / "y")
    fixed = DROP.replace("logic [3:0] x[2], w[2];", "logic [3:0] x[2], w[2];\n  logic [7:0] xw[2];")
    fixed = fixed.replace(".q({x[n], w[n]}));", ".q(xw[n]));\n    assign {x[n], w[n]} = xw[n];")
    src.write_text(fixed)
    elaborate(config.from_files("t", [src]), tmp_path / "y2")


@needs_tools
def test_stimulus_file(tmp_path):
    design = config.load(REPO / "examples/uart_tx/design.toml")
    model = ir.build(elaborate(design, tmp_path / "y"), design)
    names = [s.origin for s in model.inputs]
    stim = tmp_path / "s.txt"
    rows = ["0 " + " ".join("0" for _ in names[1:])] * 3 + ["1 " + " ".join("1" for _ in names[1:])] * 20
    stim.write_text(" ".join(names) + "\n# comment\n" + "\n".join(rows) + "\n")
    got = difftest.read_stimulus(model, stim)
    assert len(got) == 23
    result = difftest.difftest(design, model, rows=got, workdir=tmp_path / "d", zero_init=True)
    assert result.ok and result.cycles == 23, result.render()
    bad = tmp_path / "bad.txt"
    bad.write_text("nosuchport\n1\n")
    with pytest.raises(ASIClibError, match="not an input"):
        difftest.read_stimulus(model, bad)
