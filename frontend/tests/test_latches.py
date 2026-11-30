"""Latches (M6): on gated clocks and general level-sensitive latches, the Yosys
dropped-write guard, stimulus files."""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, difftest, inventory, ir, netlist, tools
from asiclib.errors import ASIClibError, Unsupported
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
    reason="needs yosys, iverilog and lake")


def _design(tmp_path: Path, top: str, text: str, **kw) -> config.Design:
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    d = config.from_files(top, [str(src)])
    for k, v in kw.items():
        setattr(d, k, v)
    return d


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


# ---------------------------------------------------------------------------
# General level-sensitive latches (M6): an enable that is not a clock gate

GEN_LATCH = "module l(input en, input d, output reg q); always @* if (en) q = d; endmodule"
GEN_ADLATCH = ("module l(input en, input d, input rst, output reg q);"
               " always @* if (rst) q = 1'b0; else if (en) q = d; endmodule")
GEN_LOW = "module l(input en, input d, output reg q); always @* if (!en) q = d; endmodule"


@needs_tools
@pytest.mark.parametrize("text", [GEN_LATCH, GEN_ADLATCH, GEN_LOW])
def test_general_latch_matches_iverilog(tmp_path, text):
    """A transparent latch (both enable polarities, with and without an async
    clear) is modelled as `en ? D : q`, difftested against iverilog."""
    design = _design(tmp_path, "l", text)
    model = ir.build(elaborate(design, tmp_path / "y"), design)
    assert len(model.states) == 1
    assert any("transparent" in a for a in model.assumptions)
    result = difftest.difftest(design, model, 300, 3, tmp_path / "diff")
    assert result.ok, result.render()


@needs_tools
def test_general_latch_fed_by_logic_is_now_supported(tmp_path):
    """A general latch may be fed by combinational logic (unlike a gated-clock
    latch, which must be fed straight from flip-flops)."""
    text = ("module l(input en, input a, input b, output reg q);"
            " wire x = a ^ b; always @* if (en) q = x; endmodule")
    design = _design(tmp_path, "l", text)
    model = ir.build(elaborate(design, tmp_path / "y"), design)
    result = difftest.difftest(design, model, 300, 3, tmp_path / "diff")
    assert result.ok, result.render()


@needs_tools
@pytest.mark.parametrize("source", ["flip_flop", "memory"])
def test_general_latch_captures_after_clock_edge(tmp_path, source):
    if source == "memory":
        register = """reg sampled [0:1];
    initial begin sampled[0] = 0; sampled[1] = 0; end
    always @(posedge clk) sampled[a] <= d;"""
        value = "sampled[a]"
    else:
        register = "reg sampled = 0; always @(posedge clk) sampled <= d;"
        value = "sampled"
    text = f"""
module l(input clk, en, d, a, output reg q, q_chain);
    {register}
    initial begin q = 0; q_chain = 0; end
    always @* if (en) q = {value};
    always @* if (en) q_chain = q;
endmodule
"""
    design = _design(tmp_path, "l", text, clock="clk")
    model = ir.build(elaborate(design, tmp_path / "y"), design)
    rows = [[value if sig.origin in {"en", "d"} else 0 for sig in model.inputs]
            for value in (1, 0)]
    result = difftest.difftest(design, model, rows=rows, workdir=tmp_path / "diff")
    assert result.ok, result.render()


@needs_tools
def test_general_latch_loop_rejected(tmp_path):
    """A transparent latch that feeds itself is a combinational loop: rejected."""
    text = "module l(input en, output reg q); always @* if (en) q = ~q; endmodule"
    design = _design(tmp_path, "l", text)
    with pytest.raises(Unsupported, match="loop"):
        ir.build(elaborate(design, tmp_path / "y"), design)


@needs_tools
def test_general_latch_in_multiclock_rejected(tmp_path):
    """A general latch's enable waveform is not known across clock domains."""
    text = ("module l(input c1, input c2, input en, input d, output reg q, output reg r);"
            " always @* if (en) q = d; always @(posedge c1) r <= d; endmodule")
    design = _design(tmp_path, "l", text, clock_ports=["c1", "c2"], clock="c1")
    net = elaborate(design, tmp_path / "y")
    assert any("multi-clock" in issue for issue in inventory.inventory(net, design).issues)
    with pytest.raises(Unsupported, match="multi-clock"):
        ir.build(net, design)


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
