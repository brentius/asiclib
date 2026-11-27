"""M2: division, power, LUT/SOP cells, memory read-port resets and wide ports,
and a seeded random fuzzer over every operator, all against iverilog.

Skipped when Yosys, iverilog or Lean is missing.
"""

from __future__ import annotations

import json
from pathlib import Path
import random

import pytest

from asiclib import config, difftest, ir, tools
from asiclib.netlist import Netlist
from asiclib.yosys import elaborate

needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
    reason="needs yosys, iverilog and lake")

DIVPOW_V = r"""
module divpow (
  input [7:0] a, input [4:0] b, input signed [7:0] sa, input signed [4:0] sb,
  input [2:0] e, input signed [2:0] se, input [69:0] wa, input [66:0] wb,
  output [7:0] q, output [5:0] r, output signed [9:0] sq, output signed [7:0] sr,
  output [9:0] p, output signed [7:0] sp, output signed [7:0] spn,
  output [69:0] wq, output [69:0] wr, output [69:0] wmul, output [69:0] wadd
);
  assign q = a / b;
  assign r = a % b;
  assign sq = sa / sb;
  assign sr = sa % sb;
  assign p = a ** e;
  assign sp = sa ** e;
  assign spn = sb ** se;
  // Not compared: `b ** se` with an unsigned base of all ones and a negative
  // exponent. The standard (IEEE 1800 Table 11-4) gives 0, since the base is
  // > 1; Yosys agrees, and so does the model; iverilog treats the bit pattern as -1.
  assign wq = wa / wb;
  assign wr = wa % wb;
  assign wmul = wa * wb;
  assign wadd = wa + wb - (wa >> 3);
endmodule
"""

MEMPORTS_V = r"""
module memports (
  input clk, input rst, input arst, input we, input we2, input en,
  input [2:0] wa, input [2:0] wa2, input [7:0] wd, input [7:0] wd2, input [2:0] ra,
  output reg [7:0] q_srst, output reg [7:0] q_ce, output reg [7:0] q_arst, output [7:0] q_trans,
  output [15:0] q_wide, output [15:0] q_wide2
);
  reg [7:0] m [0:7];
  reg [2:0] ra_q;
  always @(posedge clk) begin
    if (we) m[wa] <= wd;
    if (we2) m[wa2] <= wd2;
    ra_q <= ra;
  end
  always @(posedge clk) if (rst) q_srst <= 8'h3c; else if (en) q_srst <= m[ra];
  always @(posedge clk) if (en) begin if (rst) q_ce <= 8'hc3; else q_ce <= m[ra]; end
  always @(posedge clk or posedge arst) if (arst) q_arst <= 8'h55; else q_arst <= m[ra];
  assign q_trans = m[ra_q];
  assign q_wide = {m[{ra[2:1], 1'b1}], m[{ra[2:1], 1'b0}]};
  reg [7:0] m2 [0:7];  // written two words at a time
  always @(posedge clk) if (we2) begin m2[{wa[2:1], 1'b0}] <= wd; m2[{wa[2:1], 1'b1}] <= wd2; end
  assign q_wide2 = {m2[{ra[2:1], 1'b1}], m2[{ra[2:1], 1'b0}]};
endmodule
"""

LUT_V = r"""
module lutt (input [3:0] a, input [3:0] b, input c, output [3:0] y, output z, output [1:0] w);
  assign y = (a & b) ^ {4{c}} | (a + b);
  assign z = (a < b) ^ c;
  assign w = a[1:0] - b[3:2];
endmodule
"""


def _design(tmp_path: Path, top: str, text: str, **kw) -> config.Design:
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(src)], [])
    for k, v in kw.items():
        setattr(design, k, v)
    return design


def _run(design, tmp_path, cycles=300, seed=11):
    model = ir.build(elaborate(design, tmp_path / "yosys"), design)
    return model, difftest.difftest(design, model, cycles, seed, tmp_path / "diff")


@needs_tools
def test_div_mod_pow_wide(tmp_path):
    model, result = _run(_design(tmp_path, "divpow", DIVPOW_V), tmp_path, cycles=400)
    ops = {n.op for n in model.nodes}
    assert {"div", "mod", "pow"} <= ops, ops
    assert result.ok, result.render()


def _yosys(tmp_path: Path, design: config.Design, steps: str) -> Netlist:
    """Run a custom Yosys flow (other tools' netlists, not ASIClib's recipe)."""
    out = tmp_path / "custom.json"
    script = tmp_path / "custom.ys"
    script.write_text(f'read_verilog -sv "{design.sources[0].as_posix()}"\n'
                      f"hierarchy -top {design.top}\n{steps}\n"
                      f'write_json "{out.as_posix()}"\n', encoding="utf-8")
    run = tools.run([tools.require("yosys"), "-q", "-s", script], tmp_path)
    assert run.returncode == 0, run.stdout
    return Netlist.from_json(json.loads(out.read_text(encoding="utf-8")), top=design.top)


@needs_tools
def test_memory_read_ports(tmp_path):
    """Read ports with sync reset (both priorities), async reset, transparency.

    ASIClib's own recipe leaves read-port resets as logic in front of the
    memory; a flow that runs `opt_dff` first folds them into the port, which
    is the case checked here."""
    design = _design(tmp_path, "memports", MEMPORTS_V, reset="arst", reset_active_low=False)
    netlist = _yosys(tmp_path, design, "proc\nopt_dff\nopt_clean\nmemory -nomap\ndffunmap\nopt_clean")
    mems = [c for c in netlist.top_module.cells.values() if c.type == "$mem_v2"]
    conn = lambda port: [b for c in mems for b in c.connections[port]]
    param = lambda name: "".join(str(c.parameters[name]) for c in mems)
    assert any(b != "0" for b in conn("RD_SRST")), "no read port with a sync reset"
    assert any(b != "0" for b in conn("RD_ARST")), "no read port with an async reset"
    assert "1" in param("RD_WIDE_CONTINUATION")  # (Yosys keeps these writes as separate ports)
    assert "1" in param("RD_CE_OVER_SRST") and "1" in param("RD_TRANSPARENCY_MASK")
    model = ir.build(netlist, design)
    result = difftest.difftest(design, model, 400, 5, tmp_path / "diff")
    assert result.ok, result.render()
    # and the same RTL through ASIClib's own recipe
    _, result = _run(design, tmp_path / "recipe", cycles=400, seed=6)
    assert result.ok, result.render()


MAP = "proc\nflatten\ntechmap\nopt\nabc -lut 4\nopt_clean"


@needs_tools
@pytest.mark.parametrize("cell", ["$lut", "$sop"])
def test_lut_sop(tmp_path, cell):
    """Technology-mapped netlists: the same RTL, mapped to `$lut` / `$sop` cells
    (`$sop` by reading the LUT netlist back as BLIF sums of products)."""
    design = _design(tmp_path, "lutt", LUT_V)
    blif = (tmp_path / "mapped.blif").as_posix()
    steps = MAP if cell == "$lut" else (
        f'{MAP}\nwrite_blif "{blif}"\ndesign -reset\nread_blif -sop -wideports "{blif}"')
    netlist = _yosys(tmp_path, design, steps)
    kinds = {c.type for c in netlist.top_module.cells.values()}
    assert cell in kinds, kinds
    model = ir.build(netlist, design)
    result = difftest.difftest(design, model, 300, 2, tmp_path / "diff")
    assert result.ok, result.render()


# ---------------------------------------------------------------------------
# Random fuzzer

BINOPS = ["+", "-", "*", "/", "%", "&", "|", "^", "~^", "<<", ">>", "<<<", ">>>",
          "<", "<=", ">", ">=", "==", "!=", "===", "!==", "&&", "||"]
UNOPS = ["~", "-", "!", "&", "|", "^", "~^", "~&", "~|"]


def fuzz_module(seed: int, n_inputs: int = 8, n_outputs: int = 40) -> str:
    rng = random.Random(seed)
    widths = [rng.choice([1, 2, 3, 5, 8, 13, 16, 31, 33, 64, 65, 70]) for _ in range(n_inputs)]
    signed = [rng.random() < 0.5 for _ in range(n_inputs)]
    ports = [f"input {'signed ' if s else ''}[{w - 1}:0] i{k}"
             for k, (w, s) in enumerate(zip(widths, signed))]
    small = [k for k, w in enumerate(widths) if w <= 4] or [0]
    assigns = []

    def operand(depth: int) -> str:
        r = rng.random()
        if depth == 0 or r < 0.4:
            k = rng.randrange(n_inputs)
            pick = rng.random()
            if pick < 0.1 and widths[k] > 2:
                lo = rng.randrange(widths[k] - 1)
                hi = rng.randrange(lo, widths[k])
                return f"i{k}[{hi}:{lo}]"
            if pick < 0.2:
                return f"$signed(i{k})" if not signed[k] else f"$unsigned(i{k})"
            return f"i{k}"
        if r < 0.55:
            return f"({rng.choice(UNOPS)}{operand(depth - 1)})"
        if r < 0.65:
            return f"({operand(depth - 1)} ? {operand(depth - 1)} : {operand(depth - 1)})"
        if r < 0.7:
            return f"{{{operand(depth - 1)}, {operand(depth - 1)}}}"
        if r < 0.75:  # narrow, unsigned exponents (see test_pow_negative_exponent)
            return f"({operand(depth - 1)} ** $unsigned(i{rng.choice(small)}))"
        return f"({operand(depth - 1)} {rng.choice(BINOPS)} {operand(depth - 1)})"

    for j in range(n_outputs):
        w = rng.choice([1, 3, 4, 8, 12, 17, 32, 40, 66, 72])
        s = rng.random() < 0.5
        ports.append(f"output {'signed ' if s else ''}[{w - 1}:0] y{j}")
        assigns.append(f"  assign y{j} = {operand(2)};")
    return f"module fuzz (\n  " + ",\n  ".join(ports) + "\n);\n" + "\n".join(assigns) + "\nendmodule\n"


@needs_tools
@pytest.mark.parametrize("seed", [1, 2, 3, 4, 19, 28])
def test_fuzz(tmp_path, seed):
    """Every output, every cycle, must match iverilog or Yosys `eval` (seeds 19
    and 28 hit iverilog's wide signed-extension divergence)."""
    design = _design(tmp_path, "fuzz", fuzz_module(seed))
    model = ir.build(elaborate(design, tmp_path / "yosys"), design)
    result = difftest.difftest_any(design, model, tmp_path / "yosys" / "design.json", 200, seed,
                                   tmp_path / "diff")
    assert result.ok, f"seed {seed}: " + result.render()
