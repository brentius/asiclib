"""RTL ≡ netlist with SMT-confirmed cutpoints, end to end (M5).

Each design is synthesised by Yosys onto `examples/lib/demo.lib`, so the gate
netlist is a real `abc` mapping. The cutpoint thresholds are lowered so these
small designs get cutpoints. The SMT solver proposes and confirms them, Lean
proves every `cp_eq_<k>` lemma and the cones they abstract, and the audit
checks the final theorems.
"""

from __future__ import annotations

from pathlib import Path
import re

import pytest

from asiclib import config, cutpoints, cuts, netlist_eq, parallel_proof, smt_cec, tools

REPO = Path(__file__).resolve().parents[2]
LIB = REPO / "examples" / "lib" / "demo.lib"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")) or smt_cec.find_smt_solver() is None,
    reason="needs yosys, lake and an SMT solver")


# Two 8-bit combinational stages (an adder, then a mux of XOR/AND against the
# accumulator plus a constant) feeding a flop bank and a comparator output.
DATAPATH_RTL = """
module cpdemo(input clk, input rst_n, input [7:0] a, input [7:0] b, input op,
              output reg [7:0] acc, output flag);
  wire [7:0] s1 = a + b;
  wire [7:0] s2 = (op ? (s1 ^ acc) : (s1 & acc)) + 8'd3;
  always @(posedge clk) if (!rst_n) acc <= 8'd0; else acc <= s2;
  assign flag = s2 > 8'd30;
endmodule
"""

# The same datapath with a four-state FSM (a value set on `st`) and two
# duplicate reset synchronisers (register equalities): an invariant, cutpoints
# and the cone-of-influence clause filter all in one proof.
COMBO_RTL = """
module combo(input clk, input rst_n, input [7:0] a, input [7:0] b, input go,
             output reg [7:0] acc, output flag, output busy);
  reg [2:0] st;
  reg m1, s1, m2, s2;
  wire [7:0] sum = a + b;
  wire [7:0] mix = ((st == 3'd2) ? (sum ^ acc) : (sum & acc)) + 8'd3;
  always @(posedge clk) begin
    if (!rst_n) begin
      st <= 3'd0; acc <= 8'd0; m1 <= 1'b0; s1 <= 1'b0; m2 <= 1'b0; s2 <= 1'b0;
    end else begin
      m1 <= 1'b1; s1 <= m1; m2 <= 1'b1; s2 <= m2;
      case (st)
        3'd0: st <= go ? 3'd1 : 3'd0;
        3'd1: st <= 3'd2;
        3'd2: st <= 3'd4;
        3'd4: st <= 3'd0;
        default: st <= 3'd0;
      endcase
      if (s1) acc <= mix;
    end
  end
  assign flag = s2 & (mix > 8'd30);
  assign busy = st != 3'd0;
endmodule
"""


@pytest.fixture
def loose_cutpoints(monkeypatch):
    """Cutpoint thresholds low enough for designs of a few hundred gates."""
    monkeypatch.setattr(cutpoints, "CUTPOINT_MIN_NODES", 5)
    monkeypatch.setattr(cutpoints, "CUTPOINT_MIN_GATE_CONE", 3)
    monkeypatch.setattr(cutpoints, "CUTPOINT_MIN_PARENT_CONE", 6)
    monkeypatch.setattr(netlist_eq, "CUTPOINTS_ENABLED", True)
    monkeypatch.setattr(netlist_eq, "EXTERNAL_SMT", True)


def _synth(tmp_path: Path, top: str, rtl: Path) -> Path:
    out = tmp_path / f"{top}_gl.v"
    script = (f'read_verilog -sv "{rtl.as_posix()}"; synth -top {top} -flatten; '
              f'dfflibmap -liberty "{LIB.as_posix()}"; abc -liberty "{LIB.as_posix()}"; opt_clean; '
              f'write_verilog -noattr "{out.as_posix()}"')
    r = tools.run([tools.require("yosys"), "-q", "-p", script], tmp_path)
    assert r.returncode == 0, r.stdout
    return out


def _design(tmp_path: Path, top: str, text: str, netlist: Path | None = None) -> config.Design:
    rtl = tmp_path / f"{top}.v"
    rtl.write_text(text, encoding="utf-8")
    d = config.from_files(top, [str(rtl)])
    d.netlist = [netlist or _synth(tmp_path, top, rtl)]
    d.liberty = [LIB]
    d.reset, d.reset_active_low = "rst_n", True
    return d


# A two-input cell swapped for one with a different function.
_SWAP = {"NAND2x1": "NOR2x1", "NOR2x1": "NAND2x1", "AND2x1": "OR2x1", "OR2x1": "AND2x1",
         "XOR2x1": "OR2x1", "XNOR2x1": "NOR2x1"}
_CELL = re.compile(r"(\w+) (\S+) \(([^;]*?)\);")


def _mutate_driver(text: str, net: str) -> str:
    """Swap the cell driving `net` (through `assign` aliases) for another function."""
    for _ in range(8):
        for m in _CELL.finditer(text):
            if m.group(1) in _SWAP and re.search(rf"\.Y\({re.escape(net)}\)", m.group(3)):
                return text[:m.start(1)] + _SWAP[m.group(1)] + text[m.end(1):]
        alias = re.search(rf"assign {re.escape(net)} = ([^;]+);", text)
        if alias is None:
            break
        net = alias.group(1).strip()
    raise AssertionError(f"no two-input cell drives {net}")


def _audited(result) -> None:
    assert result.ok, result.render()
    assert result.axioms, "the audit printed no axioms"
    assert "sorryAx" not in result.axioms


@needs_tools
def test_netlist_cutpoints_end_to_end(tmp_path, loose_cutpoints):
    design = _design(tmp_path, "cpdemo", DATAPATH_RTL)
    rtl, _, gate, _ = netlist_eq.build_pair(design, None, tmp_path / "pair")
    assert len(gate.nodes) >= 30
    _, result = netlist_eq.prove(design, tmp_path / "w")
    _audited(result)
    assert "cutpoints:" in result.notes
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "theorem cp_eq_" in text and "apply_cutpoints [" in text
    assert "theorem rtl_eq_netlist :" in text


@needs_tools
def test_netlist_cutpoints_mutant_fails(tmp_path, loose_cutpoints):
    """A netlist with one gate's function changed fails, cutpoints or not."""
    good = _design(tmp_path, "cpdemo", DATAPATH_RTL)
    original = good.netlist[0].read_text(encoding="utf-8")
    mutant = tmp_path / "cpdemo_mutant.v"
    mutant.write_text(_mutate_driver(original, "flag"), encoding="utf-8")
    assert mutant.read_text(encoding="utf-8") != original
    design = _design(tmp_path, "cpdemo", DATAPATH_RTL, netlist=mutant)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert not result.ok
    assert "FAILED" in result.render()
    # Lean ran and rejected the output lemma (the value trace only covers flops)
    src = tmp_path / "w" / "GlCheck.lean"
    lines = src.read_text(encoding="utf-8").splitlines()
    failed = set()
    for m in re.finditer(r"GlCheck\.lean:(\d+):\d+: error", result.log):
        head = next((ln for ln in reversed(lines[:int(m.group(1))]) if ln.startswith("theorem ")), "")
        failed.add(head.split()[1] if head else "")
    assert "out_flag" in failed, (failed, result.log[-2000:])
    assert "sorryAx" in result.log  # and the audit refuses the main theorems


@needs_tools
def test_netlist_combined_inv_cutpoints_sharded(tmp_path, monkeypatch, loose_cutpoints):
    monkeypatch.setattr(cuts, "GROUP_ABOVE", 0)
    monkeypatch.setattr(cuts, "GROUP", 2)
    monkeypatch.setattr(parallel_proof, "SHARD_ABOVE", 2)
    monkeypatch.setattr(parallel_proof, "PROOF_WORKERS", 2)
    design = _design(tmp_path, "combo", COMBO_RTL)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    _audited(result)
    assert "cutpoints:" in result.notes
    work = tmp_path / "w"
    assert (work / "GlCheck.lean").is_file()
    base_oleans = list(work.rglob("GlCheck*Base.olean"))
    shard0_oleans = list(work.rglob("GlCheck*Shard0.olean"))
    shard1_oleans = list(work.rglob("GlCheck*Shard1.olean"))
    assert base_oleans and shard0_oleans and shard1_oleans
    base_src = base_oleans[0].with_suffix(".lean")
    base = base_src.read_text(encoding="utf-8")
    assert "def inv (s :" in base
    assert "theorem inv_proj_" in base and "theorem inv_step_" in base
    assert "theorem cp_eq_" in base
    shards = [p.with_suffix(".lean").read_text(encoding="utf-8") for p in (shard0_oleans[0], shard1_oleans[0])]
    assert any("apply_cutpoints [" in shard for shard in shards)
    assert all(shard.startswith(f"import {base_oleans[0].stem}\n") for shard in shards)
    final = (work / "GlCheck.lean").read_text(encoding="utf-8")
    assert f"import {shard0_oleans[0].stem}" in final and "#asiclib_audit" in final
