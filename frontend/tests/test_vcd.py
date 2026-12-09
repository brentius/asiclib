from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import shlex

import pytest

from asiclib import config, difftest, invariant, ir, tools
from asiclib.yosys import elaborate


def test_waveform_encodes_scopes_widths_and_unknowns(tmp_path):
    from asiclib.vcd import write_vcd

    path = tmp_path / "test.vcd"
    write_vcd(path, [("top", "ready", 1), ("top.sub", "data", 4)],
              [[0, "10xz"], [1, None]], clock=("top", "clk", 1))
    text = path.read_text()
    assert "$timescale 1ns $end" in text
    assert "$scope module top $end" in text
    assert "$scope module sub $end" in text
    variables = {line.split()[4]: line.split()[2:4]
                 for line in text.splitlines() if line.startswith("$var")}
    assert {name: width for name, (width, _) in variables.items()} == {
        "ready": "1", "data": "4", "clk": "1",
    }
    (_, ready), (_, data), (_, clk) = (variables[k] for k in ("ready", "data", "clk"))
    assert len({ready, data, clk}) == 3
    assert f"b10xx {data}" in text
    assert f"bxxxx {data}" in text
    assert f"#5\n1{clk}" in text
    assert f"#10\n0{clk}\n1{ready}" in text


def test_witness_uses_btor_order_and_preserves_missing_bits():
    from asiclib.invariant import parse_witness

    btor = """1 sort bitvec 3
2 state 1 counter
3 sort bitvec 1
4 input 3 in__enable
5 state 3 asiclib__ok
6 input 1 in__data
"""
    witness = """solver log
sat
b0
#0
0 010 counter@0
1 1 asiclib__ok@0
@0
0 1 in__enable@0
1 0x1 in__data@0
#1
0 011 counter@1
@1
1 101
#2
1 0
.
"""
    inputs, states = parse_witness(btor, witness)
    assert inputs == {0: {"enable": "1", "data": "0x1"}, 1: {"data": "101"}}
    assert states[0] == {"counter": "010", "asiclib__ok": "1"}
    assert states[2] == {"asiclib__ok": "0"}


def _model(tmp_path, text):
    src = tmp_path / "dut.v"
    src.write_text(text)
    design = config.from_files("dut", [str(src)], [])
    return design, ir.build(elaborate(design, tmp_path / "yosys"), design)


def _replay(tb, tmp_path):
    commands = [shlex.split(line.removeprefix("// ")) for line in Path(tb).read_text().splitlines()
                if line.startswith(("// iverilog ", "// vvp "))]
    (compiler, *compile_args), (runtime, *run_args) = commands
    compiled = tools.run([tools.require(compiler), *compile_args], tmp_path)
    assert compiled.returncode == 0, compiled.stdout
    return tools.run([tools.require(runtime), *run_args], tmp_path)


@pytest.mark.skipif(any(tools.find(t) is None for t in ("yosys", "pono", "iverilog", "vvp")),
                    reason="needs yosys, pono, and Icarus")
@pytest.mark.parametrize("threshold", [2, 44])
def test_prove_writes_replay_that_triggers_rtl_assertion(tmp_path, threshold):
    _, model = _model(tmp_path, f"""
module dut(input clk, input rst, input en, output reg [6:0] q);
  always @(posedge clk)
    if (rst) q <= 0; else if (en) q <= q + 1;
  always @(posedge clk)
    assert (q < {threshold});
endmodule
""")
    work = tmp_path / "prove"
    result = invariant.prove(model, work, timeout=30)
    assert result.status == "refuted", result.render()
    assert result.vcd_path == str(work / "cex.vcd")
    assert result.testbench_path == str(work / "cex_tb.v")
    assert "cex_tb.v" in result.render()
    assert "$var wire 7" in (work / "cex.vcd").read_text()
    assert result.fail_cycle == threshold
    [failing] = result.failing_assertions  # structured, for report.json / SARIF locations
    assert "(dut.v:6." in failing["origin"] and failing["name"]
    replay = _replay(result.testbench_path, tmp_path)
    assert f"model assertion failure expected at cycle {threshold}" in replay.stdout
    assert "ERROR:" in replay.stdout and f"Time: {10 * (threshold + 1)}" in replay.stdout
    assert (tmp_path / "cex_replay.vcd").is_file()


@pytest.mark.skipif(any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake")),
                    reason="needs yosys, Lean, and Icarus")
def test_difftest_writes_custom_waveform_and_replays_mismatch(tmp_path):
    design, model = _model(tmp_path, """
module dut(input [2:0] a, output [2:0] y);
    assign y = a;
endmodule
""")
    sig, _ = model.outputs[0]
    mutant = replace(model, outputs=[(sig, [ir.Piece(3, value=0)])])
    work = tmp_path / "diff"
    waveform = tmp_path / "artifacts" / "custom.vcd"
    result = difftest.difftest(design, mutant, rows=[[0], [5]], workdir=work,
                               vcd_path=waveform)
    assert not result.ok, result.render()
    assert "cycle 1 y" in result.render()
    assert result.vcd_path == str(waveform)
    assert result.testbench_path == str(work / "mismatch_tb.v")
    wave = waveform.read_text()
    for scope in ("lean", "rtl", "diff"):
        assert f"$scope module {scope} $end" in wave
    replay = _replay(result.testbench_path, tmp_path)
    assert "cycle 1 y: expected 000, RTL 101" in replay.stdout
    assert "cycle 0 y: expected" not in replay.stdout
    assert (tmp_path / "mismatch_replay.vcd").is_file()


@pytest.mark.skipif(any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp")),
                    reason="needs yosys and Icarus")
def test_compare_any_replays_stimulus_and_only_reports_shared_mismatch(tmp_path):
    design, model = _model(tmp_path, "module dut(input [3:0] a, output [3:0] y); assign y = a; endmodule")
    refs = {"iverilog": [["0010"], ["0011"]], "yosys-eval": [["0000"], ["0011"]]}
    result = difftest.compare_any(model, [["0000"], ["0000"]], refs, 2,
                                  rows=[[2], [3]], workdir=tmp_path, design=design)
    assert len(result.mismatches) == 1 and "cycle 1 y" in result.mismatches[0]
    replay = _replay(result.testbench_path, tmp_path)
    assert "cycle 1 y: expected 0000, RTL 0011" in replay.stdout
    assert "cycle 0 y: expected" not in replay.stdout


def test_vcd_write_failure_preserves_mismatch_and_replay(tmp_path):
    model = ir.Model("Dut", "dut", "", "", None, [ir.Signal("a", 1, "a")],
                     [(ir.Signal("y", 1, "y"), [])], [], [], [])
    blocked_path = tmp_path / "blocked.vcd"
    blocked_path.mkdir()
    result = difftest.compare(model, [["0"]], [["1"]], 1, rows=[[1]],
                              workdir=tmp_path, vcd_path=blocked_path)
    assert result.mismatches == ["cycle 0 y: model 0, RTL 1"]
    assert result.vcd_path is None
    assert result.testbench_path == str(tmp_path / "mismatch_tb.v")
    assert "warning: could not write mismatch VCD" in result.render()
