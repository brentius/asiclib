"""Tier-0 equivalence (M5): RTL ≡ gate-level netlist on Liberty cells.

The netlists are synthesised here with Yosys onto `examples/lib/demo.lib`,
then read back through the Liberty cells' `function`/`ff` groups.
"""

from __future__ import annotations

import json
from pathlib import Path
import re

import pytest

from asiclib import config, netlist_eq, tools
from asiclib.cli import main
from asiclib.errors import ASIClibError
from asiclib.netlist import Cell, Module, coarsen

REPO = Path(__file__).resolve().parents[2]
LIB = REPO / "examples" / "lib" / "demo.lib"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")


def _synth(tmp_path: Path, top: str, rtl: Path) -> Path:
    out = tmp_path / f"{top}_gl.v"
    script = (f'read_verilog -sv "{rtl.as_posix()}"; synth -top {top} -flatten; '
              f'dfflibmap -liberty "{LIB.as_posix()}"; abc -liberty "{LIB.as_posix()}"; opt_clean; '
              f'write_verilog -noattr "{out.as_posix()}"')
    r = tools.run([tools.require("yosys"), "-q", "-p", script], tmp_path)
    assert r.returncode == 0, r.stdout
    return out


def _design(tmp_path: Path, top: str, text: str | None = None, rtl: Path | None = None,
            netlist: Path | None = None, **kw) -> config.Design:
    if rtl is None:
        rtl = tmp_path / f"{top}.v"
        rtl.write_text(text, encoding="utf-8")
    d = config.from_files(top, [str(rtl)])
    d.netlist = [netlist or _synth(tmp_path, top, rtl)]
    d.liberty = [LIB]
    for k, v in kw.items():
        setattr(d, k, v)
    return d


@needs_tools
def test_uart_example(tmp_path):
    design = config.load(REPO / "examples" / "uart_tx" / "design.toml")
    matches, result = netlist_eq.prove(design, tmp_path)
    assert result.ok, result.render()
    assert result.label == "rtl_eq_netlist_from"
    assert [m.reg for m in matches if m.inverted] == ["tx"]   # resets to 1 on a clear-only flop


@needs_tools
def test_qn_only_flops(tmp_path):
    """No reset: synthesis uses the QN-only flop, so the true value sits behind
    two inverters (even parity)."""
    text = "module r(input clk, input [3:0] d, output reg [3:0] q); always @(posedge clk) q <= q + d; endmodule\n"
    design = _design(tmp_path, "r", text)
    assert "DFFHQNx1" in design.netlist[0].read_text()
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    assert len(matches) == 4 and not any(m.inverted for m in matches)


@needs_tools
@pytest.mark.parametrize("example, top", [("rr_arbiter", "rr_arbiter"), ("acc_pair", "acc_pair")])
def test_examples_synthesised(tmp_path, example, top):
    rtl = sorted((REPO / "examples" / example / "rtl").glob("*.v"))[0]
    base = config.load(REPO / "examples" / example / "design.toml")
    design = _design(tmp_path, top, rtl=rtl, clock=base.clock, reset=base.reset)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_mutant_netlist_fails(tmp_path, capsys):
    design = config.load(REPO / "examples" / "uart_tx" / "design.toml")
    text = design.netlist[0].read_text(encoding="utf-8")
    mutated, n = re.subn(r"\bNAND2x1\b", "NOR2x1", text, count=1)
    assert n == 1
    bad = tmp_path / "bad.v"
    bad.write_text(mutated, encoding="utf-8")
    manifest = tmp_path / "design.toml"
    manifest.write_text(f"""
[design]
top = "uart_tx"
sources = ["{design.sources[0].as_posix()}"]

[clock]
port = "clk"

[reset]
port = "rst_n"

[netlist]
sources = ["bad.v"]
liberty = ["{LIB.as_posix()}"]
""", encoding="utf-8")
    out = tmp_path / "reports"
    assert main(["check", str(manifest), "--only", "netlist", "--report", str(out), "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report == json.loads((out / "report.json").read_text(encoding="utf-8"))
    assert report["ok"] is False
    step = next(s for s in report["steps"] if s["name"] == "netlist")
    assert step["status"] == "FAIL" and step["log"]
    assert "## netlist: FAIL" in (out / "report.md").read_text(encoding="utf-8")


@needs_tools
def test_unmatched_flop_is_an_error(tmp_path):
    text = "module r(input clk, input d, output q); reg a; always @(posedge clk) a <= d; assign q = a; endmodule\n"
    rtl = tmp_path / "r.v"
    rtl.write_text(text, encoding="utf-8")
    gl = tmp_path / "gl.v"
    # `t` toggles every cycle: no RTL bit does, under any stimulus
    gl.write_text("module r(clk, d, q); input clk; input d; output q; wire t, nt, n1;\n"
                  "  DFFRx1 f (.CLK(clk), .D(d), .RN(1'b1), .Q(n1));\n"
                  "  XOR2x1 x (.A(n1), .B(t), .Y(q));\n"
                  "  INVx1 i (.A(t), .Y(nt));\n"
                  "  DFFRx1 g (.CLK(clk), .D(nt), .RN(1'b1), .Q(t));\nendmodule\n", encoding="utf-8")
    design = _design(tmp_path, "r", rtl=rtl, netlist=gl)
    with pytest.raises(ASIClibError, match="matches no RTL register"):
        netlist_eq.prove(design, tmp_path / "w")


def test_coarsen_compound_gates():
    cells = {
        "a": Cell("a", "$_AOI3_", {}, {"A": (1,), "B": (2,), "C": (3,), "Y": (4,)}, {}),
        "m": Cell("m", "$_NMUX_", {}, {"A": (1,), "B": (2,), "S": (3,), "Y": (5,)}, {}),
        "f": Cell("f", "$_DFF_NP1_", {}, {"C": (6,), "R": (1,), "D": (4,), "Q": (7,)}, {}),
    }
    mod = Module("t", {}, cells, {"x": (1, 2, 3, 4, 5, 6, 7)}, {})
    assert coarsen(mod) == 3
    kinds = sorted(c.type for c in mod.cells.values())
    assert kinds == ["$adff", "$and", "$mux", "$not", "$not", "$or"]
    f = mod.cells["f"]
    assert f.param("CLK_POLARITY") == 0 and f.param("ARST_POLARITY") == 1 and f.parameters["ARST_VALUE"] == "1"
