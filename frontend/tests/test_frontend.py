"""Frontend tests. Elaboration tests need Yosys and are skipped without it."""

from pathlib import Path
import textwrap

import pytest

from asiclib import config, tools
from asiclib.cli import main
from asiclib.errors import ASIClibError
from asiclib.inventory import classify, inventory
from asiclib.netlist import param_int
from asiclib.yosys import elaborate, script

ROOT = Path(__file__).resolve().parents[2]
UART = ROOT / "examples" / "uart_tx" / "design.toml"
needs_yosys = pytest.mark.skipif(tools.find("yosys") is None, reason="yosys not found")


def write(tmp_path, name, text):
    path = tmp_path / name
    path.write_text(textwrap.dedent(text), encoding="utf-8")
    return path


def test_param_int():
    assert param_int("00000000000000000000000000001010") == 10
    assert param_int("1111", signed=True) == -1
    with pytest.raises(ASIClibError):
        param_int("x01")


def test_classify():
    assert classify("$add") == "combinational"
    assert classify("$dff") == "register"
    assert classify("$mem_v2") == "memory"
    assert classify("$assert") == "formal"
    assert classify("$dlatch") == "register"
    assert classify("$dlatchsr") == "later"
    assert classify("$_AND_") == "gate"
    assert classify("$frobnicate") == "unknown"
    assert classify("my_module") == "instance"


def test_config_load():
    design = config.load(UART)
    assert design.top == "uart_tx"
    assert design.clock == "clk" and design.reset == "rst_n" and design.reset_active_low
    assert [p.name for p in design.sources] == ["uart_tx.v"]


def test_config_errors(tmp_path):
    bad = write(tmp_path, "design.toml", '[design]\ntop = "t"\nsources = ["missing/*.v"]\n')
    with pytest.raises(ASIClibError, match="matched nothing"):
        config.load(bad)
    bad.write_text('[design]\ntop = "t"\nsources = []\n[clocks]\n', encoding="utf-8")
    with pytest.raises(ASIClibError, match="unknown sections"):
        config.load(bad)


def test_script_recipe(tmp_path):
    text = script(config.load(UART), tmp_path / "out.json")
    for step in ("hierarchy -check -top uart_tx", "proc", "flatten -noscopeinfo",
                 "memory -nomap", "dffunmap", "write_json"):
        assert step in text


@needs_yosys
def test_uart_inventory_ready():
    report = inventory(elaborate(config.load(UART)))
    (top,) = report.modules
    assert report.issues == []
    assert top.inputs == {"clk": 1, "rst_n": 1, "start": 1, "data": 8}
    assert top.outputs == {"tx": 1, "busy": 1}
    assert top.register_bits == 1 + 10 + 4 + 2
    assert len(top.clocks) == 1 and len(top.async_resets) == 1


@needs_yosys
def test_inventory_flags(tmp_path):
    src = write(tmp_path, "t.v", """
        module bb(input a, output y);
        endmodule
        module t(input c1, input c2, input en, input [3:0] a, input [1:0] wa, ra,
                 output reg [3:0] q, output reg l, output [3:0] r, output y);
            reg [3:0] mem [0:3];
            always @(posedge c1) begin mem[wa] <= a; q <= a; end
            assign r = mem[ra];
            always @(posedge c2) l <= en;
            reg lat; always @* if (en) lat = a[0];
            bb u_bb(.a(lat), .y(y));
        endmodule
    """)
    design = config.from_files("t", [src])
    design.blackboxes = ["bb"]
    report = inventory(elaborate(design))
    issues = " | ".join(report.issues)
    assert "2 clock domains" in issues
    assert "blackbox bb x1" in issues
    assert [(words, width) for _, words, width in report.modules[0].memories] == [(4, 4)]
    # the level-sensitive latch is modelled now: counted as a register, not flagged
    top = report.modules[0]
    assert top.register_bits >= 4 + 1 + 1  # q, l, and the latch bit


@needs_yosys
def test_cli_inventory(capsys):
    assert main(["inventory", str(UART)]) == 0
    assert "ready: every cell kind is modelled" in capsys.readouterr().out



@needs_yosys
def test_checked_in_model_is_fresh(tmp_path):
    """`lean/ASIClibTest/Gen/UartTx.lean` is exactly what `asiclib gen` emits."""
    out = tmp_path / "UartTx.lean"
    assert main(["gen", str(UART), "-o", str(out)]) == 0
    checked = Path(__file__).resolve().parents[2] / "lean" / "ASIClibTest" / "Gen"
    assert out.read_text(encoding="utf-8") == (checked / "UartTx.lean").read_text(encoding="utf-8")
    man = out.with_suffix(".manifest.json")
    assert man.read_text(encoding="utf-8") == (checked / "UartTx.manifest.json").read_text(encoding="utf-8")
