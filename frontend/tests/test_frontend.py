"""Frontend tests. Elaboration tests need Yosys and are skipped without it."""

from pathlib import Path
import textwrap

import pytest

from asiclib import config, tools, yosys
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
    assert classify("$dlatchsr") == "register"
    assert classify("$ff") == "later"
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


def test_inputs_digest_tracks_transitive_includes(tmp_path):
    inc = tmp_path / "include"
    inc.mkdir()
    fallback = tmp_path / "fallback"
    fallback.mkdir()
    src = write(tmp_path, "top.sv", '''
        // `include "ignored.vh"
        /* `include "ignored.vh" */
        `include "top.vh"
        `include "top.vh"
        module top;
          localparam text = "text with `include \\\"ignored.vh\\\" inside it";
        endmodule
    ''')
    header = write(inc, "top.vh", '`include /* nested */ "nested.svh"\n`include "missing.vh"\n')
    nested = write(inc, "nested.svh", '`include "top.vh"\n`define VALUE 1\n')
    ignored = write(inc, "ignored.vh", "`define IGNORED 1\n")
    shadowed = write(fallback, "top.vh", "`define SHADOWED 1\n")
    design = config.from_files("top", [src], [inc, fallback])
    digest = yosys.inputs_digest(design)
    assert len(digest) == 64 and int(digest, 16) >= 0
    assert yosys.inputs_digest(design) == digest

    ignored.write_text("`define IGNORED 2\n", encoding="utf-8")
    shadowed.write_text("`define SHADOWED 2\n", encoding="utf-8")
    assert yosys.inputs_digest(design) == digest

    nested.write_text('`include "top.vh"\n`define VALUE 2\n', encoding="utf-8")
    after_nested_edit = yosys.inputs_digest(design)
    assert after_nested_edit != digest

    header.write_text(header.read_text(encoding="utf-8") + "`define HEADER 1\n", encoding="utf-8")
    after_header_edit = yosys.inputs_digest(design)
    assert after_header_edit != after_nested_edit

    write(inc, "missing.vh", "")
    assert yosys.inputs_digest(design) != after_header_edit


def test_inputs_digest_tracks_effective_settings_and_design_file(tmp_path):
    write(tmp_path, "top.sv", "module top; endmodule\n")
    toml = '[design]\ntop = "top"\nsources = ["top.sv"]\n'
    design_path = write(tmp_path, "design.toml", toml)
    design = config.load(design_path)
    effective_digest = yosys.inputs_digest(design)
    design.defines = {"WIDTH": "8", "DEPTH": "4"}
    changed_digest = yosys.inputs_digest(design)
    assert changed_digest != effective_digest
    design.defines = {"DEPTH": "4", "WIDTH": "8"}
    assert yosys.inputs_digest(design) == changed_digest

    file_digest = yosys.inputs_digest(design, str(design_path))
    design_path.write_text(toml + "# comment-only configuration change\n", encoding="utf-8")
    assert yosys.inputs_digest(design, design_path) != file_digest
    assert yosys.inputs_digest(design) == changed_digest


@pytest.mark.parametrize("kind", ["liberty", "netlist", "netlist_stimulus", "spec"])
def test_inputs_digest_tracks_verification_files(tmp_path, kind):
    src = write(tmp_path, "top.sv", "module top; endmodule\n")
    verification_file = write(tmp_path, kind, "original contents\n")
    design = config.from_files("top", [src])
    if kind == "spec":
        design.spec = config.SpecConfig(verification_file, "Top.correct")
    elif kind == "netlist_stimulus":
        design.netlist_stimulus = verification_file
    else:
        setattr(design, kind, [verification_file])
    original = yosys.inputs_digest(design)

    verification_file.write_text("changed contents\n", encoding="utf-8")
    assert yosys.inputs_digest(design) != original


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
