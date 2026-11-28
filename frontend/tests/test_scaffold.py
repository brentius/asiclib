"""`asiclib init`: scaffold a design.toml with regex parsing, no external tools."""

from __future__ import annotations

from pathlib import Path
import textwrap

import pytest

from asiclib import config, scaffold
from asiclib.cli import main
from asiclib.errors import ASIClibError


def write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(textwrap.dedent(text).lstrip(), encoding="utf-8")
    return path


TOP = """\
module top #(parameter W = 8) (
  input clk,
  input rst_n,
  input [W-1:0] d,
  output reg [W-1:0] q
);
  leaf #(.W(W)) u_leaf (.clk(clk), .d(d), .q(q));
endmodule
"""

LEAF = """\
module leaf #(parameter W = 8) (input clk, input [W-1:0] d, output reg [W-1:0] q);
  always @(posedge clk) q <= d;
endmodule
"""


def _project(tmp_path: Path) -> None:
    write(tmp_path / "rtl" / "top.v", TOP)
    write(tmp_path / "rtl" / "leaf.v", LEAF)


def test_init_infers_top_clock_reset(tmp_path):
    _project(tmp_path)
    path = scaffold.init(tmp_path)
    text = path.read_text(encoding="utf-8")
    assert 'sources = ["rtl/*.v"]' in text
    assert "[clock]" in text and 'port = "clk"' in text
    assert 'port = "rst_n"' in text and "active_low = true" in text

    design = config.load(path)
    assert design.name == design.top == "top"
    assert [source.name for source in design.sources] == ["leaf.v", "top.v"]
    assert design.clock == "clk"
    assert design.reset == "rst_n" and design.reset_active_low


def test_init_explicit_ports_and_active_high(tmp_path):
    write(tmp_path / "dut.v", """\
        module dut(input ck, input reset, input d, output q);
          assign q = d;
        endmodule
    """)
    path = scaffold.init(tmp_path, top="dut", clock="ck", reset="reset", active_low=False)
    design = config.load(path)
    assert design.top == "dut" and design.clock == "ck"
    assert design.reset == "reset" and not design.reset_active_low
    assert [source.name for source in design.sources] == ["dut.v"]


def test_init_non_ansi_ports_and_comments(tmp_path):
    write(tmp_path / "legacy.v", """\
        // module ghost(input clk, input rst_n); endmodule
        module legacy(clk, rst_n, a, y);
          input clk;
          input rst_n;
          input [3:0] a;
          output [3:0] y;
          /* module phantom(input clk); endmodule */
          assign y = a;
        endmodule
    """)
    design = config.load(scaffold.init(tmp_path))
    assert design.top == "legacy" and design.clock == "clk"
    assert design.reset == "rst_n" and design.reset_active_low
    assert [source.name for source in design.sources] == ["legacy.v"]


def test_init_active_low_from_explicit_name(tmp_path):
    write(tmp_path / "t.v", """\
        module t(input clk, input resetn, input d, output q);
          assign q = d;
        endmodule
    """)
    design = config.load(scaffold.init(tmp_path, reset="resetn"))
    assert design.reset == "resetn" and design.reset_active_low
    design = config.load(scaffold.init(tmp_path, reset="resetn", active_low=False, force=True))
    assert not design.reset_active_low


def test_init_leaves_ambiguous_values_commented(tmp_path):
    write(tmp_path / "comb.v", """\
        module comb(input a, input b, output y);
          assign y = a & b;
        endmodule
    """)
    path = scaffold.init(tmp_path)
    text = path.read_text(encoding="utf-8")
    assert "# [clock]" in text and "# [reset]" in text
    design = config.load(path)
    assert design.clock is None and design.reset is None


def test_init_refuses_ambiguous_top(tmp_path):
    write(tmp_path / "a.v", "module a(input clk, output y); assign y = clk; endmodule\n")
    write(tmp_path / "b.v", "module b(input clk, output y); assign y = clk; endmodule\n")
    with pytest.raises(ASIClibError, match="cannot infer the top module"):
        scaffold.init(tmp_path)


def test_init_refuses_to_overwrite(tmp_path):
    _project(tmp_path)
    path = scaffold.init(tmp_path)
    with pytest.raises(ASIClibError, match="already exists"):
        scaffold.init(tmp_path)
    scaffold.init(tmp_path, force=True)
    assert path.is_file()


def test_init_source_errors(tmp_path):
    with pytest.raises(ASIClibError, match="matched nothing"):
        scaffold.init(tmp_path)
    _project(tmp_path)
    with pytest.raises(ASIClibError, match="not found"):
        scaffold.init(tmp_path, top="nope")
    with pytest.raises(ASIClibError, match="not an input"):
        scaffold.init(tmp_path, clock="not_a_port")


def test_parse_ignores_comments_and_strings():
    text = """\
        // a stray quote " in a comment must not hide the module
        module t(input clk, output y);
          assign y = clk;
          initial $display("module ghost(input clk); endmodule");
        endmodule
    """
    assert [module.name for module in scaffold.parse(text)] == ["t"]


def test_init_active_flag_needs_reset(tmp_path):
    write(tmp_path / "comb.v", """\
        module comb(input a, output y);
          assign y = a;
        endmodule
    """)
    with pytest.raises(ASIClibError, match="needs a reset port"):
        scaffold.init(tmp_path, active_low=True)


def test_cli_init_with_several_sources(tmp_path):
    write(tmp_path / "top.v", TOP)
    write(tmp_path / "rtl" / "leaf.v", LEAF)
    assert main(["init", str(tmp_path), "--sources", "top.v", "rtl/*.v"]) == 0
    design = config.load(tmp_path / "design.toml")
    assert [source.name for source in design.sources] == ["top.v", "leaf.v"]


def test_cli_init(tmp_path, capsys):
    _project(tmp_path)
    assert main(["init", str(tmp_path)]) == 0
    out = capsys.readouterr().out
    assert "wrote" in out and "design.toml" in out
    assert config.load(tmp_path / "design.toml").top == "top"
