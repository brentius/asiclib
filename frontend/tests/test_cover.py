from __future__ import annotations

import json

import pytest

from asiclib import cli, config, cover, ir, tools
from asiclib.yosys import elaborate

pytestmark = pytest.mark.skipif(
    not tools.find("yosys") or not (tools.find("btormc") or tools.find("pono")),
    reason="needs yosys and btormc or pono",
)

COUNTER = """
module counter(input clk, input go, output reg [2:0] count);
  initial count = 0;
  always @(posedge clk) if (go && count < 3) count <= count + 1;
  always @* begin
    %s
  end
endmodule
"""


def _counter(tmp_path, checks):
    source = tmp_path / "counter.v"
    source.write_text(COUNTER % checks, encoding="utf-8")
    design = config.from_files("counter", [str(source)])
    model = ir.build(elaborate(design, tmp_path / "yosys"), design)
    return source, model


@pytest.mark.parametrize("engine", ["btormc", "pono"])
def test_cover_hits_at_the_bound(tmp_path, monkeypatch, engine):
    if not tools.find(engine):
        pytest.skip(f"needs {engine}")
    if engine == "pono":
        find = tools.find
        monkeypatch.setattr(tools, "find", lambda name: None if name == "btormc" else find(name))
    _, model = _counter(tmp_path, "if (go) cover (count == 3);")
    work = tmp_path / "covers"
    [result] = cover.run(model, work, bound=3)
    assert result.status == "reached", result.render()
    assert result.cycle == 3
    assert result.engine == engine
    assert result.initial_state == {"count": 0}
    assert result.inputs == [{"go": 1}] * 4
    assert result.witness.is_file()
    assert "sat\nb0" in result.witness.read_text(encoding="utf-8")
    assert result.vcd.is_file()
    trace = result.vcd.read_text(encoding="ascii")
    assert "$var wire 3" in trace and " count $end" in trace
    assert "#30\n" in trace and "b011" in trace
    assert result.as_dict()["cycle"] == 3
    [short] = cover.run(model, work, bound=2)
    assert short.status == "unreached", short.render()
    assert not result.witness.exists()
    assert not result.vcd.exists()


def test_check_covers_step_reports_and_warns(tmp_path, capsys):
    source = tmp_path / "counter.v"
    source.write_text(COUNTER % "if (go) cover (count == 3); cover (count == 7);", encoding="utf-8")
    design = tmp_path / "design.toml"
    design.write_text('[design]\ntop = "counter"\nsources = ["counter.v"]\n\n[clock]\nport = "clk"\n\n'
                      '[check]\ncover_bound = 6\n', encoding="utf-8")
    out = tmp_path / "reports"
    assert cli.main(["check", str(design), "--only", "covers", "--report", str(out), "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    step = next(s for s in report["steps"] if s["name"] == "covers")
    assert step["status"] == "PASS" and step["summary"].startswith("1 of 2 covers reached within 6 cycles")
    assert sorted(c["status"] for c in step["covers"]) == ["reached", "unreached"]
    assert any("not reached within 6 cycles" in w for w in report["warnings"])


@pytest.mark.parametrize("checks", [
    "cover (count == 7);",  # this counter saturates at 3
    "assume (!go); if (go) cover (count == 0);",  # the assumption blocks the cover enable
])
def test_cover_unreached_within_bound(tmp_path, checks):
    _, model = _counter(tmp_path, checks)
    [result] = cover.run(model, tmp_path / "covers", bound=8)
    assert result.status == "unreached", result.render()
    assert "unreached within bound 8" in result.render()
    assert "proof of unreachability" in result.render()
    assert result.witness is None


def test_cover_pono_does_not_require_a_legal_successor(tmp_path, monkeypatch):
    if not tools.find("pono"):
        pytest.skip("needs pono")
    find = tools.find
    monkeypatch.setattr(tools, "find", lambda name: None if name == "btormc" else find(name))
    _, model = _counter(tmp_path, "assume (count == 0 && go); cover (go);")
    [result] = cover.run(model, tmp_path / "covers", bound=0)
    assert result.status == "reached", result.render()
    assert result.cycle == 0
    assert result.inputs == [{"go": 1}]


def test_cover_cli_on_a_cover_only_design(tmp_path, capsys):
    source, _ = _counter(tmp_path, "cover (count == 0); cover (count == 7);")
    work = tmp_path / "covers"
    assert cli.main(["cover", "--top", "counter", str(source), "--bound", "0",
                     "--workdir", str(work), "--json"]) == 0
    results = json.loads(capsys.readouterr().out)
    assert {r["status"] for r in results} == {"reached", "unreached"}
    [reached] = [r for r in results if r["status"] == "reached"]
    assert reached["cycle"] == 0
    assert len(list(work.glob("cover_*.witness"))) == 1
