"""Interface protocols (asiclib.protocols) and `asiclib check`.

The proofs run Yosys, pono and Lean, so they are skipped when a tool is missing.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path

import pytest

from asiclib import check, config, invariant, ir, protocols, tools
from asiclib.errors import ASIClibError
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
SKID = REPO / "examples" / "skid_buffer" / "design.toml"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "pono", "lake")),
    reason="needs yosys, pono and lake")


def test_parse_rejects_bad_tables(tmp_path):
    good = {"protocol": "valid_ready", "role": "source", "valid": "v", "ready": "r", "data": "d"}
    assert protocols.parse("x", {"m": good})[0].signals["data"] == ["d"]
    for bad, msg in [({**good, "protocol": "axi"}, "protocol"), ({**good, "role": "both"}, "role"),
                     ({k: v for k, v in good.items() if k != "ready"}, "ready"),
                     ({**good, "extra": 1}, "unknown"), ({**good, "valid": ["a", "b"]}, "one port")]:
        with pytest.raises(ASIClibError, match=msg):
            protocols.parse("x", {"m": bad})


def test_config_check_section(tmp_path):
    (tmp_path / "a.v").write_text("module a(input clk); endmodule\n", encoding="utf-8")
    base = '[design]\ntop = "a"\nsources = ["a.v"]\n'
    (tmp_path / "d.toml").write_text(base + '[check]\ncycles = 10\nskip = ["netlist"]\n', encoding="utf-8")
    d = config.load(tmp_path / "d.toml")
    assert d.check["cycles"] == 10 and d.check["skip"] == ["netlist"]
    (tmp_path / "e.toml").write_text(base + '[check]\nskip = ["lint"]\n', encoding="utf-8")
    with pytest.raises(ASIClibError, match="unknown steps"):
        config.load(tmp_path / "e.toml")


@needs_tools
def test_role_must_match_port_directions(tmp_path):
    d = config.load(SKID)
    flipped = [replace(i, role="sink" if i.role == "source" else "source") for i in d.interfaces]
    with pytest.raises(ASIClibError, match="check `role`"):
        protocols.wrapper_text(d, elaborate(d, tmp_path / "y"), flipped)


def _prove(design, tmp_path: Path, timeout: float = 120):
    wrapped = protocols.wrap(design, elaborate(design, tmp_path / "y"), design.interfaces, tmp_path / "w")
    model = ir.build(elaborate(wrapped, tmp_path / "y2"), wrapped)
    return model, invariant.prove(model, tmp_path / "p", timeout)


@needs_tools
def test_skid_buffer_meets_valid_ready(tmp_path):
    model, result = _prove(config.load(SKID), tmp_path)
    assert len(model.asserts()) == 1 and len(model.assumes()) == 1  # m: obligation; s: premise
    assert result.ok, result.render()


BUGGY = """
module drop (input clk, input rst_n, input m_ready, output reg m_valid, output reg [3:0] m_data);
  // drops m_valid after two stalled cycles: a valid/ready source violation
  reg [1:0] waited;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin m_valid <= 0; m_data <= 0; waited <= 0; end
    else if (!m_valid) begin m_valid <= 1; m_data <= m_data + 1; waited <= 0; end
    else if (m_ready) m_valid <= 0;
    else if (waited == 2) m_valid <= 0;
    else waited <= waited + 1;
endmodule
"""

REQACK = """
module req4 (input clk, input rst_n, input go, input ack, output reg req);
  // a four-phase requester: raise req on go, hold it until ack, drop it, wait for ack low
  always @(posedge clk or negedge rst_n)
    if (!rst_n) req <= 0;
    else if (!req && !ack && go) req <= 1;
    else if (req && ack) req <= 0;
endmodule
"""


def _design(tmp_path: Path, top: str, text: str, interfaces: dict) -> config.Design:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    d = config.from_files(top, [src])
    return replace(d, clock="clk", reset="rst_n", interfaces=protocols.parse("t", interfaces))


@needs_tools
def test_dropped_valid_is_refuted(tmp_path):
    d = _design(tmp_path, "drop", BUGGY, {"m": {"protocol": "valid_ready", "role": "source",
                                                "valid": "m_valid", "ready": "m_ready", "data": "m_data"}})
    _, result = _prove(d, tmp_path)
    assert result.status == "refuted", result.render()


@needs_tools
def test_req_ack_source(tmp_path):
    spec = {"protocol": "req_ack", "role": "source", "req": "req", "ack": "ack"}
    d = _design(tmp_path, "req4", REQACK, {"h": spec})
    model, result = _prove(d, tmp_path)
    assert len(model.asserts()) == 2 and len(model.assumes()) == 2
    assert result.ok, result.render()
    # a requester that drops req before the ack breaks the req rules
    broken = REQACK.replace("else if (req && ack) req <= 0;", "else if (req) req <= 0;")
    d2 = _design(tmp_path / "b", "req4", broken, {"h": spec})
    _, r2 = _prove(d2, tmp_path / "b")
    assert r2.status == "refuted", r2.render()


@needs_tools
def test_check_report(tmp_path):
    report = check.run(REPO / "examples" / "rr_arbiter" / "design.toml", tmp_path, only=["prove"])
    by = {s.name: s.status for s in report.steps}
    assert by["inventory"] == by["model"] == by["prove"] == check.PASS, report.render()
    assert by["difftest"] == check.SKIP and report.ok
    j, m = check.write(report, tmp_path / "r")
    assert "PROVED" in m.read_text(encoding="utf-8") and j.is_file()
