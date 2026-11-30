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


# ---------------------------------------------------------------------------
# APB
# ---------------------------------------------------------------------------

def test_parse_new_protocols(tmp_path):
    # apb, axi_lite and spi all parse; cpol/cpha are required and 0/1
    assert protocols.parse("x", {"a": {"protocol": "apb", "role": "master", "psel": "p_sel",
                                       "penable": "p_en", "pwrite": "p_wr", "paddr": "p_a",
                                       "pwdata": "p_wd", "pready": "p_rdy", "prdata": "p_rd"}})[0].role == "master"
    spi = {"protocol": "spi", "role": "controller", "cpol": 0, "cpha": 1,
           "sclk": "s", "cs_n": "c", "mosi": "o", "miso": "i"}
    assert protocols.parse("x", {"s": spi})[0].params == {"cpol": 0, "cpha": 1}
    for bad, msg in [({**spi, "cpol": 2}, "cpol"), ({k: v for k, v in spi.items() if k != "cpha"}, "cpha"),
                     ({**spi, "cpol": "0"}, "cpol")]:
        with pytest.raises(ASIClibError, match=msg):
            protocols.parse("x", {"s": bad})


APB_MASTER = """
module apb_master (
    input  wire        clk, rst_n,
    input  wire        pready,
    input  wire [7:0]  prdata,
    output reg         psel, penable, pwrite,
    output reg  [7:0]  paddr, pwdata
);
    reg [1:0] st;
    localparam IDLE = 2'd0, SETUP = 2'd1, ACCESS = 2'd2;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin
            psel <= 0; penable <= 0; pwrite <= 0; paddr <= 0; pwdata <= 0; st <= IDLE;
        end else case (st)
            IDLE:  begin psel <= 1; penable <= 0; pwrite <= 1; paddr <= paddr + 1; pwdata <= pwdata + 1; st <= SETUP; end
            SETUP: begin penable <= 1; st <= ACCESS; end
            ACCESS: begin
                if (pready) begin psel <= 0; penable <= 0; st <= IDLE; end
                else penable <= 1;
            end
        endcase
endmodule
"""

APB_MASTER_BAD = APB_MASTER.replace(
    "else penable <= 1;", "else begin penable <= 1; paddr <= paddr + 1; end")


def _apb_spec(role: str) -> dict:
    return {"protocol": "apb", "role": role, "psel": "psel", "penable": "penable",
            "pwrite": "pwrite", "paddr": "paddr", "pwdata": "pwdata",
            "pready": "pready", "prdata": "prdata"}


@needs_tools
def test_apb_master_ok(tmp_path):
    d = _design(tmp_path, "apb_master", APB_MASTER, {"p": _apb_spec("master")})
    model, result = _prove(d, tmp_path)
    assert len(model.asserts()) == 6 and len(model.assumes()) == 0
    assert result.ok, result.render()


@needs_tools
def test_apb_master_changes_addr_during_wait_is_refuted(tmp_path):
    d = _design(tmp_path, "apb_master", APB_MASTER_BAD, {"p": _apb_spec("master")})
    _, result = _prove(d, tmp_path)
    assert result.status == "refuted", result.render()


@needs_tools
@pytest.mark.parametrize("setup", ["skipped", "stalled"])
def test_apb_requires_one_setup_cycle(tmp_path, setup):
    if setup == "skipped":
        rtl = APB_MASTER.replace("psel <= 1; penable <= 0;", "psel <= 1; penable <= 1;")
    else:
        rtl = APB_MASTER.replace("penable <= 1; st <= ACCESS;", "penable <= 0; st <= SETUP;")
    d = _design(tmp_path, "apb_master", rtl, {"p": _apb_spec("master")})
    _, result = _prove(d, tmp_path)
    assert result.status == "refuted", result.render()


@needs_tools
def test_apb_role_must_match_port_directions(tmp_path):
    # a slave drives pready/prdata and receives the rest; a master is the mirror
    d = _design(tmp_path, "apb_master", APB_MASTER, {"p": _apb_spec("slave")})
    with pytest.raises(ASIClibError, match="check `role`"):
        protocols.wrapper_text(d, elaborate(d, tmp_path / "y"), d.interfaces)


@needs_tools
def test_apb_unselected_slave_can_see_shared_enable(tmp_path):
    rtl = """
module apb_slave (input clk, rst_n, psel, penable, pwrite,
                  input [7:0] paddr, pwdata, output pready, output [7:0] prdata);
    reg armed = 0;
    always @(posedge clk) if (!rst_n) armed <= 1;
    assign pready = 1'b1;
    assign prdata = 8'b0;
    // This assertion must fail when the master accesses another slave.
    always @* if (rst_n && armed && !psel) assert (!penable);
endmodule
"""
    d = _design(tmp_path, "apb_slave", rtl, {"p": _apb_spec("slave")})
    _, result = _prove(d, tmp_path)
    assert result.status == "refuted", result.render()


# ---------------------------------------------------------------------------
# AXI-Lite
# ---------------------------------------------------------------------------

AXI_MANAGER = """
module axi_manager (
    input  wire        clk, rst_n,
    output reg         awvalid, output reg [7:0] awaddr, input wire awready,
    output reg         wvalid,  output reg [7:0] wdata,  output reg [3:0] wstrb, input wire wready,
    input  wire        bvalid,  input  wire [1:0] bresp, output reg bready,
    output reg         arvalid, output reg [7:0] araddr, input wire arready,
    input  wire        rvalid,  input  wire [1:0] rresp, input wire [7:0] rdata, output reg rready
);
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            awvalid <= 0; awaddr <= 0; wvalid <= 0; wdata <= 0; wstrb <= 0;
            arvalid <= 0; araddr <= 0; bready <= 0; rready <= 0;
        end else begin
            if (awvalid && awready) awvalid <= 0;
            else if (!awvalid) begin awvalid <= 1; awaddr <= awaddr ^ 8'h80; end
            if (wvalid && wready) wvalid <= 0;
            else if (!wvalid) begin wvalid <= 1; wdata <= wdata ^ 8'h5a; wstrb <= 4'b1111; end
            if (arvalid && arready) arvalid <= 0;
            else if (!arvalid) begin arvalid <= 1; araddr <= araddr ^ 8'h40; end
            bready <= 1; rready <= 1;
        end
    end
endmodule
"""

AXI_MANAGER_BAD = AXI_MANAGER.replace(
    "else if (!awvalid) begin awvalid <= 1; awaddr <= awaddr ^ 8'h80; end",
    "else if (!awvalid) begin awvalid <= 1; awaddr <= awaddr ^ 8'h80; end\n"
    "            else awaddr <= awaddr + 1;")

AXI = {
    "protocol": "axi_lite", "role": "manager",
    "awaddr": "awaddr", "awvalid": "awvalid", "awready": "awready",
    "wdata": "wdata", "wstrb": "wstrb", "wvalid": "wvalid", "wready": "wready",
    "bresp": "bresp", "bvalid": "bvalid", "bready": "bready",
    "araddr": "araddr", "arvalid": "arvalid", "arready": "arready",
    "rdata": "rdata", "rresp": "rresp", "rvalid": "rvalid", "rready": "rready",
}


@needs_tools
def test_axi_lite_manager_ok(tmp_path):
    d = _design(tmp_path, "axi_manager", AXI_MANAGER, {"m": AXI})
    model, result = _prove(d, tmp_path)
    assert len(model.asserts()) == 3 and len(model.assumes()) == 2  # aw/w/ar owned; b/r assumed
    assert result.ok, result.render()


@needs_tools
def test_axi_lite_manager_changes_addr_during_stall_is_refuted(tmp_path):
    d = _design(tmp_path, "axi_manager", AXI_MANAGER_BAD, {"m": AXI})
    _, result = _prove(d, tmp_path)
    assert result.status == "refuted", result.render()


@needs_tools
def test_axi_lite_channels_are_independent(tmp_path):
    # each channel's rule references only its own signals: no cross-channel ordering
    import re
    d = _design(tmp_path, "axi_manager", AXI_MANAGER, {"m": AXI})
    _, text = protocols.wrapper_text(d, elaborate(d, tmp_path / "y"), d.interfaces)
    aw_rule = next(l for l in text.splitlines() if "m_aw_stall_q" in l and "||" in l)
    assert "awvalid" in aw_rule and "awaddr" in aw_rule and "m_aw_data_q" in aw_rule
    foreign = ("wvalid", "wdata", "wstrb", "wready", "bvalid", "bresp", "bready",
               "arvalid", "araddr", "arready", "rvalid", "rdata", "rresp", "rready")
    for sig in foreign:
        assert not re.search(rf"\b{re.escape(sig)}\b", aw_rule), f"aw rule mentions {sig}"


# ---------------------------------------------------------------------------
# SPI
# ---------------------------------------------------------------------------

SPI_CTRL = """
module spi_ctrl (
    input  wire clk, rst_n,
    output reg sclk, cs_n, mosi,
    input  wire miso
);
    reg [2:0] cnt;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin sclk <= 0; cs_n <= 1; mosi <= 0; cnt <= 0; end
        else begin
            cnt <= cnt + 1;
            case (cnt)
                3'd0: begin cs_n <= 1; sclk <= 0; end
                3'd1: begin cs_n <= 0; sclk <= 0; end  // assert CS while sclk idle
                3'd2: sclk <= 1;
                3'd3: sclk <= 0;
                3'd4: sclk <= 1;
                3'd5: sclk <= 0;
                3'd6: cs_n <= 1;                        // release CS while sclk idle
                default: sclk <= 0;
            endcase
        end
endmodule
"""

SPI_BAD = """
module spi_ctrl (
    input  wire clk, rst_n,
    output reg sclk, cs_n, mosi,
    input  wire miso
);
    // a free-running clock with CS always deasserted: toggles sclk while idle
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin sclk <= 0; cs_n <= 1; mosi <= 0; end
        else begin sclk <= ~sclk; cs_n <= 1; mosi <= 0; end
endmodule
"""


def _spi_spec(role: str) -> dict:
    return {"protocol": "spi", "role": role, "cpol": 0, "cpha": 0,
            "sclk": "sclk", "cs_n": "cs_n", "mosi": "mosi", "miso": "miso"}


@needs_tools
def test_spi_controller_ok(tmp_path):
    d = _design(tmp_path, "spi_ctrl", SPI_CTRL, {"f": _spi_spec("controller")})
    model, result = _prove(d, tmp_path)
    assert len(model.asserts()) == 3 and len(model.assumes()) == 1
    assert result.ok, result.render()


@needs_tools
def test_spi_toggling_sclk_while_deselected_is_refuted(tmp_path):
    d = _design(tmp_path, "spi_ctrl", SPI_BAD, {"f": _spi_spec("controller")})
    _, result = _prove(d, tmp_path)
    assert result.status == "refuted", result.render()


@needs_tools
@pytest.mark.parametrize(("phase", "expected"), [(0, "refuted"), (1, "proved")])
def test_spi_data_transition_depends_on_sampling_edge(tmp_path, phase, expected):
    # A leading-edge data change is a shift in mode 1 and a sampling violation in mode 0.
    rtl = SPI_CTRL.replace("3'd2: sclk <= 1;", "3'd2: begin sclk <= 1; mosi <= ~mosi; end")
    spec = {**_spi_spec("controller"), "cpha": phase}
    d = _design(tmp_path, "spi_ctrl", rtl, {"f": spec})
    _, result = _prove(d, tmp_path)
    assert result.status == expected, result.render()
