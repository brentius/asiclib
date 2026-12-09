"""Interface protocols (asiclib.protocols) and `asiclib check`.

The proofs run Yosys, pono and Lean, so they are skipped when a tool is missing.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path

import pytest

from asiclib import btor, check, config, invariant, ir, protocols, tools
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
    # aw/w/ar stall rules owned; b/r stall, b/r ordering and three outstanding bounds assumed
    assert len(model.asserts()) == 3 and len(model.assumes()) == 7
    assert result.ok, result.render()


@needs_tools
def test_axi_lite_manager_changes_addr_during_stall_is_refuted(tmp_path):
    d = _design(tmp_path, "axi_manager", AXI_MANAGER_BAD, {"m": AXI})
    _, result = _prove(d, tmp_path)
    assert result.status == "refuted", result.render()


@needs_tools
def test_axi_lite_channel_stall_rules_are_independent(tmp_path):
    # each channel's stall rule references only its own signals (ordering is separate rules)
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


# ---------------------------------------------------------------------------
# Rule labels, and which rule a buggy design breaks
# ---------------------------------------------------------------------------

def _failing(model, work: Path, bound: int = 20) -> set[str]:
    """The labels of the assertions that fail on their own: a BMC run per
    assertion, under all of the model's assumptions."""
    import re
    from concurrent.futures import ThreadPoolExecutor
    pono = invariant.find_pono()
    work.mkdir(parents=True, exist_ok=True)
    premises = model.assumes()

    def one(item):
        i, chk = item
        path = work / f"one_{i}.btor"
        path.write_text(btor.emit(replace(model, checks=premises + [chk])), encoding="utf-8")
        out = tools.run([pono, "-e", "bmc", "-k", str(bound), path], work, timeout=300).stdout
        return chk.origin if "sat" in out.split() else None

    with ThreadPoolExecutor(max_workers=4) as pool:
        hits = [o for o in pool.map(one, enumerate(model.asserts())) if o]
    return {re.match(r"\S+ \\?(\S+)", o).group(1) for o in hits}


def _refuted_by(design, tmp_path: Path, *labels: str) -> None:
    """`design` is refuted, and exactly the rules `labels` fail."""
    model, result = _prove(design, tmp_path)
    assert result.status == "refuted", result.render()
    assert _failing(model, tmp_path / "one") == set(labels)


def _labels(model, flavor: str) -> list[str]:
    checks = model.asserts() if flavor == "assert" else model.assumes()
    return sorted(c.origin.split()[1].lstrip("\\") for c in checks)


def test_parse_options_and_optional_signals():
    axis = {"protocol": "axi_stream", "role": "source", "tvalid": "v", "tready": "r", "tdata": "d"}
    itf = protocols.parse("x", {"s": axis})[0]
    assert set(itf.signals) == {"tvalid", "tready", "tdata"} and itf.params == {"tkeep_nonzero": 0}
    assert protocols.parse("x", {"s": {**axis, "tkeep": "k", "tkeep_nonzero": 1}})[0].params["tkeep_nonzero"] == 1
    lite = {"protocol": "axi_lite", "role": "manager", **{k: k for k in protocols.PROTOCOLS["axi_lite"].keys}}
    assert protocols.parse("x", {"m": lite})[0].params == {"max_outstanding": 4}
    assert protocols.parse("x", {"m": {**lite, "max_outstanding": 1}})[0].params == {"max_outstanding": 1}
    wb = {"protocol": "wishbone", "role": "master", "cyc": "c", "stb": "s", "we": "w", "adr": "a", "ack": "k"}
    assert set(protocols.parse("x", {"w": wb})[0].signals) == {"cyc", "stb", "we", "adr", "ack"}
    gray = {"protocol": "cdc_gray", "role": "source", "ptr": "p", "clock": "clk_a"}
    assert protocols.parse("x", {"g": gray})[0].clock == "clk_a"
    for bad, msg in [({**lite, "max_outstanding": 0}, "max_outstanding"),
                     ({**lite, "max_outstanding": "4"}, "max_outstanding"),
                     ({**axis, "tkeep_nonzero": 1}, "needs `tkeep`"),
                     ({**axis, "tkeep_nonzero": 2, "tkeep": "k"}, "tkeep_nonzero"),
                     ({k: v for k, v in axis.items() if k != "tdata"}, "needs `tdata`"),
                     ({k: v for k, v in wb.items() if k != "ack"}, "needs `ack`"),
                     ({**gray, "role": "both"}, "role")]:
        with pytest.raises(ASIClibError, match=msg):
            protocols.parse("x", {"m": bad})


# ---------------------------------------------------------------------------
# AXI-Lite cross-channel ordering
# ---------------------------------------------------------------------------

AXI_SUB = """
module axi_sub (
    input  wire       clk, rst_n,
    input  wire       awvalid, input wire [7:0] awaddr, output wire awready,
    input  wire       wvalid,  input wire [7:0] wdata,  input wire [3:0] wstrb, output wire wready,
    output reg        bvalid,  output reg [1:0] bresp,  input wire bready,
    input  wire       arvalid, input wire [7:0] araddr, output wire arready,
    output reg        rvalid,  output reg [7:0] rdata,  output reg [1:0] rresp, input wire rready
);
    // one register; takes AW and W in either order, then answers B; one read at a time
    reg aw_got, w_got;
    reg [7:0] mem, addr_q;
    assign awready = !aw_got && !bvalid;
    assign wready  = !w_got && !bvalid;
    assign arready = !rvalid;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin
            aw_got <= 0; w_got <= 0; bvalid <= 0; bresp <= 0; mem <= 0; addr_q <= 0;
            rvalid <= 0; rdata <= 0; rresp <= 0;
        end else begin
            if (awvalid && awready) begin aw_got <= 1; addr_q <= awaddr; end
            if (wvalid && wready) begin w_got <= 1; mem <= wdata; end
            if (aw_got && w_got && !bvalid) begin
                bvalid <= 1; bresp <= {addr_q[7], 1'b0}; aw_got <= 0; w_got <= 0;
            end else if (bvalid && bready) bvalid <= 0;
            if (arvalid && arready) begin rvalid <= 1; rdata <= mem ^ araddr; rresp <= {araddr[0], 1'b0}; end
            else if (rvalid && rready) rvalid <= 0;
        end
endmodule
"""


def _axi_sub(tmp_path: Path, rtl: str = AXI_SUB, **options):
    return _design(tmp_path, "axi_sub", rtl, {"s": {**AXI, "role": "subordinate", **options}})


@needs_tools
def test_axi_lite_subordinate_ok(tmp_path):
    model, result = _prove(_axi_sub(tmp_path), tmp_path)
    assert _labels(model, "assert") == ["s__b_hold", "s__b_order", "s__r_hold", "s__r_order"]
    assert _labels(model, "assume") == ["s__ar_bound", "s__ar_hold", "s__aw_bound", "s__aw_hold",
                                        "s__w_bound", "s__w_hold"]
    assert result.ok, result.render()
    assert "all assertion enables reachable" in result.vacuity, result.vacuity


@needs_tools
def test_axi_lite_bound_is_configurable(tmp_path):
    d = _axi_sub(tmp_path, max_outstanding=1)
    _, text = protocols.wrapper_text(d, elaborate(d, tmp_path / "y"), d.interfaces)
    assert "reg [0:0] s_aw_out_q" in text and "if (asiclib_live && awvalid) s__aw_bound: assume (s_aw_out_q < 1'd1);" in text
    # the design subordinate's bound restricts the manager's VALID; a design manager's, the READY
    m = _design(tmp_path / "m", "axi_manager", AXI_MANAGER, {"m": AXI})
    _, text = protocols.wrapper_text(m, elaborate(m, tmp_path / "ym"), m.interfaces)
    assert "if (asiclib_live && awready) m__aw_bound: assume (m_aw_out_q < 3'd4);" in text


@needs_tools
def test_axi_lite_b_before_w_is_refuted(tmp_path):
    rtl = AXI_SUB.replace("if (aw_got && w_got && !bvalid)", "if (aw_got && !bvalid)")
    _refuted_by(_axi_sub(tmp_path, rtl), tmp_path, "s__b_order")


@needs_tools
def test_axi_lite_r_without_ar_is_refuted(tmp_path):
    rtl = AXI_SUB.replace("if (arvalid && arready) begin rvalid <= 1;", "if (!rvalid) begin rvalid <= 1;")
    _refuted_by(_axi_sub(tmp_path, rtl), tmp_path, "s__r_order")


@needs_tools
def test_axi_lite_rdata_changes_during_stall_is_refuted(tmp_path):
    rtl = AXI_SUB.replace("else if (rvalid && rready) rvalid <= 0;",
                          "else if (rvalid && rready) rvalid <= 0;\n"
                          "            else if (rvalid) rdata <= rdata + 1;")
    _refuted_by(_axi_sub(tmp_path, rtl), tmp_path, "s__r_hold")


AXI_MANAGER_OWED = """
module axi_owed (
    input  wire        clk, rst_n,
    output reg         awvalid, output reg [7:0] awaddr, input wire awready,
    output reg         wvalid,  output reg [7:0] wdata,  output reg [3:0] wstrb, input wire wready,
    input  wire        bvalid,  input  wire [1:0] bresp, output wire bready,
    output reg         arvalid, output reg [7:0] araddr, input wire arready,
    input  wire        rvalid,  input  wire [1:0] rresp, input wire [7:0] rdata, output wire rready
);
    // one write and one read in flight; relies on responses only answering its requests
    reg aw_done, w_done, ar_done, armed;
    assign bready = 1'b1;
    assign rready = 1'b1;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin
            awvalid <= 0; awaddr <= 0; wvalid <= 0; wdata <= 0; wstrb <= 0; arvalid <= 0; araddr <= 0;
            aw_done <= 0; w_done <= 0; ar_done <= 0; armed <= 1;
        end else begin
            if (awvalid && awready) begin awvalid <= 0; aw_done <= 1; end
            else if (!awvalid && !aw_done) begin awvalid <= 1; awaddr <= awaddr + 1; end
            if (wvalid && wready) begin wvalid <= 0; w_done <= 1; end
            else if (!wvalid && !w_done) begin wvalid <= 1; wdata <= wdata ^ 8'h5a; wstrb <= 4'hf; end
            if (bvalid) begin aw_done <= 0; w_done <= 0; end
            if (arvalid && arready) begin arvalid <= 0; ar_done <= 1; end
            else if (!arvalid && !ar_done) begin arvalid <= 1; araddr <= araddr + 3; end
            if (rvalid) ar_done <= 0;
        end
    always @* if (armed && rst_n) begin
        assert (!bvalid || (aw_done && w_done));
        assert (!rvalid || ar_done);
    end
endmodule
"""


@needs_tools
def test_axi_lite_manager_relies_on_response_ordering(tmp_path):
    # the manager's own assertions hold only because B and R answer its requests
    d = _design(tmp_path, "axi_owed", AXI_MANAGER_OWED, {"m": AXI})
    model, result = _prove(d, tmp_path)
    assert "m__b_order" in _labels(model, "assume") and "m__r_order" in _labels(model, "assume")
    assert result.ok, result.render()
    # without the ordering premises the same assertions fail: they are load-bearing
    loose = replace(model, checks=[c for c in model.checks if "_order " not in c.origin])
    assert len(_failing(loose, tmp_path / "loose")) == 2


# ---------------------------------------------------------------------------
# AXI4-Stream
# ---------------------------------------------------------------------------

AXIS_SRC = """
module axis_src (input wire clk, rst_n, input wire tready,
                 output reg tvalid, output reg [7:0] tdata, output reg tlast,
                 output reg [3:0] tkeep, output reg [1:0] tuser);
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin tvalid <= 0; tdata <= 0; tlast <= 0; tkeep <= 4'b0001; tuser <= 0; end
        else if (!tvalid || tready) begin
            tvalid <= 1; tdata <= tdata + 1; tlast <= tdata[1:0] == 2'd2;
            tkeep <= {tkeep[2:0], tkeep[3]}; tuser <= tuser + 1;
        end
endmodule
"""

AXIS = {"protocol": "axi_stream", "role": "source", "tvalid": "tvalid", "tready": "tready",
        "tdata": "tdata", "tlast": "tlast", "tkeep": "tkeep", "tuser": "tuser", "tkeep_nonzero": 1}


def _axis(tmp_path: Path, rtl: str = AXIS_SRC):
    return _design(tmp_path, "axis_src", rtl, {"v": AXIS})


@needs_tools
def test_axi_stream_source_ok(tmp_path):
    model, result = _prove(_axis(tmp_path), tmp_path)
    assert _labels(model, "assert") == ["v__payload_stable", "v__tkeep_nonzero", "v__tvalid_hold"]
    assert not model.assumes()
    assert result.ok, result.render()
    assert "all assertion enables reachable" in result.vacuity, result.vacuity


@needs_tools
def test_axi_stream_payload_covers_mapped_sidebands(tmp_path):
    d = _axis(tmp_path)
    _, text = protocols.wrapper_text(d, elaborate(d, tmp_path / "y"), d.interfaces)
    assert "v_data_q <= {tdata, tlast, tkeep, tuser};" in text and "reg [14:0] v_data_q" in text


@needs_tools
def test_axi_stream_dropped_tvalid_is_refuted(tmp_path):
    rtl = AXIS_SRC.replace("else if (!tvalid || tready) begin",
                           "else if (tvalid && !tready && tdata[0]) tvalid <= 0;\n"
                           "        else if (!tvalid || tready) begin")
    _refuted_by(_axis(tmp_path, rtl), tmp_path, "v__tvalid_hold")


@needs_tools
def test_axi_stream_tdata_change_during_stall_is_refuted(tmp_path):
    rtl = AXIS_SRC.replace("else if (!tvalid || tready) begin",
                           "else if (tvalid && !tready) tdata <= tdata ^ 8'h80;\n"
                           "        else if (!tvalid || tready) begin")
    _refuted_by(_axis(tmp_path, rtl), tmp_path, "v__payload_stable")


@needs_tools
def test_axi_stream_null_tkeep_is_refuted(tmp_path):
    rtl = AXIS_SRC.replace("tkeep <= 4'b0001;", "tkeep <= 4'b0000;")
    _refuted_by(_axis(tmp_path, rtl), tmp_path, "v__tkeep_nonzero")


AXIS_SINK = """
module axis_sink (input wire clk, rst_n, input wire tvalid, input wire [7:0] tdata, input wire tlast,
                  output reg tready);
    // backpressure every other cycle; relies on the source holding a stalled beat
    reg armed, stalled;
    reg [8:0] seen;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin tready <= 0; armed <= 1; stalled <= 0; seen <= 0; end
        else begin tready <= !tready; stalled <= tvalid && !tready; seen <= {tdata, tlast}; end
    always @* if (armed && rst_n && stalled) assert (tvalid && {tdata, tlast} == seen);
endmodule
"""


@needs_tools
def test_axi_stream_sink_gets_source_rules_as_premises(tmp_path):
    spec = {"protocol": "axi_stream", "role": "sink", "tvalid": "tvalid", "tready": "tready",
            "tdata": "tdata", "tlast": "tlast"}
    d = _design(tmp_path, "axis_sink", AXIS_SINK, {"v": spec})
    model, result = _prove(d, tmp_path)
    assert _labels(model, "assume") == ["v__payload_stable", "v__tvalid_hold"]
    assert result.ok, result.render()


# ---------------------------------------------------------------------------
# Wishbone (classic)
# ---------------------------------------------------------------------------

WB_MASTER = """
module wb_master (input wire clk, rst_n, input wire ack, err,
                  output reg cyc, stb, we, output reg [7:0] adr, dat_w, output reg [1:0] sel);
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin cyc <= 0; stb <= 0; we <= 0; adr <= 0; dat_w <= 0; sel <= 0; end
        else if (cyc && stb) begin
            if (ack || err) begin cyc <= 0; stb <= 0; end
        end else begin
            cyc <= 1; stb <= 1; we <= ~we; adr <= adr + 8'd3; dat_w <= dat_w ^ 8'h3c; sel <= sel + 2'd1;
        end
endmodule
"""

WB = {"protocol": "wishbone", "cyc": "cyc", "stb": "stb", "we": "we", "adr": "adr",
      "dat_w": "dat_w", "ack": "ack", "err": "err"}


def _wb_master(tmp_path: Path, rtl: str = WB_MASTER):
    return _design(tmp_path, "wb_master", rtl, {"b": {**WB, "role": "master", "sel": "sel"}})


@needs_tools
def test_wishbone_master_ok(tmp_path):
    model, result = _prove(_wb_master(tmp_path), tmp_path)
    assert _labels(model, "assert") == ["b__req_stable", "b__stb_hold", "b__stb_in_cyc"]
    assert _labels(model, "assume") == ["b__term_in_cycle", "b__term_onehot"]
    assert result.ok, result.render()
    assert "all assertion enables reachable" in result.vacuity, result.vacuity


@needs_tools
def test_wishbone_stb_outside_cyc_is_refuted(tmp_path):
    rtl = WB_MASTER.replace("cyc <= 1; stb <= 1;", "cyc <= adr[0]; stb <= 1;")
    _refuted_by(_wb_master(tmp_path, rtl), tmp_path, "b__stb_in_cyc")


@needs_tools
def test_wishbone_dropped_stb_is_refuted(tmp_path):
    rtl = WB_MASTER.replace("if (ack || err) begin cyc <= 0; stb <= 0; end",
                            "if (ack || err || adr[1]) begin cyc <= 0; stb <= 0; end")
    _refuted_by(_wb_master(tmp_path, rtl), tmp_path, "b__stb_hold")


@needs_tools
def test_wishbone_addr_change_while_waiting_is_refuted(tmp_path):
    rtl = WB_MASTER.replace("if (ack || err) begin cyc <= 0; stb <= 0; end",
                            "if (ack || err) begin cyc <= 0; stb <= 0; end else adr <= adr + 1;")
    _refuted_by(_wb_master(tmp_path, rtl), tmp_path, "b__req_stable")


WB_SLAVE = """
module wb_slave (input wire clk, rst_n, input wire cyc, stb, we, input wire [7:0] adr, dat_w,
                 output reg ack, err, output reg [7:0] dat_r);
    // registered acknowledge (classic); addresses with the top bit set answer ERR
    reg [7:0] mem;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin ack <= 0; err <= 0; dat_r <= 0; mem <= 0; end
        else begin
            ack <= cyc && stb && !ack && !err && !adr[7];
            err <= cyc && stb && !ack && !err && adr[7];
            if (cyc && stb && we && !adr[7]) mem <= dat_w;
            dat_r <= mem;
        end
endmodule
"""


def _wb_slave(tmp_path: Path, rtl: str = WB_SLAVE):
    return _design(tmp_path, "wb_slave", rtl, {"b": {**WB, "role": "slave", "dat_r": "dat_r"}})


@needs_tools
def test_wishbone_slave_ok(tmp_path):
    # a registered ACK is legal only because a classic master holds CYC and STB until it
    model, result = _prove(_wb_slave(tmp_path), tmp_path)
    assert _labels(model, "assert") == ["b__term_in_cycle", "b__term_onehot"]
    assert _labels(model, "assume") == ["b__req_stable", "b__stb_hold", "b__stb_in_cyc"]
    assert result.ok, result.render()
    assert "all assertion enables reachable" in result.vacuity, result.vacuity


@needs_tools
def test_wishbone_ack_without_strobe_is_refuted(tmp_path):
    rtl = WB_SLAVE.replace("ack <= cyc && stb && !ack", "ack <= !ack")
    _refuted_by(_wb_slave(tmp_path, rtl), tmp_path, "b__term_in_cycle")


@needs_tools
def test_wishbone_ack_with_err_is_refuted(tmp_path):
    rtl = WB_SLAVE.replace("err <= cyc && stb && !ack && !err && adr[7];",
                           "err <= cyc && stb && !ack && !err && adr[0];")
    _refuted_by(_wb_slave(tmp_path, rtl), tmp_path, "b__term_onehot")


# ---------------------------------------------------------------------------
# CDC: Gray-coded pointers
# ---------------------------------------------------------------------------

GRAY = """
module gray_ctr (input wire clk, rst_n, input wire inc, output reg [3:0] gray);
    // a registered Gray counter: decode, increment, re-encode
    wire [3:0] bin = {gray[3], gray[3] ^ gray[2], gray[3] ^ gray[2] ^ gray[1], gray[3] ^ gray[2] ^ gray[1] ^ gray[0]};
    wire [3:0] nxt = bin + 4'd1;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) gray <= 0;
        else if (inc) gray <= nxt ^ (nxt >> 1);
endmodule
"""

GRAY_SPEC = {"protocol": "cdc_gray", "role": "source", "ptr": "gray"}


@needs_tools
def test_gray_pointer_ok(tmp_path):
    d = _design(tmp_path, "gray_ctr", GRAY, {"g": GRAY_SPEC})
    model, result = _prove(d, tmp_path)
    assert _labels(model, "assert") == ["g__gray"]
    assert result.ok, result.render()
    assert "all assertion enables reachable" in result.vacuity, result.vacuity


@needs_tools
def test_binary_pointer_is_refuted(tmp_path):
    d = _design(tmp_path, "gray_ctr", GRAY.replace("gray <= nxt ^ (nxt >> 1);", "gray <= nxt;"),
                {"g": GRAY_SPEC})
    _refuted_by(d, tmp_path, "g__gray")


GRAY_CDC = """
module gray_cdc (input wire clk_a, clk_b, rst_n, input wire inc,
                 output reg [3:0] wptr, output reg [3:0] wptr_b);
    // a Gray write pointer in clk_a, and its two-flop synchronizer into clk_b
    reg [3:0] s1;
    wire [3:0] bin = {wptr[3], wptr[3] ^ wptr[2], wptr[3] ^ wptr[2] ^ wptr[1], wptr[3] ^ wptr[2] ^ wptr[1] ^ wptr[0]};
    wire [3:0] nxt = bin + 4'd1;
    always @(posedge clk_a or negedge rst_n)
        if (!rst_n) wptr <= 0;
        else if (inc) wptr <= nxt ^ (nxt >> 1);
    always @(posedge clk_b or negedge rst_n)
        if (!rst_n) begin s1 <= 0; wptr_b <= 0; end
        else begin s1 <= wptr; wptr_b <= s1; end
endmodule
"""


@needs_tools
@pytest.mark.parametrize(("rtl", "expected"), [(GRAY_CDC, "proved"),
                                               (GRAY_CDC.replace("wptr <= nxt ^ (nxt >> 1);", "wptr <= nxt;"),
                                                "refuted")])
def test_gray_pointer_in_its_own_clock_domain(tmp_path, rtl, expected):
    # the rule samples on the pointer's clock; clk_b's ticks are arbitrary interleavings
    d = _design(tmp_path, "gray_cdc", rtl, {"g": {**GRAY_SPEC, "ptr": "wptr", "clock": "clk_a"}})
    d = replace(d, clock="clk_a", clock_ports=["clk_a", "clk_b"])
    model, result = _prove(d, tmp_path)
    assert result.status == expected, result.render()
    if expected == "refuted":
        assert _failing(model, tmp_path / "one") == {"g__gray"}


TWO_CLOCK_SOURCE = """
module two_src (input wire clk_a, clk_b, rst_n, input wire ready,
                output reg valid, output reg [3:0] data, output reg [3:0] cnt_b);
    always @(posedge clk_a or negedge rst_n)
        if (!rst_n) begin valid <= 0; data <= 0; end
        else if (!valid || ready) begin valid <= 1; data <= data + 1; end
    always @(posedge clk_b or negedge rst_n)
        if (!rst_n) cnt_b <= 0;
        else cnt_b <= cnt_b + 1;
endmodule
"""


@needs_tools
def test_reset_between_interface_clock_edges_clears_history(tmp_path):
    # With several clocks, an asynchronous reset can pulse while clk_a does not tick:
    # the design forgets a stalled beat, so the monitor's stall history must clear too.
    spec = {"protocol": "valid_ready", "role": "source", "valid": "valid", "ready": "ready",
            "data": "data", "clock": "clk_a"}
    d = _design(tmp_path, "two_src", TWO_CLOCK_SOURCE, {"m": spec})
    d = replace(d, clock="clk_a", clock_ports=["clk_a", "clk_b"])
    _, text = protocols.wrapper_text(d, elaborate(d, tmp_path / "y"), d.interfaces)
    assert "always @(posedge asiclib_clk or posedge asiclib_rst)" in text
    _, result = _prove(d, tmp_path)
    assert result.ok, result.render()
    # one clock: the edge samples every reset, and the registers stay plain
    one = _design(tmp_path / "one", "drop", BUGGY.replace("else if (waited == 2) m_valid <= 0;", ""),
                  {"m": {**spec, "valid": "m_valid", "ready": "m_ready", "data": "m_data", "clock": "clk"}})
    _, text = protocols.wrapper_text(one, elaborate(one, tmp_path / "y1"), one.interfaces)
    assert "posedge asiclib_rst" not in text
