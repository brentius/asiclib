from __future__ import annotations

import json
from pathlib import Path

import pytest

from asiclib import cli, config, ir, safety, tools
from asiclib.errors import ASIClibError
from asiclib.yosys import elaborate

pytestmark = pytest.mark.skipif(
    not tools.find("yosys") or not tools.find("pono") or not (tools.find("btormc") or tools.find("pono")),
    reason="needs yosys and pono",
)

FIFO = """
module fifo(input clk, input rst_n, input push, input pop, input [7:0] din,
            output [7:0] dout, output full, output empty);
  reg [7:0] mem [0:11];
  reg [3:0] wp, rp, count;
  assign full = count == 4'd12;
  assign empty = count == 4'd0;
  assign dout = mem[rp];
  wire do_push = push && !full;
  wire do_pop = pop && !empty;
  always @(posedge clk) begin
    if (!rst_n) begin wp <= 0; rp <= 0; count <= 0; end
    else begin
      if (do_push) begin
        mem[wp] <= din;
        wp <= %s;
      end
      if (do_pop) rp <= (rp == 4'd11) ? 4'd0 : rp + 4'd1;
      count <= count + do_push - do_pop;
    end
  end
endmodule
"""

UNIQUE = """
module sel(input clk, input go, output reg [3:0] y);
  reg [2:0] oh;
  initial oh = %s;
  always @(posedge clk) if (go) oh <= {oh[1:0], oh[2]};
  always @* begin
    y = 4'd0;
    unique case (1'b1)
      oh[0]: y = 4'd1;
      oh[1]: y = 4'd2;
      oh[2]: y = 4'd4;
    endcase
  end
endmodule
"""

FSM = """
module fsm(input clk, input rst_n, input go, input stop, output busy);
  localparam IDLE = 2'd0, RUN = 2'd1, DONE = 2'd2, ERR = 2'd3;
  reg [1:0] state;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) state <= IDLE;
    else case (state)
      IDLE: if (go) state <= RUN;
      RUN: if (stop) state <= DONE;
      DONE: state <= %s;
      ERR: state <= IDLE;
    endcase
  assign busy = state == RUN;
endmodule
"""

COUNTER = """
module counter(input clk, input en, output reg [3:0] count);
  always @(posedge clk) if (en) count <= count + 4'd1;
endmodule
"""


def _build(tmp_path, top, text, suffix=".v", reset=None):
    tmp_path.mkdir(parents=True, exist_ok=True)
    source = tmp_path / f"{top}{suffix}"
    source.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(source)])
    design.reset = reset
    netlist = elaborate(design, tmp_path / "yosys")
    return design, netlist, ir.build(netlist, design)


def _run(tmp_path, top, text, suffix=".v", reset=None, options=None):
    design, netlist, model = _build(tmp_path, top, text, suffix, reset)
    return safety.run(model, tmp_path / "safety", options, netlist=netlist, design=design)


def test_fifo_pointers_in_range(tmp_path):
    result = _run(tmp_path, "fifo", FIFO % "(wp == 4'd11) ? 4'd0 : wp + 4'd1", reset="rst_n")
    assert result.status == "PASS", result.render()
    mem = result.of("memory")
    assert [o.status for o in mem] == ["proved", "proved"]
    assert mem[0].origin == "safety: memory mem read port 0 address < 12 (fifo.v:4)"
    assert mem[1].origin == "safety: memory mem write port 0 address < 12 (fifo.v:4)"
    assert result.abstracted == []  # small memories are modelled word by word
    assert "re-proved in Lean" in mem[0].detail
    assert not result.fsms


def test_fifo_overrun_refuted_with_vcd(tmp_path):
    result = _run(tmp_path, "fifo", FIFO % "wp + 4'd1", reset="rst_n")
    assert result.status == "FAIL", result.render()
    by_port = {o.origin.split(" address")[0]: o for o in result.of("memory")}
    write = by_port["safety: memory mem write port 0"]
    assert write.status == "refuted", result.render()
    assert not write.abstract
    assert write.vcd and (tmp_path / "safety").resolve() in Path(write.vcd).parents
    assert "$var" in open(write.vcd, encoding="ascii").read()
    assert by_port["safety: memory mem read port 0"].status == "proved"
    assert "REFUTED  safety: memory mem write port 0 address < 12 (fifo.v:4)" in result.render()
    data = result.as_dict()
    assert data["status"] == "FAIL"
    assert [o["status"] for o in data["memory"]] == ["proved", "refuted"]


def test_power_of_two_memory_is_trivial(tmp_path):
    text = FIFO.replace("[0:11]", "[0:15]").replace("4'd12", "4'd15") % "wp + 4'd1"
    result = _run(tmp_path, "fifo", text, reset="rst_n")
    assert result.status == "SKIP", result.render()
    assert not result.obligations


def test_unique_case_one_hot(tmp_path):
    result = _run(tmp_path, "sel", UNIQUE % "3'b001", suffix=".sv")
    assert result.status == "PASS", result.render()
    [ob] = result.of("pmux")
    assert ob.status == "proved"
    assert ob.origin == "safety: case at sel.sv:8 (unique/parallel_case): at most one item matches"


def test_unique_case_violated(tmp_path):
    result = _run(tmp_path, "sel", UNIQUE % "3'b011", suffix=".sv")
    assert result.status == "FAIL", result.render()
    [ob] = result.of("pmux")
    assert ob.status == "refuted"
    assert ob.vcd


def test_full_case_is_opt_in(tmp_path):
    # `full_case` is on every proc mux, so "some item matches" is asked for per case statement
    text = UNIQUE % "3'b001"
    auto = _run(tmp_path / "auto", "sel", text, suffix=".sv")
    assert len(auto.of("pmux")) == 1
    full = _run(tmp_path / "full", "sel", text, suffix=".sv",
                options=safety.Options(pmux_full=["sel.sv:8"], fsm_detect=False))
    assert [o.origin.split(": ")[-1] for o in full.of("pmux")] == ["at most one item matches",
                                                                   "at least one item matches"]
    assert full.status == "PASS", full.render()
    bad = _run(tmp_path / "bad", "sel", UNIQUE % "3'b000", suffix=".sv",
               options=safety.Options(pmux_full=["sel.sv:8"], fsm_detect=False))
    assert [o.status for o in bad.of("pmux")] == ["proved", "refuted"], bad.render()


def test_fsm_unreachable_state_and_deadlock(tmp_path):
    result = _run(tmp_path, "fsm", FSM % "DONE", reset="rst_n")
    [fsm] = result.fsms
    assert (fsm.register, fsm.states, fsm.detected) == ("state", [0, 1, 2, 3], True)
    reach = {o.state: o for o in result.of("fsm_reach")}
    assert [reach[s].status for s in (0, 1, 2)] == ["reached"] * 3
    assert reach[3].status == "unreachable", result.render()  # ERR: proved, a warning
    assert reach[3].warning
    dead = {o.state: o for o in result.of("fsm_deadlock")}
    assert dead[2].status == "deadlock" and dead[2].reachable, result.render()
    assert [dead[s].status for s in (0, 1, 3)] == ["ok"] * 3
    assert result.status == "FAIL"
    assert "1 unreached, 1 deadlocked" in result.summary()


def test_fsm_terminal_state_and_healthy_fsm(tmp_path):
    result = _run(tmp_path / "t", "fsm", FSM % "DONE", reset="rst_n",
                  options=safety.Options(fsm_terminal={"state": [2]}))
    dead = {o.state: o for o in result.of("fsm_deadlock")}
    assert dead[2].status == "terminal"
    assert result.status == "PASS", result.render()  # the unreachable ERR stays a warning
    assert len(result.warnings) == 1
    healthy = _run(tmp_path / "h", "fsm", FSM % "IDLE", reset="rst_n")
    assert {o.status for o in healthy.of("fsm_deadlock")} == {"ok"}


def test_no_reset_declared_counts_reset_as_exit(tmp_path):
    result = _run(tmp_path, "fsm", FSM % "DONE")
    assert {o.status for o in result.of("fsm_deadlock")} == {"ok"}
    assert any("no [reset] declared" in n for n in result.notes)


def test_listed_register_that_is_not_an_fsm(tmp_path):
    result = _run(tmp_path, "counter", COUNTER, options=safety.Options(fsm=["count", "nope"]))
    assert {o.register: o.status for o in result.of("fsm_reach")} == {"count": "error", None: "error"}
    assert result.status == "ERROR"


def test_clean_design_skips(tmp_path):
    result = _run(tmp_path, "counter", COUNTER)
    assert result.status == "SKIP" and result.ok
    assert "no memories" in result.render()
    assert result.as_dict()["memory"] == []


def test_parse_options():
    opts = safety.parse_options({"fsm": ["state_q"], "fsm_terminal": {"state_q": [3]},
                                 "pmux_full": ["rtl/a.v:12"], "bound": 5, "timeout": 30})
    assert opts.fsm == ["state_q"] and opts.fsm_terminal == {"state_q": [3]} and opts.bound == 5
    for bad in ({"nope": 1}, {"bound": -1}, {"pmux_full": ["a.v"]}, {"fsm_terminal": {"s": ["x"]}},
                {"memory": "yes"}, {"timeout": 0}):
        with pytest.raises(ASIClibError):
            safety.parse_options(bad)


def test_cli(tmp_path, capsys):
    source = tmp_path / "fsm.v"
    source.write_text(FSM % "DONE", encoding="utf-8")
    toml = tmp_path / "design.toml"
    toml.write_text('[design]\ntop = "fsm"\nsources = ["fsm.v"]\n[reset]\nport = "rst_n"\n', encoding="utf-8")
    code = cli.main(["safety", str(toml), "--json", "--terminal", "state=2"])
    data = json.loads(capsys.readouterr().out)
    assert code == 0, data
    assert data["status"] == "PASS"
    assert [o["status"] for o in data["fsm_deadlock"]] == ["ok", "ok", "terminal", "ok"]
    assert (tmp_path / ".asiclib" / "safety").is_dir()
    assert cli.main(["safety", str(toml), "--no-fsm-detect"]) == 0
    assert "SAFETY SKIP" in capsys.readouterr().out


def test_check_safety_step_from_design_toml(tmp_path, capsys):
    """`asiclib check` runs the step with `[safety]` from design.toml, reports the
    obligations under `details.safety`, and turns warnings into report warnings."""
    (tmp_path / "fsm.v").write_text(FSM % "DONE", encoding="utf-8")
    toml = tmp_path / "design.toml"
    toml.write_text('[design]\ntop = "fsm"\nsources = ["fsm.v"]\n[clock]\nport = "clk"\n'
                    '[reset]\nport = "rst_n"\n[safety]\nfsm_terminal = { state = [2] }\n', encoding="utf-8")
    assert config.load(toml).safety.fsm_terminal == {"state": [2]}
    out = tmp_path / "reports"
    assert cli.main(["check", str(toml), "--only", "safety", "--no-cache", "--report", str(out), "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    step = next(s for s in report["steps"] if s["name"] == "safety")
    assert step["status"] == "PASS", step
    deadlock = {o["state"]: o["status"] for o in step["safety"]["fsm_deadlock"]}
    assert deadlock[2] == "terminal"
    assert any(w.startswith("safety: ") and "unreachable" in w for w in report["warnings"]), report["warnings"]
    toml.write_text(toml.read_text(encoding="utf-8") + "bogus = 1\n", encoding="utf-8")
    with pytest.raises(ASIClibError):
        config.load(toml)


def test_design_assertions_are_not_safety_obligations(tmp_path):
    # the design's own (false) assertion belongs to `prove`, not here
    text = UNIQUE.replace("endmodule", "  always @* assert (go);\nendmodule") % "3'b001"
    result = _run(tmp_path, "sel", text, suffix=".sv")
    assert result.status == "PASS", result.render()


def test_contradictory_assumptions_make_proofs_vacuous(tmp_path):
    text = UNIQUE.replace("endmodule", "  always @* assume (go);\n  always @* assume (!go);\nendmodule") % "3'b001"
    result = _run(tmp_path, "sel", text, suffix=".sv")
    [ob] = result.of("pmux")
    assert ob.status == "vacuous", result.render()
    assert result.status == "FAIL"


CHASE = """
module chase(input clk, input we, input [2:0] wa, input [2:0] wd, output [2:0] p);
  reg [2:0] next_of [0:5];
  reg [2:0] ptr;
  initial ptr = 0;
  always @(posedge clk) begin
    if (we && wa < 3'd6) next_of[wa] <= wd;
    ptr <= next_of[ptr];
  end
  assign p = ptr;
endmodule
"""


def test_address_from_memory_data_is_refuted(tmp_path):
    # small memory: modelled exactly, so a pointer read out of it is a real counterexample
    result = _run(tmp_path, "chase", CHASE)
    by_kind = {("read" if " read port " in o.origin else "write"): o for o in result.of("memory")}
    assert by_kind["write"].status == "proved", result.render()
    assert by_kind["read"].status == "refuted" and not by_kind["read"].abstract, result.render()
    assert result.abstracted == []
    assert result.status == "FAIL"


BIG_CHASE = CHASE.replace("[2:0] wd", "[8:0] wd").replace("[2:0] wa", "[8:0] wa") \
    .replace("[2:0] p", "[8:0] p").replace("reg [2:0] next_of [0:5]", "reg [8:0] next_of [0:399]") \
    .replace("reg [2:0] ptr", "reg [8:0] ptr").replace("wa < 3'd6", "wa < 9'd400")


def test_address_from_oversize_memory_is_only_unknown(tmp_path):
    # above the BTOR2 expansion limit the memory is abstracted: a counterexample may be spurious
    result = _run(tmp_path, "chase", BIG_CHASE)
    by_kind = {("read" if " read port " in o.origin else "write"): o for o in result.of("memory")}
    assert by_kind["write"].status == "proved", result.render()
    assert by_kind["read"].status == "unknown" and by_kind["read"].abstract, result.render()
    assert "abstracted memory" in by_kind["read"].detail
    assert result.abstracted == ["next_of"]
    assert result.status == "ERROR"
