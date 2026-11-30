"""Multiple clock domains (M6): one step per instant at which any subset of the
clocks rises, and one free `tick_<clk>` input per clock. A flop of a domain
takes its next value on its tick and holds otherwise.

The designs are hand-written: two counters on independent clocks, a toggle
synchroniser across domains, and a flop on a clock the design did not declare.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import check, config, difftest, invariant, ir, tools
from asiclib.errors import ASIClibError
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "iverilog", "vvp", "lake", "pono")),
    reason="needs yosys, iverilog, lake and pono")


def _design(tmp_path: Path, top: str, text: str, clocks: list[str]) -> config.Design:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    d = config.from_files(top, [str(src)])
    d.clock_ports = list(clocks)
    d.clock = clocks[0] if clocks else None
    return d


COUNTERS = """
module two_counters (input clk_a, input clk_b, input en_b,
                     output reg [3:0] a, output reg [3:0] b);
  reg a_seen;
  initial begin a = 0; b = 0; a_seen = 0; end
  always @(posedge clk_a) begin
    if (a == 4'd5) a_seen <= 1'b1;
    else           a <= a + 4'd1;
  end
  always @(posedge clk_b) if (en_b) b <= b + 4'd1;
  // one domain only: it holds for every interleaving of the clocks
  always @* if (a_seen) assert (a == 4'd5);
endmodule
"""


@needs_tools
def test_independent_counters_model_difftest_and_prove(tmp_path):
    d = _design(tmp_path, "two_counters", COUNTERS, ["clk_a", "clk_b"])
    model = ir.build(elaborate(d, tmp_path / "y"), d)
    assert model.clocks == ["clk_a", "clk_b"]
    assert set(model.tick_fields) == {"clk_a", "clk_b"}
    assert {v.name: v.clock for v in model.states} == {
        "a": "clk_a", "a_seen": "clk_a", "b": "clk_b"}
    result = difftest.difftest(d, model, 250, 11, tmp_path / "diff")
    assert result.ok, result.render()
    proof = invariant.prove(model, tmp_path / "prove", timeout=180)
    assert proof.ok, proof.render()


TOGGLE = """
module cdc_toggle (input clk_a, input clk_b, input req, output ack);
  reg a_tog, seen, a_d1, a_d2;
  reg s1, s2;
  initial begin a_tog = 0; seen = 0; a_d1 = 0; a_d2 = 0; s1 = 0; s2 = 0; end
  always @(posedge clk_a) begin
    if (req) begin a_tog <= ~a_tog; seen <= 1'b1; end
    a_d1 <= a_tog;
    a_d2 <= a_d1;
  end
  // the two-flop synchroniser: b samples the a-domain toggle
  always @(posedge clk_b) begin
    s1 <= a_tog;
    s2 <= s1;
  end
  assign ack = s2;
  always @* assert (!ack || seen);          // correct: ack only after req was seen
endmodule
"""

WRONG = TOGGLE.replace("always @* assert (!ack || seen);          // correct: ack only after req was seen",
                       "always @* assert (ack == a_d2);           // holds only at a fixed clock ratio")


@needs_tools
def test_synchroniser_safety_is_proved_and_ratio_assumption_refuted(tmp_path):
    d = _design(tmp_path / "ok", "cdc_toggle", TOGGLE, ["clk_a", "clk_b"])
    model = ir.build(elaborate(d, tmp_path / "ok" / "y"), d)
    proof = invariant.prove(model, tmp_path / "ok" / "prove", timeout=180)
    assert proof.ok, proof.render()

    bad = _design(tmp_path / "bad", "cdc_toggle", WRONG, ["clk_a", "clk_b"])
    bad_model = ir.build(elaborate(bad, tmp_path / "bad" / "y"), bad)
    refuted = invariant.prove(bad_model, tmp_path / "bad" / "prove", timeout=180)
    assert refuted.status == "refuted", refuted.render()


THREE = """
module three (input clk_a, input clk_b, input clk_c, input d,
              output reg q, output reg r, output reg s);
  always @(posedge clk_a) q <= d;
  always @(posedge clk_b) r <= d;
  always @(posedge clk_c) s <= d;    // clk_c is not declared
endmodule
"""


@needs_tools
def test_flop_on_undeclared_clock_is_named(tmp_path):
    d = _design(tmp_path, "three", THREE, ["clk_a", "clk_b"])
    with pytest.raises(ASIClibError, match="clk_c") as exc:
        ir.build(elaborate(d, tmp_path / "y"), d)
    message = str(exc.value)
    assert "clocked by" in message and "$dff" in message


@needs_tools
def test_check_two_clock_example(tmp_path):
    report = check.run(REPO / "examples" / "two_clocks" / "design.toml", tmp_path)
    by = {s.name: s.status for s in report.steps}
    for name in ("inventory", "model", "difftest", "prove"):
        assert by[name] == check.PASS, report.render()
    assert by["reset"] == check.SKIP and report.ok


IFACE = """
module ifc (input clk_a, input clk_b, input m_ready,
            output m_valid, output [7:0] m_data);
  assign m_valid = 1'b1;
  assign m_data = 8'd0;
endmodule
"""


@needs_tools
def test_interface_history_lives_in_its_clock(tmp_path):
    from dataclasses import replace
    from asiclib import protocols

    d = _design(tmp_path, "ifc", IFACE, ["clk_a", "clk_b"])
    d = replace(d, interfaces=protocols.parse("t", {
        "slow": {"protocol": "valid_ready", "role": "source", "clock": "clk_b",
                 "valid": "m_valid", "ready": "m_ready", "data": ["m_data"]},
        "fast": {"protocol": "valid_ready", "role": "source",
                 "valid": "m_valid", "ready": "m_ready", "data": ["m_data"]},
    }))
    net = elaborate(d, tmp_path / "y")
    _, text = protocols.wrapper_text(d, net, d.interfaces)
    assert "always @(posedge slow_clk) begin" in text       # the declared clock
    assert "always @(posedge fast_clk) begin" in text       # the first clock
    wrapped = protocols.wrap(d, net, d.interfaces, tmp_path / "w")
    model = ir.build(elaborate(wrapped, tmp_path / "y2"), wrapped)
    assert {"clk_a", "clk_b"} <= {v.clock for v in model.states}
    nodes = {n.name: n for n in model.nodes}
    enable_ticks = set()
    for rule in model.asserts():
        enable = rule.en[0].ref
        assert isinstance(enable, ir.Ref) and enable.space == "w"
        tick = nodes[enable.name].args[-1][0].ref
        assert isinstance(tick, ir.Ref) and tick.space == "i"
        enable_ticks.add(tick.name)
    assert enable_ticks == set(model.tick_fields.values())


# ---------------------------------------------------------------------------
# Clock ratios (M6): `[clock] related` constrains ticks; free ticks stay default

RATIO_TOGGLE = """
module cdc_toggle (input clk_a, input clk_b, input req, output ack);
  reg a_tog, seen, a_d1, a_d2, s1, s2;
  initial begin a_tog = 0; seen = 0; a_d1 = 0; a_d2 = 0; s1 = 0; s2 = 0; end
  always @(posedge clk_a) begin
    if (req) begin a_tog <= ~a_tog; seen <= 1'b1; end
    a_d1 <= a_tog;
    a_d2 <= a_d1;
  end
  always @(posedge clk_b) begin
    s1 <= a_tog;
    s2 <= s1;
  end
  assign ack = s2;
  always @* assert (ack == a_d2);   // holds only at a 1:1 aligned ratio
endmodule
"""

RATIO_COUNTERS = """
module ratio2 (input clk_fast, input clk_slow, output [1:0] f_cnt, output s_cnt);
  reg [1:0] f; reg s;
  initial begin f = 0; s = 0; end
  always @(posedge clk_fast) f <= f + 2'd1;
  always @(posedge clk_slow) s <= s + 1'b1;
  assign f_cnt = f; assign s_cnt = s;
  always @* assert (s == f[1]);   // holds only under a 2:1 aligned ratio
endmodule
"""


def _ratio_design(tmp_path: Path, tag: str, top: str, text: str,
                  relations: list[dict]) -> config.Design:
    src = tmp_path / f"{tag}.v"
    src.write_text(text, encoding="utf-8")
    d = config.from_files(top, [str(src)])
    d.clock_ports = ["clk_fast", "clk_slow"] if "clk_fast" in text else ["clk_a", "clk_b"]
    d.clock = d.clock_ports[0]
    d.clock_relations = list(relations)
    return d


@needs_tools
def test_ratio_1_1_makes_ratio_dependent_assertion_provable(tmp_path):
    """`ack == a_d2` is refuted on free ticks and proved once the clocks are
    declared to tick together (`related`, ratio 1)."""
    free = _ratio_design(tmp_path, "free", "cdc_toggle", RATIO_TOGGLE, [])
    model = ir.build(elaborate(free, tmp_path / "fy"), free)
    assert invariant.prove(model, tmp_path / "fp", timeout=180).status == "refuted"

    tied = _ratio_design(tmp_path, "tied", "cdc_toggle", RATIO_TOGGLE,
                         [{"fast": "clk_a", "slow": "clk_b", "ratio": 1}])
    model = ir.build(elaborate(tied, tmp_path / "ty"), tied)
    assert any("tick together" in a for a in model.assumptions)
    assert [c.origin for c in model.assumes()] == ["clock ratio clk_a x1 (clk_a and clk_b tick together)"]
    proof = invariant.prove(model, tmp_path / "tp", timeout=180)
    assert proof.ok, proof.render()


@needs_tools
def test_ratio_2_1_counter_and_difftest(tmp_path):
    """An integer ratio constrains the generated stimulus and the proof."""
    d = _ratio_design(tmp_path, "r2", "ratio2", RATIO_COUNTERS,
                      [{"fast": "clk_fast", "slow": "clk_slow", "ratio": 2}])
    model = ir.build(elaborate(d, tmp_path / "y"), d)
    counter = [v for v in model.states if v.aux]
    assert len(counter) == 1 and counter[0].width == 1
    assert [c.origin for c in model.assumes()] == \
        ["clock ratio clk_fast x2 (clk_slow ticks once per 2 clk_fast ticks)"]
    rows = difftest.stimulus(model, 300, 3)
    indices = {sig.name: index for index, sig in enumerate(model.inputs)}
    fast, slow = (indices[model.tick_fields[name]] for name in ("clk_fast", "clk_slow"))
    fast_edges = 0
    for row in rows:
        fast_edges += row[fast]
        assert row[slow] == int(row[fast] != 0 and fast_edges % 2 == 0)
    assert fast_edges > 2
    result = difftest.difftest(d, model, 300, 3, tmp_path / "diff")
    assert result.ok, result.render()
    proof = invariant.prove(model, tmp_path / "prove", timeout=180)
    assert proof.ok, proof.render()


def test_ratio_config_validation(tmp_path):
    """`[clock] related` is parsed and validated fail-closed."""
    def load(clock_section: str) -> config.Design:
        path = tmp_path / "design.toml"
        path.write_text(
            f'[design]\ntop = "t"\nsources = ["t.v"]\n[clock]\n{clock_section}\n',
            encoding="utf-8")
        (tmp_path / "t.v").write_text("module t(input clk_a, input clk_b); endmodule")
        return config.load(path)

    d = load('ports = ["clk_a", "clk_b"]\nrelated = [{ fast = "clk_a", slow = "clk_b", ratio = 4 }]\n')
    assert d.clock_relations == [{"fast": "clk_a", "slow": "clk_b", "ratio": 4}]

    for bad, msg in [
        ('ports = ["clk_a"]\nrelated = [{ fast = "clk_a", slow = "clk_b", ratio = 2 }]\n', "not in `ports`"),
        ('ports = ["clk_a", "clk_b"]\nrelated = [{ fast = "clk_a", slow = "clk_a", ratio = 2 }]\n', "same clock"),
        ('ports = ["clk_a", "clk_b"]\nrelated = [{ fast = "clk_a", slow = "clk_b", ratio = 0 }]\n',
         "positive integer"),
        ('ports = ["clk_a", "clk_b"]\nrelated = [{ fast = "clk_a", slow = "clk_b", ratio = 2, '
         'phase = 1 }]\n', "unknown keys"),
        ('ports = ["clk_a", "clk_b"]\nrelated = [{ fast = "clk_a", slow = "clk_b", ratio = 2 },'
         ' { fast = "clk_a", slow = "clk_b", ratio = 3 }]\n', "more than one ratio"),
        ('ports = ["clk_a", "clk_b"]\nrelated = [{ fast = "clk_a", slow = "clk_b", ratio = 2 },'
         ' { fast = "clk_b", slow = "clk_a", ratio = 2 }]\n', "cycle"),
    ]:
        with pytest.raises(ASIClibError, match=msg):
            load(bad)

    d = load('ports = ["clk_a", "clk_b", "clk_c"]\nrelated = '
             '[{ fast = "clk_b", slow = "clk_c", ratio = 3 }, '
             '{ fast = "clk_a", slow = "clk_b", ratio = 2 }]\n')
    assert [rel["slow"] for rel in d.clock_relations] == ["clk_b", "clk_c"]


@needs_tools
def test_chained_ratios_reset_slowest_domain(tmp_path):
    text = """
module ratio_chain(input clk_a, clk_b, clk_c, rst_n, output reg q);
  always @(posedge clk_c) if (!rst_n) q <= 0; else q <= ~q;
endmodule
"""
    d = _design(tmp_path, "ratio_chain", text, ["clk_a", "clk_b", "clk_c"])
    d.reset = "rst_n"
    d.clock_relations = [{"fast": "clk_b", "slow": "clk_c", "ratio": 3},
                         {"fast": "clk_a", "slow": "clk_b", "ratio": 2}]
    model = ir.build(elaborate(d, tmp_path / "y"), d)
    rows = difftest.stimulus(model, 100, 3, reset=d.reset, reset_cycles=6)
    indices = {sig.name: index for index, sig in enumerate(model.inputs)}
    fast, mid, slow = (indices[model.tick_fields[name]] for name in d.clock_ports)
    edges = 0
    for row in rows:
        edges += row[fast]
        assert row[mid] == int(row[fast] and edges % 2 == 0)
        assert row[slow] == int(row[fast] and edges % 6 == 0)
    result = difftest.difftest(d, model, rows=rows, workdir=tmp_path / "diff")
    assert result.ok and result.wildcards == 6, result.render()
