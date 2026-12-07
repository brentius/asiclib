"""Round-trip checks exercise the actual Lean exporter and Yosys SAT."""

from dataclasses import replace
import json
from pathlib import Path

import pytest

from asiclib import config, emit_lean, ir, protocols, rtl_equiv, tools, yosys
from asiclib.netlist import Netlist

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")


def _design(tmp_path, text, **kwargs):
    source = tmp_path / "dut.sv"
    source.write_text(text, encoding="utf-8")
    return replace(config.from_files("dut", [source]), **kwargs)


def _model(design, tmp_path):
    return ir.build(yosys.elaborate(design, tmp_path / "elab"), design)


def _proved(result):
    assert result.ok and result.status == "proved", result.render()


@needs_tools
@pytest.mark.parametrize(("example", "has_prop"), [
    ("uart_tx", False), ("rr_arbiter", True), ("skid_buffer", False),
    ("acc_pair", False), ("guarded_acc", True), ("two_clocks", True),
])
def test_examples(example, has_prop, tmp_path):
    design = replace(config.load(REPO / "examples" / example / "design.toml"), cuts=[])
    model = _model(design, tmp_path)
    result = rtl_equiv.prove(design, model, tmp_path / "proof")
    _proved(result)
    assert (result.outputs, result.states) == (len(model.outputs), len(model.states))
    assert result.has_prop == has_prop
    assert not result.has_assm


RICH = """
module dut(input [3:0] a, input [2:0] b,
           input signed [3:0] sa, input signed [2:0] sb, input [2:0] k,
           output [4:0] ua, us, um, pa, ps, pm,
           output ul, sl, parity, output [3:0] ur, sr,
           output [1:0] part, output reg [7:0] scatter,
           output reg [5:0] pick);
    assign ua = a + b, us = a - b, um = a * b;
    assign pa = sa + sb, ps = sa - sb, pm = sa * sb;
    assign ul = a < b, sl = sa < sb;
    assign ur = a >> k, sr = sa >>> k;
    assign parity = ^{a[2:0], b[2:1], sa[0]};
    assign part = a[k +: 2];
    always @* begin
        scatter = 8'b0;
        scatter[k +: 2] = b[1:0];
    end
    always @* case (k)
        0: pick = {a, b[1:0]};
        3: pick = {sa, sb[1:0]};
        6: pick = {b, a[2:0]};
        default: pick = {sb, sa[2:0]};
    endcase
endmodule
"""


@needs_tools
def test_rich_combinational_ops(tmp_path):
    design = _design(tmp_path, RICH)
    model = _model(design, tmp_path)
    for op in ("add", "sub", "mul", "lt"):
        assert {node.args[0] for node in model.nodes if node.op == op} == {False, True}
    assert {"shr", "sshr", "shift", "shiftx", "pmux", "reduceXor"} <= {
        node.op for node in model.nodes}
    _proved(rtl_equiv.prove(design, model))


@needs_tools
def test_chunked_model(tmp_path, monkeypatch):
    design = _design(tmp_path, RICH)
    model = _model(design, tmp_path)
    monkeypatch.setattr(emit_lean, "CHUNK_LETS", 3)
    monkeypatch.setattr(emit_lean, "CHUNK", 2)
    work = tmp_path / "proof"
    _proved(rtl_equiv.prove(design, model, work))
    lean = (work / "RtlEquivExport.lean").read_text(encoding="utf-8")
    assert "structure InputPart" in lean and "def outChunk" in lean


@needs_tools
@pytest.mark.parametrize("cell", ["lut", "sop"])
def test_mapped_model_cells(tmp_path, cell):
    design = _design(tmp_path, """
        module dut(input [2:0] a, b, input c, output [2:0] y, output z);
            assign y = (a & b) ^ {3{c}} | (a + b);
            assign z = (a < b) ^ c;
        endmodule
    """)
    mapped = tmp_path / "mapped.json"
    script = tmp_path / "map.ys"
    commands = [
        f'read_verilog -sv "{design.sources[0].as_posix()}"',
        "hierarchy -top dut", "proc", "techmap", "opt", "abc -lut 4", "opt_clean",
    ]
    if cell == "sop":
        commands += ["write_blif mapped.blif", "design -reset",
                     "read_blif -sop -wideports mapped.blif"]
    commands.append(f'write_json "{mapped.as_posix()}"')
    script.write_text("\n".join(commands) + "\n", encoding="utf-8")
    result = tools.run([tools.require("yosys"), "-s", script], tmp_path)
    assert result.returncode == 0, result.stdout
    netlist = Netlist.from_json(json.loads(mapped.read_text(encoding="utf-8")), top=design.top)
    model = ir.build(netlist, design)
    assert any(node.op == cell for node in model.nodes)
    _proved(rtl_equiv.prove(design, model, tmp_path / "proof"))


@needs_tools
def test_bmux_demux_model_cells(tmp_path):
    design = _design(tmp_path, """
        module dut(input [7:0] a, input [1:0] sel, input [1:0] data,
                   output [1:0] pick, output reg [7:0] spread);
            assign pick = a[2*sel +: 2];
            always @* begin
                spread = 0;
                spread[2*sel +: 2] = data;
            end
        endmodule
    """)
    model = _model(design, tmp_path)
    inputs = {sig.origin: sig for sig in model.inputs}
    sel = [ir.Piece(2, ir.Ref("i", inputs["sel"].name))]
    outputs = []
    nodes = []
    for sig, _ in model.outputs:
        op, source = ("bmux", "a") if sig.origin == "pick" else ("demux", "data")
        src = inputs[source]
        nodes.append(ir.Node(op, sig.width, op, [
            sig.width, [ir.Piece(src.width, ir.Ref("i", src.name))], sel]))
        outputs.append((sig, [ir.Piece(sig.width, ir.Ref("w", op))]))
    model = replace(model, nodes=nodes, outputs=outputs)
    _proved(rtl_equiv.prove(design, model, tmp_path / "proof"))


MUTATIONS = """
module dut(input clk, input en, input [1:0] d, output [1:0] y);
    reg [1:0] q = 2'b10;
    always @(negedge clk) if (en) q <= q + d;
    assign y = q ^ d;
    always @* begin
        if (en) assert (q != d);
        if (en) assume (d != 2'b11);
    end
endmodule
"""


@pytest.fixture(scope="module")
def mutation_design(tmp_path_factory):
    work = tmp_path_factory.mktemp("rtl_equiv_mutations")
    design = _design(work, MUTATIONS)
    original = rtl_equiv.prove(design, _model(design, work), work / "proof")
    _proved(original)
    return design


@needs_tools
@pytest.mark.parametrize(("mutation", "summary"), [
    ("next", "SAT"), ("out", "SAT"), ("init", "initial state mismatch on q"),
    ("prop", "SAT"), ("assm", "SAT"),
    ("drop_prop", "assertion presence mismatch"),
    ("drop_assm", "assumption presence mismatch"),
])
def test_mutations_fail(tmp_path, mutation_design, mutation, summary):
    model = _model(mutation_design, tmp_path)
    if mutation == "next":
        next(node for node in model.nodes if node.op == "add").op = "sub"
    elif mutation == "out":
        next(node for node in model.nodes if node.op == "xor").op = "or"
    elif mutation == "init":
        model.states[0].init = 1
    else:
        check = (model.asserts() if mutation.endswith("prop") else model.assumes())[0]
        if mutation.startswith("drop_"):
            model.checks.remove(check)
        else:
            check.a = [ir.Piece(1, value=1)]
    result = rtl_equiv.prove(mutation_design, model, tmp_path / "mutated")
    assert not result.ok and result.status == "failed", result.render()
    assert summary in result.summary, result.render()
    if summary == "SAT":
        assert "proof did fail" in result.log, result.render()


@needs_tools
def test_multiclock_async_reset_and_clocked_checks(tmp_path):
    design = _design(tmp_path, r"""
        module dut(input clk_a, clk_b, rst, d, input \odd.name ,
                   output reg [1:0] \q-a , output reg qb);
            initial \q-a  = 2'b10;
            always @(posedge clk_a or posedge rst)
                if (rst) \q-a  <= 2'b01;
                else \q-a  <= {d, \odd.name };
            always @(posedge clk_b) qb <= d;
            always @(posedge clk_a) assert (d == qb);
            always @(posedge clk_b) assume (d != qb);
        endmodule
    """, clock_ports=["clk_a", "clk_b"])
    result = rtl_equiv.prove(design, _model(design, tmp_path), tmp_path / "proof")
    _proved(result)
    assert result.has_prop and result.has_assm


@needs_tools
def test_split_flops_match_a_word_state(tmp_path):
    design = _design(tmp_path, """
        module dut(input clk, input [1:0] d, output reg [1:0] q = 2'b10);
            always @(posedge clk) q[0] <= d[0];
            always @(posedge clk) q[1] <= d[1];
        endmodule
    """)
    model = _model(design, tmp_path)
    assert len(model.states) == 2
    data = [ir.Piece(2, ir.Ref("i", model.inputs[0].name))]
    model = replace(
        model, states=[ir.StateVar("q", 2, "q", init=2, next="step")],
        nodes=[ir.Node("step", 2, "bus", [data])],
        outputs=[(model.outputs[0][0], [ir.Piece(2, ir.Ref("s", "q"))])],
    )
    _proved(rtl_equiv.prove(design, model, tmp_path / "proof"))


@needs_tools
def test_zero_width_lean_fields_get_dummy_ports(tmp_path):
    design = _design(tmp_path, "module dut(input a, output y); assign y = a; endmodule")
    model = _model(design, tmp_path)
    model = replace(
        model,
        inputs=[*model.inputs, ir.Signal("empty_in", 0, "empty_in")],
        outputs=[*model.outputs, (ir.Signal("empty_out", 0, "empty_out"), [ir.Piece(0)])],
        states=[ir.StateVar("empty_state", 0, "empty_state", next="step")],
        nodes=[ir.Node("step", 0, "bus", [[ir.Piece(0)]], ty="BitVec 0")],
    )
    _proved(rtl_equiv.prove(design, model, tmp_path / "proof"))


@needs_tools
def test_wrapped_top_assumption_remains_a_premise(tmp_path):
    design = _design(tmp_path, """
        module dut(input clk, rst_n, ready, output reg valid, output reg data);
            always @(posedge clk) begin
                if (!rst_n) begin valid <= 0; data <= 0; end
                else if (ready) begin valid <= 1; data <= ~data; end
            end
            always @* assume (ready || !valid);
        endmodule
    """, clock="clk", reset="rst_n")
    interfaces = protocols.parse("t", {
        "tx": {"protocol": "valid_ready", "role": "source",
               "ready": "ready", "valid": "valid", "data": ["data"]},
    })
    wrapped = protocols.wrap(design, yosys.elaborate(design), interfaces, tmp_path / "wrap")
    result = rtl_equiv.prove(wrapped, _model(wrapped, tmp_path), tmp_path / "proof")
    _proved(result)
    assert result.has_prop and result.has_assm


@needs_tools
@pytest.mark.parametrize(("text", "reason"), [
    ("""module dut(input clk, we, a, d, output y);
        reg m [0:1];
        always @(posedge clk) if (we) m[a] <= d;
        assign y = m[a];
        endmodule""", "memories"),
    ("module dut(input en, d, output reg q); always @* if (en) q = d; endmodule", "$dlatch"),
    ("module dut(input [2:0] a, b, output [2:0] y); assign y = a / b; endmodule", "div"),
])
def test_unsupported_rtl(tmp_path, text, reason):
    design = _design(tmp_path, text)
    result = rtl_equiv.prove(design, _model(design, tmp_path), tmp_path / "proof")
    assert result.ok and result.status == "skipped" and reason in result.summary, result.render()


@needs_tools
@pytest.mark.parametrize(("text", "settings", "reason"), [
    ("""module macro(input a, output y); assign y = ~a; endmodule
        module dut(input a, output y); macro u(.a(a), .y(y)); endmodule""",
     {"blackboxes": ["macro"]}, "blackboxes"),
    ("""module icg(input clk, en, output gclk); assign gclk = clk & en; endmodule
        module dut(input clk, en, d, output reg q);
            wire gclk;
            icg u(.clk(clk), .en(en), .gclk(gclk));
            always @(posedge gclk) q <= d;
        endmodule""",
     {"clock_gates": {"icg": {"clock": "clk", "enable": ["en"], "gated": "gclk"}}}, "clock gates"),
    ("""module dut(input clk_a, clk_b, d, output reg qa, qb);
            always @(posedge clk_a) qa <= d;
            always @(posedge clk_b) qb <= qa;
        endmodule""",
     {"clock_ports": ["clk_a", "clk_b"],
      "clock_relations": [{"fast": "clk_a", "slow": "clk_b", "ratio": 2}]}, "clock ratios"),
])
def test_unsupported_configuration(tmp_path, text, settings, reason):
    design = _design(tmp_path, text, **settings)
    model = _model(design, tmp_path)
    result = rtl_equiv.prove(design, model)
    assert result.ok and result.status == "skipped" and reason in result.summary, result.render()


@needs_tools
def test_cut_instances_are_skipped(tmp_path):
    design = config.load(REPO / "examples" / "acc_pair" / "design.toml")
    model = _model(design, tmp_path)
    assert model.instances
    result = rtl_equiv.prove(design, model)
    assert result.ok and result.status == "skipped" and "cut instances" in result.summary, result.render()
