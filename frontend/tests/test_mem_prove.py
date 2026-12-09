"""Memory-backed assertions, reachability checks and Lean certificates."""

from dataclasses import replace
from pathlib import Path
from random import Random

import pytest

from asiclib import audit, btor, config, cover, invariant, ir, protocols, safety, sim, tools
from asiclib.errors import Unsupported
from asiclib.yosys import elaborate


FIFO = """
module fifo(input clk, input rst_n, input push, input m_ready, input data,
            output m_valid, output [1:0] m_data);
  reg [1:0] mem [0:2];
  reg [1:0] wp = 0, rp = 0;
  reg [2:0] count = 0;
  assign m_valid = count != 0;
  assign m_data = mem[rp];
  wire wr = rst_n && push && count != 3;
  wire rd = m_ready && m_valid;
  always @(posedge clk) begin
    if (!rst_n) begin wp <= 0; rp <= 0; count <= 0; end
    else begin
      if (wr) begin
        mem[wp] <= {1'b1, data};
        wp <= (wp == 2) ? 2'd0 : wp + 2'd1;
      end
      if (rd) rp <= (rp == 2) ? 2'd0 : rp + 2'd1;
      count <= count + wr - rd;
    end
  end
  always @* begin
    assert (count <= 3);
    if (m_valid) assert (m_data[1]);
    if (m_data == 2'b11) assert (m_data[1]);
    cover (m_valid && m_data == 2'b11);
  end
endmodule
"""


needs_lean = pytest.mark.skipif(
    any(tools.find(tool) is None for tool in ("yosys", "pono", "lake")),
    reason="needs yosys, pono and lake",
)
needs_bmc = pytest.mark.skipif(
    not tools.find("yosys") or not tools.find("pono"), reason="needs yosys and pono",
)


def _design(tmp_path, text, top="fifo"):
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [src])
    design.clock = "clk"
    return design


def _build(tmp_path, text=FIFO, top="fifo"):
    design = _design(tmp_path, text, top)
    netlist = elaborate(design, tmp_path / "yosys")
    model = ir.build(netlist, design)
    assert model.memories
    return design, netlist, model


@needs_lean
def test_fifo_proves_with_memory_certificate(tmp_path):
    _, _, model = _build(tmp_path)
    result = invariant.prove(model, tmp_path / "proof")
    assert result.status == "proved", result.render()
    assert "ASICLIB_AUDIT_OK InvCheck.Fifo.Inv.always" in result.log
    assert "sorryAx" not in result.axioms
    assert "memWord" in result.lean_text
    assert "all assertion enables reachable" in result.vacuity


@needs_bmc
def test_buggy_fifo_refuted_with_vcd(tmp_path):
    design, _, model = _build(tmp_path, FIFO.replace("{1'b1, data}", "{1'b0, data}"))
    result = invariant.prove(model, tmp_path / "proof", design=design)
    assert result.status == "refuted", result.render()
    assert result.fail_cycle == 1, result.render()
    assert result.failing_assertions
    assert result.vcd_path, result.render()
    assert "mem[0]" in Path(result.vcd_path).read_text(encoding="ascii")


@needs_bmc
def test_cover_requires_written_memory_value(tmp_path):
    _, _, model = _build(tmp_path)
    result, = cover.run(model, tmp_path / "covers", bound=3)
    assert (result.status, result.cycle) == ("reached", 1), result.render()
    assert result.inputs[0]["push"] == result.inputs[0]["data"] == 1
    assert "mem[0]" in result.vcd.read_text(encoding="ascii")


@needs_bmc
def test_non_vacuity_uses_actual_memory_contents(tmp_path):
    _, _, model = _build(tmp_path)
    result = audit.check_non_vacuity(model, tmp_path / "audit")
    assert result.status == "non-vacuous", result.log
    never_enabled = FIFO.replace("if (m_data == 2'b11)", "if (m_data == 2'b01)")
    design = _design(tmp_path, never_enabled)
    unreachable = ir.build(elaborate(design, tmp_path / "yosys2"), design)
    result = audit.check_non_vacuity(unreachable, tmp_path / "audit2")
    assert result.status == "vacuous" and len(result.dead_assertions) == 1, result.log


@needs_lean
def test_fifo_valid_ready_interface(tmp_path):
    design = _design(tmp_path, FIFO[:FIFO.index("  always @* begin")] + "endmodule\n")
    design.reset = "rst_n"
    design.interfaces = protocols.parse("fifo", {
        "master": {"protocol": "valid_ready", "role": "source", "valid": "m_valid",
                   "ready": "m_ready", "data": "m_data"},
    })
    wrapper = protocols.wrap(design, elaborate(design, tmp_path / "yosys"),
                             design.interfaces, tmp_path / "wrapper")
    model = ir.build(elaborate(wrapper, tmp_path / "wrapper_yosys"), wrapper)
    assert model.memories and model.asserts()
    result = invariant.prove(model, tmp_path / "proof")
    assert result.status == "proved", result.render()


@needs_lean
def test_fifo_safety_uses_concrete_memory(tmp_path):
    design, netlist, model = _build(tmp_path)
    result = safety.run(model, tmp_path / "safety", netlist=netlist, design=design)
    assert result.status == "PASS", result.render()
    assert result.abstracted == []
    assert [ob.status for ob in result.of("memory")] == ["proved", "proved"]


@needs_lean
def test_abc_memory_certificate(tmp_path, monkeypatch):
    if not tools.find("yosys-abc"):
        pytest.skip("needs yosys-abc")
    _, _, model = _build(tmp_path)
    run_checker = invariant.run_checker
    monkeypatch.setattr(invariant, "run_checker", lambda model, work, timeout: run_checker(
        model, work, timeout, engines=(invariant.ABC_ENGINE,)))
    result = invariant.prove(model, tmp_path / "abc")
    assert result.status == "proved" and result.engine == invariant.ABC_ENGINE, result.render()


@needs_lean
def test_readmemh_and_out_of_range_addresses(tmp_path):
    contents = tmp_path / "init.hex"
    contents.write_text("c\n5\na\n", encoding="ascii")
    text = """
module ram(input clk, input [2:0] a, wa, input we, input [3:0] wd, output [3:0] q);
  reg [3:0] mem [2:4];
  initial $readmemh("%s", mem);
  always @(posedge clk) if (we) mem[wa] <= wd;
  assign q = mem[a];
  always @* begin
    assume (wa < 2 || wa > 4);
    assert (q == (a == 2 ? 4'hc : a == 3 ? 4'h5 : a == 4 ? 4'ha : 4'h0));
  end
endmodule
""" % contents.as_posix()
    _, _, model = _build(tmp_path, text, "ram")
    assert model.memories[0].offset == 2 and model.memories[0].init == [12, 5, 10]
    # Include a second memory of a different depth to exercise the size invariant.
    model = replace(model, memories=[*model.memories, ir.Memory("rom", "rom", 2, 1, 0, [1, 0])])
    result = invariant.prove(model, tmp_path / "proof")
    assert result.status == "proved", result.render()


@needs_lean
def test_oversized_memory_safety_fallback(tmp_path, monkeypatch):
    design, netlist, model = _build(tmp_path)
    monkeypatch.setattr(btor, "MEMORY_BIT_LIMIT", 5)
    with pytest.raises(Unsupported, match="expansion limit"):
        btor.emit(model)
    result = safety.run(model, tmp_path / "safety", netlist=netlist, design=design)
    assert result.status == "PASS" and result.abstracted == ["mem"], result.render()


@needs_bmc
def test_one_step_cover_can_start_with_arbitrary_memory(tmp_path):
    _, _, model = _build(tmp_path)
    # Bypass the FIFO's empty flag so this query depends only on the head word.
    data = next(bus for signal, bus in model.outputs if signal.name == "m_data")
    check = ir.Check("nonzero_head", "cover", _const(1, 1), data, "")
    model = replace(model, checks=[check])
    initial, = cover.run(model, tmp_path / "initial", bound=0)
    arbitrary, = cover.run(model, tmp_path / "arbitrary", bound=0, arbitrary_memory_init=True)
    assert initial.status == "unreached", initial.render()
    assert (arbitrary.status, arbitrary.cycle) == ("reached", 0), arbitrary.render()


def _const(width, value):
    return [ir.Piece(width, value=value)]


def _bus(space, name, width):
    return [ir.Piece(width, ir.Ref(space, name))]


def _dual_port_model(offset):
    """Two synchronous write ports and reads using each transparency prefix."""
    addr = lambda name: _bus("i", name, 3)
    word = lambda name: _bus("i", name, 4)
    inputs = [ir.Signal(name, width, name) for width, names in (
        (3, ["a", "a0", "a1"]), (4, ["d0", "d1", "en0", "en1"])) for name in names]
    old, first, final = ir.Ref("s", "mem"), ir.Ref("w", "w0"), ir.Ref("w", "w1")
    mem = ir.Memory("mem", "mem", 3, 4, offset, [0xC, 5, 0xA], "w1")
    nodes = [ir.Node("w0", 0, "memWrite", [old, offset, addr("a0"), word("d0"), word("en0")]),
             ir.Node("w1", 0, "memWrite", [first, offset, addr("a1"), word("d1"), word("en1")])]
    outputs = []
    for name, memory in (("read_first", old), ("first_write", first), ("write_first", final)):
        nodes.append(ir.Node(name, 4, "memRead", [memory, offset, addr("a")]))
        outputs.append((ir.Signal(name, 4, name), _bus("w", name, 4)))
    return ir.Model("Ram", "ram", "", "", "clk", inputs, outputs, [], [mem], nodes)


def _bmc_outputs(model, rows, tmp_path):
    """Constrain BMC inputs to the rows and latch each pre-edge output for the witness."""
    width = len(rows).bit_length()
    age = _bus("s", "trace_age", width)
    states = [ir.StateVar("trace_age", width, "trace_age", next="trace_next_age")]
    nodes = [ir.Node("trace_next_age", width, "add", [False, width, age, _const(width, 1)])]
    checks = []
    for cycle, row in enumerate(rows):
        when = f"trace_{cycle}"
        nodes.append(ir.Node(when, 1, "eq", [False, 1, age, _const(width, cycle)]))
        for sig, value in zip(model.inputs, row, strict=True):
            name = f"{when}_{sig.name}"
            nodes.append(ir.Node(name, 1, "eq", [False, 1, _bus("i", sig.name, sig.width),
                                                 _const(sig.width, value)]))
            checks.append(ir.Check(name, "assume", _bus("w", when, 1), _bus("w", name, 1), ""))
    nodes.append(ir.Node("trace_end", 1, "eq", [False, 1, age, _const(width, len(rows))]))
    target = ir.Check("trace_end", "cover", _const(1, 1), _bus("w", "trace_end", 1), "")
    for sig, bus in model.outputs:
        name = f"trace_out_{sig.name}"
        nodes.append(ir.Node(name, sig.width, "bus", [bus]))
        states.append(ir.StateVar(name, sig.width, name, next=name))
    traced = replace(model, states=model.states + states, nodes=model.nodes + nodes, checks=checks)
    problem = btor.emit_cover(traced, target)
    path = tmp_path / "trace.btor"
    path.write_text(problem, encoding="utf-8")
    result = invariant.run_bmc(path, "btormc", len(rows), 30)
    assert result.status == "sat", result.log
    inputs, frames = invariant.parse_witness(problem, result.log)
    assert [[int(inputs[cycle][sig.name], 2) for sig in model.inputs] for cycle in range(len(rows))] == rows
    return [[int(frames[cycle + 1][state.name], 2) for state in states[1:]] for cycle in range(len(rows))]


def _sim_outputs(model, rows):
    probes = {f"{piece.ref.space}_{piece.ref.name}_{bit}": (piece.ref, bit)
              for _, bus in model.outputs for piece in bus if piece.ref
              for bit in range(piece.lo, piece.lo + piece.length)}
    _, observed = sim.state_probe_trace(model, rows, probes)

    def read(bus, cycle):
        bits = []
        for piece in reversed(bus):
            if piece.ref is None:
                bits.append(format(piece.value, f"0{piece.length}b"))
            else:
                bits.extend(observed[f"{piece.ref.space}_{piece.ref.name}_{bit}"][cycle]
                            for bit in reversed(range(piece.lo, piece.lo + piece.length)))
        return int("".join(bits), 2)

    return [[read(bus, cycle) for _, bus in model.outputs] for cycle in range(len(rows))]


needs_btormc = pytest.mark.skipif(not tools.find("btormc"), reason="needs btormc")


@needs_btormc
def test_dual_port_transparency_and_masked_write_priority(tmp_path):
    model = _dual_port_model(2)
    rows = [[2, 2, 2, 0b0011, 0b1001, 0b1110, 0b1011], [2, 1, 5, 0, 0, 15, 15],
            [1, 1, 1, 15, 15, 15, 15], [7, 7, 7, 15, 15, 15, 15]]
    assert _bmc_outputs(model, rows, tmp_path) == [[12, 2, 9], [9, 9, 9], [0, 0, 0], [0, 0, 0]]


@needs_btormc
@pytest.mark.parametrize("design", ["fifo", "dual_port", "upper_address_limit"])
def test_random_bmc_trace_matches_simulator(tmp_path, design):
    if design == "fifo":
        if not tools.find("yosys"):
            pytest.skip("needs yosys")
        _, _, model = _build(tmp_path)
    else:
        model = _dual_port_model(2 if design == "dual_port" else 6)
    rng = Random(41)
    rows = [[rng.getrandbits(sig.width) for sig in model.inputs] for _ in range(30)]
    assert _bmc_outputs(model, rows, tmp_path) == _sim_outputs(model, rows)
