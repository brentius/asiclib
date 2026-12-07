"""RTL ≡ netlist on *reachable* states (M5): what synthesis merged or re-encoded.

Two things that synthesis does break the all-states step lemma, and both are
true only on reachable states:

- **Merged duplicate registers.** The RTL has two identical reset synchronisers;
  synthesis merges each pair into one flop. The state map maps the merged flop
  to one copy, but the netlist logic it drives belongs to the other copy, so the
  step lemma needs the copies to be equal: a register-correspondence invariant.
  `match_flops` proposes the equalities (they hold on the whole value trace),
  Houdini with Lean as the oracle keeps the inductive ones, and the proof states
  the step lemmas under `inv s = true`, proving `rtl_eq_netlist` from `init`.
- **FSM re-encoding.** LibreLane's `FSM_RECODE` turns a binary state into
  one-hot flops that keep the RTL bit names (`st[0]`, ...). The name match is
  wrong (they are decoders `st == k`); the value trace rejects it and the flop is
  matched to the decoder instead.

The netlists below are hand-written on `examples/lib/demo.lib`, so the tests are
self-contained.
"""

from __future__ import annotations

from pathlib import Path
from subprocess import CompletedProcess, TimeoutExpired
from types import SimpleNamespace

import pytest

from asiclib import config, difftest, netlist_eq, smt_cec, tools

REPO = Path(__file__).resolve().parents[2]
LIB = REPO / "examples" / "lib" / "demo.lib"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")


# Two identical reset synchronisers, each m -> s (the second stage). A netlist
# that merged each pair into one flop keeps the top m's name and the config s's
# name, and drives the x/z flops from the merged second stage.
MERGE_RTL = """
module merge(input clk, input d, output q, output y);
  reg m1, s1, m2, s2, x, z;
  always @(posedge clk) begin
    m1 <= 1'b1;
    s1 <= m1;
    m2 <= 1'b1;
    s2 <= m2;
    x <= s1 & d;
    z <= s2 & d;
  end
  assign q = x;
  assign y = z;
endmodule
"""

MERGE_GL = """
module merge(clk, d, q, y);
  input clk;
  input d;
  output q;
  output y;
  wire xd, zd;
  DFFRx1 fm (.CLK(clk), .D(1'b1), .RN(1'b1), .Q(m1));
  DFFRx1 fs (.CLK(clk), .D(m1), .RN(1'b1), .Q(s2));
  AND2x1 ax (.A(s2), .B(d), .Y(xd));
  DFFRx1 fx (.CLK(clk), .D(xd), .RN(1'b1), .Q(x));
  AND2x1 az (.A(s2), .B(d), .Y(zd));
  DFFRx1 fz (.CLK(clk), .D(zd), .RN(1'b1), .Q(z));
  assign q = x;
  assign y = z;
endmodule
"""

# A 3-bit binary FSM over five states; the netlist is its one-hot recode, with
# the flops keeping the RTL names st[0] ... st[4] (each is `st == k`). State 0's
# flop is stored inverted (a Q -> inverter -> st[0]) so that its power-on value,
# 0, is the decoder's 1: the one-hot netlist then starts one-hot, as the RTL does.
FSM_RTL = """
module fsm3(input clk, input [1:0] d, output q, output r);
  reg [2:0] st;
  always @(posedge clk) begin
    case (st)
      3'd0: st <= (d == 2'd0) ? 3'd4 : 3'd1;
      3'd1: st <= 3'd0;
      3'd2: st <= 3'd3;
      3'd3: st <= 3'd1;
      3'd4: st <= 3'd2;
      default: st <= 3'd0;
    endcase
  end
  assign q = (st == 3'd3);
  assign r = (st == 3'd1);
endmodule
"""

FSM_GL = """
module fsm3(clk, d, q, r);
  input clk;
  input [1:0] d;
  output q;
  output r;
  wire [4:0] st;
  wire st0n, o01, o23, oall, none, nd0, nd1, dz, dnz, t1, t4, e0t, e0n;
  wire e1, e2, e3, e4;
  DFFRx1 f0 (.CLK(clk), .D(e0n), .RN(1'b1), .Q(st0n));
  INVx1 i0 (.A(st0n), .Y(st[0]));
  DFFRx1 f1 (.CLK(clk), .D(e1), .RN(1'b1), .Q(st[1]));
  DFFRx1 f2 (.CLK(clk), .D(e2), .RN(1'b1), .Q(st[2]));
  DFFRx1 f3 (.CLK(clk), .D(e3), .RN(1'b1), .Q(st[3]));
  DFFRx1 f4 (.CLK(clk), .D(e4), .RN(1'b1), .Q(st[4]));
  OR2x1 o1 (.A(st[0]), .B(st[1]), .Y(o01));
  OR2x1 o2 (.A(st[2]), .B(st[3]), .Y(o23));
  OR2x1 o3 (.A(o01), .B(o23), .Y(oall));
  NOR2x1 n1g (.A(oall), .B(st[4]), .Y(none));
  OR2x1 e0g (.A(none), .B(st[1]), .Y(e0t));
  INVx1 i1 (.A(e0t), .Y(e0n));
  NOR2x1 dzg (.A(d[0]), .B(d[1]), .Y(dz));
  OR2x1 dnzg (.A(d[0]), .B(d[1]), .Y(dnz));
  AND2x1 t1g (.A(st[0]), .B(dnz), .Y(t1));
  OR2x1 e1g (.A(t1), .B(st[3]), .Y(e1));
  assign e2 = st[4];
  assign e3 = st[2];
  AND2x1 t4g (.A(st[0]), .B(dz), .Y(t4));
  assign e4 = t4;
  assign q = st[3];
  assign r = st[1];
endmodule
"""

# A netlist that really is different: the same decoders, but q reads st[1].
FSM_GL_BAD = FSM_GL.replace("  assign q = st[3];", "  assign q = st[1];")

# The same one-hot recode without the `none` default: every decoder is 0 in the
# unreachable codes 5, 6, 7, and the netlist then nexts to all-zero instead of
# state 0. The all-states step lemma is false; on the reachable states
# {0,1,2,3,4} it is true, so `st ∈ {0,1,2,3,4}` is exactly what the proof needs.
FSM_GL_VALUE = FSM_GL.replace("  OR2x1 e0g (.A(none), .B(st[1]), .Y(e0t));",
                              "  assign e0t = st[1];")

# A walking-zero register: `h <= {1'b1, h[7:1]}` from 0 reaches
# {0, 0x80, 0xC0, ..., 0xFF} -- ones fill in from the top, zeros shrink from the
# bottom. The netlist replaces each shift bit `h[i+1]` by `h[i] | h[i+1]`, which
# agrees on that set (a 1 only ever sits above a 1) but differs on an
# unreachable value such as 0x40 (a 1 below a 0).
WALK_RTL = """
module walk(input clk, output [7:0] q);
  reg [7:0] h;
  always @(posedge clk) h <= {1'b1, h[7:1]};
  assign q = h;
endmodule
"""

WALK_GL = """
module walk(clk, q);
  input clk;
  output [7:0] q;
  wire [7:0] h;
  wire [6:0] o;
  OR2x1 r0 (.A(h[0]), .B(h[1]), .Y(o[0]));
  OR2x1 r1 (.A(h[1]), .B(h[2]), .Y(o[1]));
  OR2x1 r2 (.A(h[2]), .B(h[3]), .Y(o[2]));
  OR2x1 r3 (.A(h[3]), .B(h[4]), .Y(o[3]));
  OR2x1 r4 (.A(h[4]), .B(h[5]), .Y(o[4]));
  OR2x1 r5 (.A(h[5]), .B(h[6]), .Y(o[5]));
  OR2x1 r6 (.A(h[6]), .B(h[7]), .Y(o[6]));
  DFFRx1 f0 (.CLK(clk), .D(o[0]), .RN(1'b1), .Q(h[0]));
  DFFRx1 f1 (.CLK(clk), .D(o[1]), .RN(1'b1), .Q(h[1]));
  DFFRx1 f2 (.CLK(clk), .D(o[2]), .RN(1'b1), .Q(h[2]));
  DFFRx1 f3 (.CLK(clk), .D(o[3]), .RN(1'b1), .Q(h[3]));
  DFFRx1 f4 (.CLK(clk), .D(o[4]), .RN(1'b1), .Q(h[4]));
  DFFRx1 f5 (.CLK(clk), .D(o[5]), .RN(1'b1), .Q(h[5]));
  DFFRx1 f6 (.CLK(clk), .D(o[6]), .RN(1'b1), .Q(h[6]));
  DFFRx1 f7 (.CLK(clk), .D(1'b1), .RN(1'b1), .Q(h[7]));
  assign q = h;
endmodule
"""

# A real difference on a reachable state: the top shift bit is an AND, so
# 0xC0, 0xE0, ... differ from the RTL.
WALK_GL_BAD = WALK_GL.replace("OR2x1 r6 (.A(h[6]), .B(h[7]), .Y(o[6]));",
                              "AND2x1 r6 (.A(h[6]), .B(h[7]), .Y(o[6]));")

# A wide (16-bit) walking-one register. Its reachable set is 17 values, too wide
# for a proactive cut, so only the step-lemma counterexample can name it; this
# is the `u_ph`/`u_core_ir` case of the Metronome run.
WIDE_RTL = """
module wide(input clk, output [15:0] q);
  reg [15:0] w;
  always @(posedge clk) w <= {w[14:0], 1'b1};
  assign q = w;
endmodule
"""

_WIDE_MID = "\n".join(
    f"  OR2x1 r{i} (.A(w[{i - 1}]), .B(w[{i}]), .Y(o[{i}]));" for i in range(1, 16))
_WIDE_FLOP = "\n".join(
    f"  DFFRx1 f{i} (.CLK(clk), .D(o[{i}]), .RN(1'b1), .Q(w[{i}]));" for i in range(1, 16))
WIDE_GL = f"""
module wide(clk, q);
  input clk;
  output [15:0] q;
  wire [15:0] w;
  wire [15:0] o;
{_WIDE_MID}
  DFFRx1 f0 (.CLK(clk), .D(1'b1), .RN(1'b1), .Q(w[0]));
{_WIDE_FLOP}
  assign q = w;
endmodule
"""


def _design(tmp_path: Path, name: str, rtl: str, gl: str) -> config.Design:
    rtl_path = tmp_path / f"{name}.v"
    rtl_path.write_text(rtl, encoding="utf-8")
    net = tmp_path / f"{name}_gl.v"
    net.write_text(gl, encoding="utf-8")
    d = config.from_files(name, [str(rtl_path)])
    d.netlist = [net]
    d.liberty = [LIB]
    return d


def test_netlist_uses_configured_stimulus_on_both_models(tmp_path, monkeypatch):
    (tmp_path / "rtl.v").write_text(FSM_RTL, encoding="utf-8")
    (tmp_path / "demo.lib").touch()
    (tmp_path / "stim.txt").write_text("d\n0\n3\n2\n1\n", encoding="utf-8")
    cfg = tmp_path / "design.toml"
    cfg.write_text('[design]\ntop = "fsm3"\nsources = ["rtl.v"]\n'
                   '[netlist]\nsources = ["rtl.v"]\nliberty = ["demo.lib"]\nstimulus = "stim.txt"\n',
                   encoding="utf-8")
    design = config.load(cfg)
    assert design.netlist_stimulus == tmp_path / "stim.txt"

    def capture(model, rows, work):
        assert rows == [[0], [3], [2], [1]]
        return []

    gate_calls = 0

    def gate_trace(model, rows, work, **kwargs):
        nonlocal gate_calls
        gate_calls += 1
        return capture(model, rows, work)

    monkeypatch.setattr(difftest, "state_probe_trace",
                        lambda model, rows, work, probes, **kwargs: (capture(model, rows, work), {}))
    monkeypatch.setattr(difftest, "state_trace", gate_trace)
    model = SimpleNamespace(inputs=[SimpleNamespace(origin="d", width=2)])
    first = netlist_eq._run_traces(model, model, {}, design, tmp_path)
    (tmp_path / "stim.txt").write_text("d\n1\n1\n1\n1\n", encoding="utf-8")
    netlist_eq._run_traces(model, model, {}, design, tmp_path, previous=first)
    assert gate_calls == 1


@needs_tools
def test_merged_registers_need_reachable_state_invariant(tmp_path):
    design = _design(tmp_path, "merge", MERGE_RTL, MERGE_GL)
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    # the merged flops are mapped to the top m and the config s, and the other
    # copies are equal to them only on reachable states (Yosys aliases the
    # x/z registers with the output ports q/y)
    assert sorted(m.reg for m in matches) == ["m1", "q", "s2", "y"]
    assert {"m1", "s2"} <= {m.reg for m in matches}
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "def inv (s :" in text and "BoundedRefines.ofInv" in text
    assert "inv_init" in text and "inv_step" in text
    # and each step lemma is stated under the invariant
    assert "inv s = true →" in text


@needs_tools
def test_merged_registers_with_grouped_step_lemmas(tmp_path, monkeypatch):
    """A large netlist proves its registers `GROUP` at a time; the invariant
    must be threaded through the group lemma's projections."""
    from asiclib import cuts
    monkeypatch.setattr(cuts, "GROUP_ABOVE", 0)  # force the grouped path
    design = _design(tmp_path, "merge", MERGE_RTL, MERGE_GL)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "next_group0" in text and "fun h =>" in text


@needs_tools
def test_fsm_recoding_matches_decoders(tmp_path):
    design = _design(tmp_path, "fsm3", FSM_RTL, FSM_GL)
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    decoders = sorted(m.decoder[1] for m in matches if m.decoder is not None)
    assert decoders == [0, 1, 2, 3, 4]
    assert {m.decoder[0] for m in matches if m.decoder is not None} == {"st"}
    # every decoder is a function of the RTL state, not a register bit
    assert all(m.net is None for m in matches)


@needs_tools
def test_different_netlist_fails(tmp_path):
    design = _design(tmp_path, "fsm3", FSM_RTL, FSM_GL_BAD)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert not result.ok
    assert "FAILED" in result.render()


@needs_tools
def test_unreachable_fsm_codes_need_a_value_set(tmp_path):
    """The one-hot netlist nexts to all-zero from every unreachable code, so the
    all-states step lemma is false. It is true on `st ∈ {0,1,2,3,4}`, proposed
    from the decoder values (and the value trace) and proved inductive."""
    design = _design(tmp_path, "fsm3", FSM_RTL, FSM_GL_VALUE)
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    decoders = sorted(m.decoder[1] for m in matches if m.decoder is not None)
    assert decoders == [0, 1, 2, 3, 4]
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "def inv (s :" in text and "BoundedRefines.ofInv" in text
    # the value-set conjunct is in the invariant, not just a decoder map
    assert "st == 0#3" in text and "st == 4#3" in text
    assert "inv s = true →" in text


@needs_tools
def test_walking_zero_needs_a_value_set(tmp_path, monkeypatch):
    """The netlist's shift bit is `h[i] | h[i+1]`, which agrees with the RTL on
    the walking-zero reachable set only; `h ∈ V` is proposed from a rich trace
    and proved inductive."""
    original = netlist_eq.invariant_candidates

    def add_noninductive_candidate(rtl, matches, traces, values):
        too_strong = netlist_eq._valueset_candidate(rtl, "h", [0], 8)
        return [*original(rtl, matches, traces, values), too_strong]

    monkeypatch.setattr(netlist_eq, "invariant_candidates", add_noninductive_candidate)
    design = _design(tmp_path, "walk", WALK_RTL, WALK_GL)
    matches, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    assert len(matches) == 8 and not any(m.inverted for m in matches)
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "def inv (s :" in text
    # the walk: zero, then 0x80, 0xC0, ... 0xFF
    assert "h == 0#8" in text and "h == 128#8" in text and "h == 255#8" in text
    assert "inv s = true →" in text
    invariant = text.split("def inv (s :", 1)[1].split("theorem inv_init", 1)[0]
    assert "((s).h == 0#8)" not in invariant


@needs_tools
def test_walking_zero_different_netlist_fails(tmp_path):
    design = _design(tmp_path, "walk", WALK_RTL, WALK_GL_BAD)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert not result.ok
    assert "FAILED" in result.render()


def _equalities_only(monkeypatch):
    original = netlist_eq.invariant_candidates

    def equalities_only(rtl, matches, tra, values=None):
        return [c for c in original(rtl, matches, tra, values) if c.kind == "equality"]

    monkeypatch.setattr(netlist_eq, "invariant_candidates", equalities_only)
    monkeypatch.setattr(netlist_eq, "PROBE_EMPTY", True)


@needs_tools
def test_counterexample_guided_candidates(tmp_path, monkeypatch):
    """With every proactive value set suppressed, the search checks the map's
    step and output obligations (on the SMT solver when one is installed),
    reads `st = 7` from the counterexample, and adds `st ∈ {0,1,2,3,4}`, which
    then proves the run."""
    _equalities_only(monkeypatch)
    design = _design(tmp_path, "fsm3", FSM_RTL, FSM_GL_VALUE)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    assert "counterexample-guided" in result.notes
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "st == 0#3" in text and "st == 4#3" in text
    assert "inv_proj_0" in text and "inv_step_0" in text
    assert "sorryAx" not in result.axioms
    solver = smt_cec.find_smt_solver()
    if netlist_eq.EXTERNAL_SMT and solver is not None:
        assert f"({solver[0]})" in result.notes


@needs_tools
def test_counterexample_guided_lean_fallback(tmp_path, monkeypatch):
    """The same search with the external solver off: the obligations are proved
    in small Lean files against a shared, precompiled probe model."""
    _equalities_only(monkeypatch)
    monkeypatch.setattr(netlist_eq, "EXTERNAL_SMT", False)
    design = _design(tmp_path, "fsm3", FSM_RTL, FSM_GL_VALUE)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    assert "counterexample-guided" in result.notes
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "st == 0#3" in text and "st == 4#3" in text
    search = tmp_path / "w" / "invariant"
    assert (search / "ASIClibNetlistProbeModel.olean").is_file()
    probes = list(search.glob("Probe*.lean"))
    assert len(probes) > 1
    assert all(probe.read_text(encoding="utf-8").startswith("import ASIClibNetlistProbeModel\n")
               for probe in probes)


@needs_tools
def test_wide_register_value_set_from_counterexample(tmp_path):
    """A 16-bit register's 17-value reachable set is too wide to propose up
    front; the all-states lemma fails, the probe reads the assigned value, and
    the guided candidate `q ∈ {0,1,3,...,65535}` proves the run."""
    design = _design(tmp_path, "wide", WIDE_RTL, WIDE_GL)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    assert "counterexample-guided" in result.notes
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "def inv (s :" in text
    assert "q == 0#16" in text and "q == 65535#16" in text


@needs_tools
def test_output_equivalence_guides_invariant_search(tmp_path):
    # The state map commutes for every state. Only the output simplifies
    # w[15] | w[14] to w[14], which needs the walking-one invariant.
    rtl = WIDE_RTL.replace("assign q = w;", "assign q = {w[15:1], w[15] | w[14]};")
    gate = WIDE_GL.replace(_WIDE_MID, "\n".join(
        f"  assign o[{i}] = w[{i - 1}];" for i in range(1, 16)
    )).replace("assign q = w;", "assign q = {w[15:1], w[14]};")
    design = _design(tmp_path, "wide", rtl, gate)
    _, result = netlist_eq.prove(design, tmp_path / "w")
    assert result.ok, result.render()
    # the output obligation failed first (on the solver, or in a Lean probe file)
    assert "out.q" in result.notes or "Probe0_outputs.lean: FAILED" in result.notes
    text = (tmp_path / "w" / "GlCheck.lean").read_text(encoding="utf-8")
    assert "theorem rtl_eq_netlist :" in text
    invariant = text.split("def inv (s :", 1)[1].split("theorem inv_init", 1)[0]
    assert "w == 0#16" in invariant and "w == 65535#16" in invariant


def test_counterexample_parser():
    """`bv_decide` prints `s.partN.name = v#w`; the parser maps it back."""
    text = """
    Consider the following assignment:
    s.part1.u_host_st = 7#3
    s.u_dr = 254#8
    s.flag = true
    i.rst_n = 1#1
    Consider the following assignment:
    s.part1.u_host_st = 3#3
    s.flag = false
    s.u_dr = -2#8
    """
    found = netlist_eq.counterexamples(text)
    assert found["part1.u_host_st"] == {7, 3}
    assert found["u_dr"] == {254}
    assert found["flag"] == {0, 1}
    assert "rst_n" not in found


def test_timed_out_probe_keeps_completed_counterexamples(tmp_path, monkeypatch):
    chunk = [netlist_eq.FlopMatch(f"q{k}", f"q{k}", "q", k, False, "q") for k in range(9)]
    monkeypatch.setattr(netlist_eq, "_group_chunks", lambda matches: [(0, matches), (1, matches)])
    monkeypatch.setattr(netlist_eq, "_probe_model", lambda *args: [])
    monkeypatch.setattr(tools, "require", lambda name: Path(name))
    monkeypatch.setattr(tools, "lean_root", lambda: tmp_path)

    def simulate_lean(command, cwd, timeout, **kwargs):
        if "-o" in command:
            return CompletedProcess(command, 0, "")
        if command[-1].name == "Probe0_0.lean":
            return CompletedProcess(command, 1, "s.q = 0#9\ns.q = 1#9\n")
        raise TimeoutExpired(command, timeout, output=b"s.q = 255#9\ns.q = 1#9\n")

    monkeypatch.setattr(tools, "run", simulate_lean)
    failing, assignments, _ = netlist_eq._probe_obligations(
        SimpleNamespace(outputs=[]), chunk, "", "", [], [], [], (),
        "true", "Rtl", "Gate", "Eq", tmp_path, 0,
    )
    assert failing == ["Probe0_0.lean", "Probe0_1.lean"]
    assert assignments == {"q": {0, 1, 255}}
    rtl = SimpleNamespace(states=[SimpleNamespace(name="q", width=9)], memories=[], instances=[])
    monkeypatch.setattr(netlist_eq, "VALUE_SETS_ENABLED", True)
    candidates = netlist_eq._guidance_candidates(rtl, assignments, {"q": {0, 1}}, set())
    assert any(c.desc == "q in {0,1}" for c in candidates)
    source = tmp_path / "invariant" / failing[1]
    assert "theorem probe1_8" in source.read_text(encoding="utf-8")
    assert "timed out" in source.with_suffix(".log").read_text(encoding="utf-8")
