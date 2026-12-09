"""Auditing generated proofs: the Lean theorem audit and the non-vacuity check.

The unit tests need no tools. The Lean tests check small files that call
`#asiclib_audit*`; the non-vacuity tests run Yosys and pono.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import subprocess

import pytest

from asiclib import audit, config, ir, lean_worker, protocols, tools
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "pono", "lake")),
    reason="needs yosys, pono and lake")


# ---------------------------------------------------------------------------
# audit_line / parse_audit: no tools


def test_audit_line_expected_type():
    assert audit.audit_line("T.t", expected_type="1 = 1") == "#asiclib_audit T.t : 1 = 1"


def test_audit_line_required_ns():
    assert audit.audit_line("T.t", required_ns="Gen.X") == "#asiclib_audit_in T.t Gen.X"


def test_audit_line_both():
    lines = audit.audit_line("T.t", expected_type="1 = 1", required_ns="Gen.X").splitlines()
    assert lines == ["#asiclib_audit T.t : 1 = 1", "#asiclib_audit_in T.t Gen.X"]


def test_audit_line_pure_variants():
    lines = audit.audit_line("T.t", expected_type="1 = 1", required_ns="Gen.X",
                             allow_compiled=False).splitlines()
    assert lines == ["#asiclib_audit_pure T.t : 1 = 1", "#asiclib_audit_in_pure T.t Gen.X"]


def test_audit_line_needs_something_to_check():
    with pytest.raises(ValueError):
        audit.audit_line("T.t")


def _ok(name: str, axioms: str = "propext", compiled: str = "false") -> str:
    return f"ASICLIB_AUDIT_OK {name} compiled={compiled} axioms=[{axioms}]"


def test_parse_audit_pure_and_compiled():
    pure = audit.parse_audit(_ok("A.t", "Classical.choice,propext"), ["A.t"])
    assert pure.ok and not pure.records[0].compiled
    assert pure.axioms == ["Classical.choice", "propext"]
    compiled = audit.parse_audit(
        _ok("A.t", "Lean.ofReduceBool,propext", "true"), ["A.t"])
    assert compiled.ok and compiled.records[0].compiled
    assert "Lean.ofReduceBool" in compiled.axioms


def test_parse_audit_no_axioms():
    result = audit.parse_audit(_ok("A.t", ""), ["A.t"])
    assert result.ok and result.axioms == [] and result.records[0].axioms == []


def test_parse_audit_missing_theorem_fails_closed():
    result = audit.parse_audit(_ok("A.other"), ["A.t"])
    assert not result.ok and "A.t" in result.error
    assert not audit.parse_audit("", ["A.t"]).ok


def test_parse_audit_every_expected_theorem_needs_a_line():
    out = _ok("A.one") + "\n" + _ok("A.two")
    assert audit.parse_audit(out, ["A.one", "A.two"]).ok
    result = audit.parse_audit(out, ["A.one", "A.two", "A.three"])
    assert not result.ok and "A.three" in result.error


def test_parse_audit_rejects_sorry():
    result = audit.parse_audit(_ok("A.t", "propext,sorryAx"), ["A.t"])
    assert not result.ok and "sorryAx" in result.error
    assert "sorryAx" in result.axioms


def test_parse_audit_duplicate_records_must_agree():
    agree = _ok("A.t", "propext") + "\n" + _ok("A.t", "propext")
    assert audit.parse_audit(agree, ["A.t"]).ok
    assert len(audit.parse_audit(agree, ["A.t"]).records) == 1
    for other in (_ok("A.t", "propext,Quot.sound"), _ok("A.t", "propext", "true")):
        result = audit.parse_audit(_ok("A.t", "propext") + "\n" + other, ["A.t"])
        assert not result.ok and "inconsistent" in result.error


# ---------------------------------------------------------------------------
# The Lean commands themselves


def _lean(tmp_path: Path, body: str, header: str = "import ASIClib\n"):
    src = tmp_path / "Audited.lean"
    text = header + "\nset_option autoImplicit false\n\n" + body + "\n"
    src.write_text(text, encoding="utf-8")
    ok, out = lean_worker.check(src, text, module_name="Audited", timeout=900)
    return subprocess.CompletedProcess(["lean_worker"], 0 if ok else 1, out)


RR_ALWAYS = """
#asiclib_audit Gen.RrArbiter.Inv.always :
  ∀ (stim : Nat → Gen.RrArbiter.Input) (n : Nat),
    Gen.RrArbiter.prop (Gen.RrArbiter.machine.stateAt stim Gen.RrArbiter.init n) (stim n) = true
"""

INVARIANT_TYPE = """∀ {S I O : Type} (M : ASIClib.Machine S I O) (stim : Nat → I) (init : S) (inv : S → Prop),
    inv init → (∀ s i, inv s → inv (M.step s i)) → ∀ n, inv (M.stateAt stim init n)"""


@needs_tools
def test_lean_audit_accepts_valid_theorems(tmp_path):
    r = _lean(tmp_path, RR_ALWAYS + f"""
#asiclib_audit_in Gen.RrArbiter.Inv.always Gen.RrArbiter
#asiclib_audit_pure ASIClib.Machine.invariant : {INVARIANT_TYPE}
#asiclib_audit_in_pure ASIClib.Machine.invariant ASIClib.Machine
""", header="import ASIClib\nimport ASIClibTest.Gen.RrArbiterInv\n")
    assert r.returncode == 0 and "error" not in r.stdout, r.stdout
    result = audit.parse_audit(r.stdout, ["Gen.RrArbiter.Inv.always", "ASIClib.Machine.invariant"])
    assert result.ok, result.error
    by_name = {rec.theorem: rec for rec in result.records}
    always = by_name["Gen.RrArbiter.Inv.always"]
    # the generated invariant proof closes its steps with `bv_decide`: a compiled axiom, no `sorryAx`
    assert always.compiled and any("bv_decide" in a for a in always.axioms)
    assert "sorryAx" not in result.axioms
    invariant = by_name["ASIClib.Machine.invariant"]
    assert not invariant.compiled
    assert set(invariant.axioms) <= {"propext", "Classical.choice", "Quot.sound"}


@needs_tools
@pytest.mark.parametrize("body, message", [
    pytest.param("theorem t : 1 = 2 := sorry\n#asiclib_audit t : 1 = 2", "sorryAx", id="sorry"),
    pytest.param("axiom cheat : 1 = 2\ntheorem t : 1 = 2 := cheat\n#asiclib_audit t : 1 = 2",
                 "unapproved axiom", id="custom-axiom"),
    pytest.param("axiom fake : 1 = 1\n#asiclib_audit fake : 1 = 1", "not a theorem",
                 id="axiom-as-theorem"),
    pytest.param("def notThm : Nat := 1\n#asiclib_audit notThm : Nat", "not a theorem", id="def"),
    pytest.param("theorem t : 1 = 1 := rfl\n#asiclib_audit t : False", "type mismatch",
                 id="wrong-statement-false"),
    pytest.param("theorem t : 1 = 1 := rfl\n#asiclib_audit t : 2 = 2 ∧ 1 = 1", "type mismatch",
                 id="wrong-statement"),
    pytest.param("theorem t : 1 = 1 := rfl\n#asiclib_audit_in t Gen.Nothing", "does not reference namespace",
                 id="wrong-namespace"),
])
def test_lean_audit_rejects(tmp_path, body, message):
    r = _lean(tmp_path, body)
    assert r.returncode != 0, r.stdout
    assert message in r.stdout, r.stdout
    assert not audit.parse_audit(r.stdout, ["t"]).ok


@needs_tools
@pytest.mark.parametrize("proof, header", [
    pytest.param("theorem t : (2 : Nat) + 2 = 4 := by native_decide", "import ASIClib\n",
                 id="native_decide"),
    pytest.param("theorem t : ∀ x y : BitVec 8, x * y = y * x := by\n  intro x y\n  bv_decide",
                 "import ASIClib\nimport Std.Tactic.BVDecide\n", id="bv_decide"),
])
def test_lean_audit_pure_rejects_compiled_axioms(tmp_path, proof, header):
    statement = "(2 : Nat) + 2 = 4" if "native_decide" in proof else "∀ x y : BitVec 8, x * y = y * x"
    pure = _lean(tmp_path, f"{proof}\n#asiclib_audit_pure t : {statement}", header)
    assert pure.returncode != 0, pure.stdout
    assert "compiled-evaluation axiom" in pure.stdout, pure.stdout
    assert not audit.parse_audit(pure.stdout, ["t"]).ok
    # the same theorem is fine when compiled evaluation is allowed, and is reported as such
    allowed = _lean(tmp_path, f"{proof}\n#asiclib_audit t : {statement}", header)
    assert allowed.returncode == 0 and "error" not in allowed.stdout, allowed.stdout
    result = audit.parse_audit(allowed.stdout, ["t"])
    assert result.ok and result.records[0].compiled


# ---------------------------------------------------------------------------
# Non-vacuity

HOLD_V = """
module hold (input clk, input d, output reg q);
  initial q = 1'b0;
  always @(posedge clk) q <= d;
  always @* begin
%s  end
endmodule
"""

UNREACHABLE_V = """
module hold (input clk, input d, output reg q);
  initial q = 1'b0;
  reg flag = 1'b0;
  always @(posedge clk) begin
    q <= d;
    flag <= flag;
  end
  always @* if (flag) assert (1'b0);
endmodule
"""


def _model(tmp_path: Path, top: str, text: str) -> ir.Model:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{top}.v"
    src.write_text(text, encoding="utf-8")
    design = config.from_files(top, [str(src)])
    design.clock = "clk"
    return ir.build(elaborate(design, tmp_path / "yosys"), design)


@needs_tools
def test_non_vacuous_control(tmp_path):
    model = _model(tmp_path, "hold", HOLD_V % "    assume (d == 1'b0);\n    assert (q == 1'b0 || q == 1'b1);\n")
    result = audit.check_non_vacuity(model, tmp_path / "vac")
    assert result.ok and result.status == "non-vacuous", result.summary


@needs_tools
def test_non_vacuous_rr_arbiter(tmp_path):
    design = config.load(REPO / "examples" / "rr_arbiter" / "design.toml")
    model = ir.build(elaborate(design, tmp_path / "yosys"), design)
    result = audit.check_non_vacuity(model, tmp_path / "vac")
    assert result.ok and result.status == "non-vacuous", result.summary


@needs_tools
def test_non_vacuous_skid_buffer_wrapped(tmp_path):
    design = config.load(REPO / "examples" / "skid_buffer" / "design.toml")
    net = elaborate(replace(design, cuts=[]), tmp_path / "plain")
    wrapped = protocols.wrap(design, net, design.interfaces, tmp_path / "interfaces")
    model = ir.build(elaborate(wrapped, tmp_path / "interfaces" / "yosys"), wrapped)
    assert model.asserts() and model.assumes()
    result = audit.check_non_vacuity(model, tmp_path / "vac")
    assert result.ok and result.status == "non-vacuous", result.summary


@needs_tools
def test_vacuous_contradictory_assumptions(tmp_path):
    model = _model(tmp_path, "hold", HOLD_V % ("    assume (d == 1'b0);\n    assume (d == 1'b1);\n"
                                                "    assert (q == 1'b0);\n"))
    result = audit.check_non_vacuity(model, tmp_path / "vac")
    assert not result.ok and result.status == "vacuous", result.summary
    assert "assumptions" in result.summary or "no assertions" in result.summary


@needs_tools
def test_vacuous_constant_zero_enable(tmp_path):
    model = _model(tmp_path, "hold", HOLD_V % "    if (1'b0) assert (q == 1'b0);\n")
    result = audit.check_non_vacuity(model, tmp_path / "vac")
    assert not result.ok and result.status == "vacuous", result.summary


@needs_tools
def test_vacuous_unreachable_enable(tmp_path):
    model = _model(tmp_path, "hold", UNREACHABLE_V)
    result = audit.check_non_vacuity(model, tmp_path / "vac")
    assert not result.ok and result.status == "vacuous", result.summary


@needs_tools
def test_vacuous_with_live_and_unreachable_assertions(tmp_path):
    model = _model(tmp_path, "hold", HOLD_V % (
        "    assume (d == 1'b0);\n"
        "    assert (q == 1'b0);\n"
        "    if (q) assert (d == 1'b0);\n"
    ))
    live, dead = model.asserts()
    assert live.en == [ir.Piece(1, value=1)]
    dead_label = dead.origin or dead.name

    result = audit.check_non_vacuity(model, tmp_path / "vac")

    assert not result.ok and result.status == "vacuous", result.summary
    assert result.dead_assertions == [dead_label]
    assert dead_label in result.summary


def test_vacuous_with_live_and_constant_zero_assertions(tmp_path):
    model = ir.Model("hold", "hold", "", "", None, [], [], [], [], [], checks=[
        ir.Check("live", "assert", [ir.Piece(1, value=1)], [ir.Piece(1, value=1)], ""),
        ir.Check("dead_one", "assert", [ir.Piece(1)], [ir.Piece(1)], "rtl.v:10"),
        ir.Check("dead_two", "assert", [ir.Piece(1)], [ir.Piece(1)], ""),
    ])

    result = audit.check_non_vacuity(model, tmp_path / "vac")

    assert not result.ok and result.status == "vacuous", result.summary
    assert result.dead_assertions == ["rtl.v:10", "dead_two"]
    assert all(label in result.summary for label in result.dead_assertions)


@needs_tools
def test_non_vacuous_with_shared_and_distinct_live_enables(tmp_path):
    inputs = [ir.Signal("d", 1, "d"), ir.Signal("valid", 1, "valid")]
    d = ir.Piece(1, ir.Ref("i", "d"))
    valid = ir.Piece(1, ir.Ref("i", "valid"))
    model = ir.Model("hold", "hold", "", "", None, inputs, [], [], [], [], checks=[
        ir.Check("first", "assert", [d], [d], ""),
        ir.Check("second", "assert", [d], [valid], ""),
        ir.Check("third", "assert", [valid], [d], ""),
    ])
    work = tmp_path / "vac"

    result = audit.check_non_vacuity(model, work)

    assert result.ok and result.status == "non-vacuous", result.summary
    assert result.dead_assertions == result.unwitnessed_assertions == []
    assert len(list(work.glob("*.btor"))) == 3  # one trace and two enable checks


@needs_tools
def test_ic3_can_witness_enable_beyond_bmc_bound(tmp_path):
    model = _model(tmp_path, "hold", HOLD_V % "    if (q) assert (d == 1'b0);\n")

    result = audit.check_non_vacuity(model, tmp_path / "vac", reach_bound=0)

    assert result.ok and result.status == "non-vacuous", result.log


@needs_tools
def test_vacuous_no_assertions(tmp_path):
    model = _model(tmp_path, "hold", HOLD_V % "")
    result = audit.check_non_vacuity(model, tmp_path / "vac")
    assert not result.ok and result.status == "vacuous"
