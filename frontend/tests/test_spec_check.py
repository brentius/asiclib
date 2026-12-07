"""Tier-2 specifications: `[spec]` in design.toml and `spec_check.prove`.

The config tests need no tools. The proof tests run Yosys and Lean on the
`examples/counter_spec` design and on variants of it.
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import shutil

import pytest

from asiclib import config, ir, spec_check, tools
from asiclib.config import SpecConfig
from asiclib.errors import ASIClibError
from asiclib.yosys import elaborate

REPO = Path(__file__).resolve().parents[2]
EXAMPLE = REPO / "examples" / "counter_spec"
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")),
    reason="needs yosys and lake")

# ---------------------------------------------------------------------------
# [spec] validation: no tools

BASE = '[design]\ntop = "t"\nsources = ["t.v"]\n'


def _load(tmp_path: Path, spec: str, with_file: bool = True) -> config.Design:
    (tmp_path / "t.v").write_text("module t(input a, output q); assign q = a; endmodule\n",
                                  encoding="utf-8")
    if with_file:
        (tmp_path / "S.lean").write_text("import ASIClib\n", encoding="utf-8")
    path = tmp_path / "design.toml"
    path.write_text(BASE + spec, encoding="utf-8")
    return config.load(path)


def test_spec_absent_by_default(tmp_path):
    assert _load(tmp_path, "").spec is None


def test_spec_defaults(tmp_path):
    design = _load(tmp_path, '\n[spec]\nfile = "S.lean"\ntheorem = "S.t"\n')
    spec = design.spec
    assert spec == SpecConfig(file=tmp_path / "S.lean", theorem="S.t")
    assert spec.allow_compiled is True and spec.premise == "ASIClib.noPrem"
    assert spec.ref_machine is None and spec.statement is None


def test_spec_all_keys(tmp_path):
    design = _load(tmp_path, '''
[spec]
file = "S.lean"
theorem = "S.t"
ref_machine = "S.m"
ref_init = "S.i"
premise = "S.p"
model_module = "Gen.T"
namespace = "Gen.T"
allow_compiled = false
''')
    spec = design.spec
    assert (spec.ref_machine, spec.ref_init, spec.premise) == ("S.m", "S.i", "S.p")
    assert (spec.model_module, spec.namespace, spec.allow_compiled) == ("Gen.T", "Gen.T", False)


@pytest.mark.parametrize("spec, message", [
    pytest.param('file = "S.lean"\n', "needs `file` and `theorem`", id="no-theorem"),
    pytest.param('theorem = "S.t"\n', "needs `file` and `theorem`", id="no-file"),
    pytest.param('file = "Missing.lean"\ntheorem = "S.t"\n', "does not exist", id="missing-file"),
    pytest.param('file = "S.lean"\ntheorem = "S.t"\nref_machine = "S.m"\n',
                 "must appear together", id="ref-machine-without-init"),
    pytest.param('file = "S.lean"\ntheorem = "S.t"\nref_init = "S.i"\n',
                 "must appear together", id="ref-init-without-machine"),
    pytest.param('file = "S.lean"\ntheorem = "S.t"\npremise = "S.p"\n',
                 "requires `ref_machine`", id="premise-without-ref"),
    pytest.param('file = "S.lean"\ntheorem = "S.t"\nref_machine = "S.m"\nref_init = "S.i"\n'
                 'statement = "True"\n', "mutually exclusive", id="statement-and-ref"),
    pytest.param('file = "S.lean"\ntheorem = "S.t"\nallow_compiled = "no"\n',
                 "allow_compiled has the wrong type", id="allow-compiled-string"),
    pytest.param('file = "S.lean"\ntheorem = "S.t"\nallow_compiled = 0\n',
                 "allow_compiled has the wrong type", id="allow-compiled-int"),
    pytest.param('file = "S.lean"\ntheorem = ""\n', "non-empty string", id="empty-theorem"),
    pytest.param('file = "S.lean"\ntheorem = "S.t"\nbogus = 1\n', "unknown key", id="unknown-key"),
])
def test_spec_rejected(tmp_path, spec, message):
    with pytest.raises(ASIClibError, match=message):
        _load(tmp_path, "\n[spec]\n" + spec, with_file=not spec.startswith('file = "Missing'))


def test_prove_needs_a_spec(tmp_path):
    design = config.from_files("t", [])
    with pytest.raises(ASIClibError, match="no \\[spec\\] declared"):
        spec_check.prove(None, design)


def test_render():
    ok = spec_check.SpecResult(True, "S.t", ["propext"], False, 1.5, "pure kernel", "log")
    assert ok.render() == "spec S.t: PROVED (pure kernel, 1.5 s)"
    bad = spec_check.SpecResult(False, "S.t", [], False, 2.0, "boom", "x" * 5000)
    lines = bad.render().splitlines()
    assert lines[0] == "spec S.t: FAILED (boom, 2.0 s)"
    assert len(lines[1]) == 4000


# ---------------------------------------------------------------------------
# End to end

SPEC_TEXT = (EXAMPLE / "spec" / "CounterSpec.lean").read_text(encoding="utf-8")
HEAD, _, _TAIL = SPEC_TEXT.partition("/-- The register after a step")
TAIL = "/-- The register after a step" + _TAIL

STATEMENT = ("∀ (stim : Nat → Gen.Counter.Input) (n : Nat), "
             "(Gen.Counter.machine.stateAt stim Gen.Counter.init n).q.toNat < 10")
SAFETY_SPEC = """import ASIClib
import Gen.Counter

set_option autoImplicit false

namespace CounterSafe

theorem step_lt : ∀ (q : BitVec 4) (r e : BitVec 1), q.toNat < 10 →
    (Gen.Counter.next ⟨q⟩ ⟨r, e⟩).q.toNat < 10 := by
  decide

theorem q_lt_ten : %s := by
  intro stim n
  exact ASIClib.Machine.invariant Gen.Counter.machine stim Gen.Counter.init
    (fun s => s.q.toNat < 10) (by decide) (fun s i h => by
      obtain ⟨q⟩ := s
      obtain ⟨r, e⟩ := i
      exact step_lt q r e h) n

end CounterSafe
""" % STATEMENT

REFINES = ("ASIClib.BoundedRefines Gen.Counter.machine Gen.Counter.init "
           "CounterSpec.specMachine CounterSpec.specInit ASIClib.noPrem")


def _design(tmp_path: Path, spec_text: str | None = None, rtl: str | None = None,
            **spec_changes) -> config.Design:
    """A copy of `examples/counter_spec` (optionally with other RTL or spec text)."""
    root = tmp_path / "counter_spec"
    if root.exists():
        shutil.rmtree(root)
    shutil.copytree(EXAMPLE, root)
    if spec_text is not None:
        (root / "spec" / "CounterSpec.lean").write_text(spec_text, encoding="utf-8")
    if rtl is not None:
        (root / "rtl" / "counter.v").write_text(rtl, encoding="utf-8")
    design = config.load(root / "design.toml")
    return replace(design, spec=replace(design.spec, **spec_changes)) if spec_changes else design


def _prove(design: config.Design, work: Path):
    model = ir.build(elaborate(design, work / "yosys"), design)
    return spec_check.prove(model, design, work / "spec")


@needs_tools
def test_counter_spec_example_passes(tmp_path):
    design = config.load(EXAMPLE / "design.toml")
    assert design.spec.allow_compiled is False
    result = _prove(design, tmp_path)
    assert result.ok, result.render() + "\n" + result.log
    assert result.theorem == "CounterSpec.rtl_eq_spec"
    assert not result.compiled
    assert "sorryAx" not in result.axioms
    assert set(result.axioms) <= {"propext", "Classical.choice", "Quot.sound"}
    assert result.render().startswith("spec CounterSpec.rtl_eq_spec: PROVED (pure kernel")


@needs_tools
def test_statement_mode_passes(tmp_path):
    design = _design(tmp_path, spec_text=SAFETY_SPEC, theorem="CounterSafe.q_lt_ten",
                     ref_machine=None, ref_init=None, premise="ASIClib.noPrem",
                     statement=STATEMENT)
    result = _prove(design, tmp_path)
    assert result.ok, result.render() + "\n" + result.log
    assert not result.compiled and "sorryAx" not in result.axioms


@needs_tools
def test_statement_mode_rejects_a_different_statement(tmp_path):
    design = _design(tmp_path, spec_text=SAFETY_SPEC, theorem="CounterSafe.q_lt_ten",
                     ref_machine=None, ref_init=None, premise="ASIClib.noPrem",
                     statement=STATEMENT.replace("< 10", "< 9"))
    result = _prove(design, tmp_path)
    assert not result.ok
    assert "type mismatch" in result.log


@needs_tools
def test_namespace_only_mode(tmp_path):
    """No statement and no reference: the theorem must still mention the model's namespace."""
    design = _design(tmp_path, spec_text=SAFETY_SPEC, theorem="CounterSafe.q_lt_ten",
                     ref_machine=None, ref_init=None, premise="ASIClib.noPrem")
    assert _prove(design, tmp_path).ok
    # a theorem that never mentions Gen.Counter
    unrelated = SAFETY_SPEC.split("theorem q_lt_ten")[0] + "theorem q_lt_ten : 1 = 1 := rfl\n\nend CounterSafe\n"
    result = _prove(_design(tmp_path / "u", spec_text=unrelated, theorem="CounterSafe.q_lt_ten",
                            ref_machine=None, ref_init=None, premise="ASIClib.noPrem"), tmp_path / "u")
    assert not result.ok
    assert "does not reference namespace" in result.log


@needs_tools
def test_mutated_rtl_fails_with_the_same_spec(tmp_path):
    """The same `CounterSpec.lean` against a mod-11 counter must fail, even when the
    work directory still holds the `.olean` of the correct RTL."""
    work = tmp_path / "shared"
    good = config.load(EXAMPLE / "design.toml")
    assert _prove(good, work).ok
    stale = list((work / "spec").rglob("Counter.olean"))
    assert stale, "the first run should have left Gen/Counter.olean behind"

    rtl = (EXAMPLE / "rtl" / "counter.v").read_text(encoding="utf-8")
    assert "q == 4'd9" in rtl
    mutated = _design(tmp_path, rtl=rtl.replace("q == 4'd9", "q == 4'd10"))
    result = _prove(mutated, work)
    assert not result.ok, result.render()
    assert result.log


def _variant(tail: str) -> str:
    return HEAD + tail


NOT_PURE = TAIL.replace("  decide\n", "  native_decide\n")
assert NOT_PURE.count("native_decide") == 2

BV_AUX = """theorem aux_bv : ∀ x y : BitVec 8, x * y = y * x := by
  intro x y
  bv_decide

"""
BV_TAIL = BV_AUX + TAIL.replace("\nend CounterSpec\n", "").replace(
    "theorem rtl_eq_spec :", "theorem rtl_eq_spec_main :") + """
theorem rtl_eq_spec :
    BoundedRefines Gen.Counter.machine Gen.Counter.init specMachine specInit noPrem := by
  have _h := aux_bv 1#8 2#8
  exact rtl_eq_spec_main

end CounterSpec
"""

BAD_SPECS = {
    "sorry": _variant(TAIL.split("theorem rtl_eq_spec")[0] + """theorem rtl_eq_spec :
    BoundedRefines Gen.Counter.machine Gen.Counter.init specMachine specInit noPrem := by
  sorry

end CounterSpec
"""),
    "custom-axiom": _variant(TAIL.split("theorem rtl_eq_spec")[0] + """axiom cheat :
    BoundedRefines Gen.Counter.machine Gen.Counter.init specMachine specInit noPrem

theorem rtl_eq_spec :
    BoundedRefines Gen.Counter.machine Gen.Counter.init specMachine specInit noPrem := cheat

end CounterSpec
"""),
    "axiom-not-theorem": _variant(TAIL.split("theorem rtl_eq_spec")[0] + """axiom rtl_eq_spec :
    BoundedRefines Gen.Counter.machine Gen.Counter.init specMachine specInit noPrem

end CounterSpec
"""),
    "wrong-type": _variant(TAIL.split("theorem rtl_eq_spec")[0] + """theorem rtl_eq_spec : 1 = 1 := rfl

end CounterSpec
"""),
}


@needs_tools
@pytest.mark.parametrize("name, message", [
    ("sorry", "sorryAx"),
    ("custom-axiom", "unapproved axiom"),
    ("axiom-not-theorem", "not a theorem"),
    ("wrong-type", "type mismatch"),
])
def test_bad_specs_fail(tmp_path, name, message):
    result = _prove(_design(tmp_path, spec_text=BAD_SPECS[name]), tmp_path)
    assert not result.ok, result.render()
    assert message in result.log or message in result.summary, result.log


@needs_tools
def test_ill_typed_spec_fails_to_compile(tmp_path):
    broken = HEAD + TAIL.replace("  decide\n", "  simp\n", 1)
    result = _prove(_design(tmp_path, spec_text=broken), tmp_path)
    assert not result.ok
    assert "did not compile" in result.summary


@needs_tools
@pytest.mark.parametrize("variant", ["native_decide", "bv_decide"])
def test_compiled_proofs_follow_allow_compiled(tmp_path, variant):
    text = _variant(NOT_PURE if variant == "native_decide" else BV_TAIL)
    strict = _prove(_design(tmp_path / "strict", spec_text=text, allow_compiled=False),
                    tmp_path / "strict")
    assert not strict.ok, strict.render()
    assert "compiled-evaluation axiom" in strict.log
    lax = _prove(_design(tmp_path / "lax", spec_text=text, allow_compiled=True), tmp_path / "lax")
    assert lax.ok, lax.render() + "\n" + lax.log
    assert lax.compiled and "sorryAx" not in lax.axioms
    assert any(a == "Lean.ofReduceBool" or "_native." in a for a in lax.axioms)
