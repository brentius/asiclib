"""Cone-local invariant proofs and sharded equivalence checking."""

from dataclasses import replace
from pathlib import Path

import pytest

from asiclib import config, cuts, emit_lean, netlist_eq, parallel_proof, revision, tools
from asiclib.cli import main
from asiclib.ir import Model, Node, Piece, Ref, Signal, StateVar


ROOT = Path(__file__).resolve().parents[2]
ACC = ROOT / "examples" / "acc_pair" / "design.toml"
UART = ROOT / "examples" / "uart_tx" / "design.toml"
needs_lean = pytest.mark.skipif(tools.find("lake") is None, reason="needs lake")
needs_yosys = pytest.mark.skipif(tools.find("yosys") is None, reason="needs yosys")


def test_filter_inv_clauses():
    clauses = [frozenset(regs) for regs in ({"c", "d"}, {"b", "c"}, {"a", "b"}, {"z"})]
    assert cuts.filter_inv_clauses(frozenset({"a"}), clauses) == [0, 1, 2]
    assert cuts.filter_inv_clauses(frozenset({"z"}), clauses) == [3]
    assert cuts.filter_inv_clauses(frozenset({"unused"}), clauses) == []


def test_next_register_support_includes_direct_refs_slices_and_holds():
    states = [StateVar("a", 2, "a", next="d"), StateVar("b", 2, "b"), StateVar("c", 2, "c")]
    nodes = [Node("dependency", 2, "test", [Ref("s", "a"), Piece(1, Ref("s", "c"))]),
             Node("d", 2, "test", [Ref("w", "dependency"), [Piece(2, Ref("i", "input"))]])]
    model = Model("Test", "test", "", "", None, [], [], states, [], nodes)
    assert cuts._src_clause_next_regs(model, frozenset({"a", "b"})) == frozenset({"a", "b", "c"})


def _wire(name, space, signal):
    return Node(name, 2, "bus", [[Piece(2, Ref(space, signal))]])


def _models(clause_count):
    states = [StateVar("r0", 2, "r0", next="d0")]
    nodes = [_wire("d0", "s", "r0")]
    for k in range(1, 4):
        states.append(StateVar(f"r{k}", 2, f"r{k}", next=f"d{k}"))
        nodes.append(_wire(f"d{k}", "s", f"r{k - 1}"))
    states.insert(1, StateVar("free", 2, "free", next="link"))
    nodes.append(_wire("link", "i", "value"))
    flag, wire = Signal("flag", 2, "flag"), Signal("witness", 2, "witness")
    wire_bus = [Piece(2, Ref("w", "link"))]
    src = Model("Source", "source", "", "", None, [Signal("value", 2, "value")],
                [(flag, [Piece(2, Ref("s", "r0"))]), (wire, wire_bus)], states, [], nodes)
    tgt = replace(src, name="Target", top="target",
                  outputs=[(flag, [Piece(2)]), (wire, wire_bus)] if clause_count else src.outputs)
    src_text, sdefs = emit_lean.emit_full(src, "Source")
    tgt_text, tdefs = emit_lean.emit_full(tgt, "Target", io_alias="Source")
    matches = [(r.name, r.name, f"s.{r.name}", "reg") for r in states]
    inv_clauses = [(f"(s.r{k} == 0#2)", f"((Source.next s i).r{k} == 0#2)", frozenset({f"r{k}"}))
                   for k in range(clause_count)]
    args = (tgt, "Target", src, "Source", matches, tdefs, sdefs, (), "Checked", "equivalence",
            ("source_eq_target", "target_eq_source"), "State map.", "Equivalent machines.")
    support = {"next.r0": frozenset({"r0"}), "next.free": frozenset(),
               "out.flag": frozenset({"r0"}), "out.witness": frozenset()}
    return src_text, tgt_text, args, dict(ons="Source", inv_clauses=inv_clauses, cone_reg_support=support)


def _compile(tmp_path, text):
    path = tmp_path / "Check.lean"
    path.write_text(text, encoding="utf-8")
    result = tools.run([tools.require("lake"), "env", "lean", "-DwarningAsError=true", path],
                       tools.lean_root(), timeout=120)
    assert result.returncode == 0, result.stdout
    assert "warning:" not in result.stdout, result.stdout


@needs_lean
@pytest.mark.parametrize("clause_count", [1, 2, 3, 4])
def test_invariant_projections(tmp_path, clause_count):
    src_text, tgt_text, args, kwargs = _models(clause_count)
    proof = cuts.emit_map_equiv(*args, **kwargs)
    free = proof.split("theorem next_free ", 1)[1].split("\ntheorem ", 1)[0]
    assert "inv_proj_" not in free
    assert "model_reduce [abs, inv," not in proof
    if clause_count >= 2:
        step = proof.split("theorem inv_step_1 ", 1)[1].split("\ntheorem ", 1)[0]
        assert "inv_proj_0 s h" in step
        assert "inv_proj_1 s h" not in step
    _compile(tmp_path, cuts.bundle(cuts.Generated(args[2], args[0], src_text, tgt_text, proof)))


@needs_lean
@pytest.mark.parametrize("clause_count,grouped", [(0, True), (2, False), (2, True)])
def test_cutpoints_in_step_and_output(tmp_path, monkeypatch, clause_count, grouped):
    if grouped:
        monkeypatch.setattr(cuts, "GROUP_ABOVE", 0)
        monkeypatch.setattr(cuts, "GROUP", 3)
    src_text, tgt_text, args, kwargs = _models(clause_count)
    rtl, rtl_defs = emit_lean.wire_def(args[2], "cp_rtl_0", "link", 1, "Source.State", "Source.Input",
                                      arg_names=("state", "stim"))
    gate, gate_defs = emit_lean.wire_def(args[0], "cp_gate_0", "link", 1, "Target.State", "Source.Input")
    word, word_defs = emit_lean.wire_def(args[2], "cp_word", "link", None, "Source.State", "Source.Input")
    premise = "inv s = true → " if clause_count else ""
    call = "cp_eq_0 s i h" if clause_count else "cp_eq_0 s i"
    kwargs.update(cutpoints_prelude=rtl + gate + word + [
        "theorem cp_eq_0 (s : Source.State) (i : Source.Input) :",
        f"    {premise}cp_gate_0 (abs s) i = cp_rtl_0 s i := by",
        "  intro _; rfl" if clause_count else "  rfl", "",
    ], cutpoints_unfold=tuple(word_defs),
        cone_cutpoints={key: ([call], rtl_defs + gate_defs, ["cp_word s i"])
                        for key in ("next.free", "out.witness")})
    proof = cuts.emit_map_equiv(*args, **kwargs)
    assert proof.count("apply_cutpoints") == 2
    assert "generalizing [cp_word s i]" in proof
    if grouped:
        group = proof.split("theorem next_group0 ", 1)[1].split("\ntheorem ", 1)[0]
        assert group.count("model_reduce") == 1
        if clause_count:
            assert "inv_proj_0 s h" in group and "cone_eq_inv" in group
    _compile(tmp_path, cuts.bundle(cuts.Generated(args[2], args[0], src_text, tgt_text, proof)))

    def split(text):
        lines = text.splitlines()
        return ("\n".join(line for line in lines if not line.startswith("import ")),
                tuple(line.removeprefix("import ") for line in lines if line.startswith("import ")))

    src_body, src_imports = split(src_text)
    tgt_body, tgt_imports = split(tgt_text)
    sharded = cuts.emit_map_equiv_sharded(src_body, tgt_body, src_imports, tgt_imports,
                                          *args, shard_count=2, **kwargs)
    ok, _, log = parallel_proof.run_sharded_lean("Equiv", *sharded, tmp_path, timeout=120)
    assert ok, log


@needs_yosys
def test_legacy_cut_equivalence_output(tmp_path):
    out = tmp_path / "lean" / "ASIClibTest" / "Gen"
    assert main(["gen", str(ACC), "-o", str(out / "AccPair.lean"),
                 "--workdir", str(tmp_path / "yosys")]) == 0
    expected = ROOT / "lean" / "ASIClibTest" / "Gen" / "AccPairCutEq.lean"
    assert (out / expected.name).read_text(encoding="utf-8") == expected.read_text(encoding="utf-8")


@needs_yosys
def test_legacy_uart_equivalence_output(tmp_path):
    # The checked-in proof predates reachability search. Use its original map inputs.
    rtl, _, gate, _ = netlist_eq.build_pair(config.load(UART), workdir=tmp_path)
    rns, gns = "Gen.UartTx", "Gen.UartTx.Netlist"
    _, rdefs = emit_lean.emit_full(rtl, rns)
    _, gdefs = emit_lean.emit_full(gate, gns, io_alias=rns)
    bits = [("tx", 0), ("tick", 0), ("tick", 1)]
    bits += [("frame", k) for k in range(1, 10)] + [("left", k) for k in range(4)]
    matches = [netlist_eq.FlopMatch(flop.name, flop.name, reg, bit, reg == "tx", reg)
               for flop, (reg, bit) in zip(gate.states, bits, strict=True)]
    proof = cuts.emit_map_equiv(
        gate, gns, rtl, rns, [(m.field, m.path, netlist_eq._expr(rtl, m), "reg") for m in matches],
        gdefs, rdefs, ("ASIClibTest.Gen.UartTx", "ASIClibTest.Gen.UartTxNetlist"), "Gen.UartTx.NetlistEq",
        "the RTL equals its gate-level netlist (16 flops, 1 stored inverted)",
        ("rtl_eq_netlist", "netlist_eq_rtl"),
        "The netlist state of an RTL state: each flop is one RTL register bit (inverted where synthesis stored it so).",
        "", init_ok=False, ons=rns)
    expected = ROOT / "lean" / "ASIClibTest" / "Gen" / "UartTxNetlistEq.lean"
    assert proof == expected.read_text(encoding="utf-8")


@pytest.fixture
def force_shards(monkeypatch):
    monkeypatch.setattr(cuts, "GROUP_ABOVE", 0)
    monkeypatch.setattr(parallel_proof, "SHARD_ABOVE", 2)
    monkeypatch.setattr(parallel_proof, "PROOF_WORKERS", 2)


def _assert_shards(work, prefix):
    assert (work / f"{prefix}.lean").is_file()
    for pattern in (f"{prefix}*Base.olean", f"{prefix}*Shard0.olean", f"{prefix}*Shard1.olean"):
        assert list(work.rglob(pattern)), pattern


@needs_lean
@needs_yosys
def test_cuts_sharded(tmp_path, monkeypatch, force_shards):
    monkeypatch.setattr(cuts, "GROUP", 2)
    result = cuts.prove(config.load(ACC), tmp_path)
    assert result.ok, result.render()
    _assert_shards(tmp_path, "CutCheck")


@needs_lean
@needs_yosys
def test_revision_sharded(tmp_path, monkeypatch, force_shards):
    monkeypatch.setattr(cuts, "GROUP", 1)
    design = config.load(ACC)
    result = revision.prove(design, design, tmp_path)
    assert result.ok, result.render()
    _assert_shards(tmp_path, "RevCheck")


@needs_lean
@needs_yosys
def test_check_bundle_fails_without_audit_namespace(tmp_path):
    flat, comp = cuts.build_both(config.load(ACC), workdir=tmp_path / "y")
    g = cuts.generate(flat, comp, f"CutCheck.{flat.name}")
    empty_eq = replace(g, eq_text="", _parts=None)
    result = cuts.check_bundle(empty_eq, tmp_path / "w")
    assert not result.ok
    assert "missing audit target" in result.log
