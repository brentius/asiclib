"""Cuts: a composed model built from separately generated modules, and the
proof that it equals the flat model (`composed_eq_flat`).

A design with `[cuts] modules = [...]` is elaborated twice with the same
recipe: once flat (the reference model, the one differential testing
covers) and once with the cut modules kept. The second gives a model whose
`State` holds one sub-state per instance and whose step calls each cut's own
`next`/`out`; it reuses the flat model's `Input` and `Output` types.

The equivalence file then defines the state map `abs : composed → flat`
(registers matched by their netlist cell, which flattening only prefixes
with the instance path) and proves, one register and one output at a time,
that `abs` commutes with the step. Each goal is closed by `bv_decide` after
`cells_simp` unfolds both models, so cross-boundary optimisation in the flat
netlist (constants folded through a port, say) is covered. Together they give
`BoundedRefines` in both directions with the trivial premise: the two models
have equal outputs under every stimulus.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path
import re
import tempfile
import time

from asiclib import emit_lean
from asiclib.config import Design
from asiclib.errors import ASIClibError
from asiclib.ir import Model, build
from asiclib.netlist import Netlist
from asiclib.yosys import elaborate


def _norm(cell: str) -> str:
    """A cell name with flattening's scope markers removed: `$flatten\\u0.$procdff$3` -> `u0.$procdff$3`."""
    text = cell.replace("$flatten\\", "")
    return re.sub(r"(^|\.)\\", r"\1", text)


@dataclass
class Leaf:
    key: str        # instance path + normalised cell
    expr: str       # the access path from `s` in the composed state
    kind: str       # "reg" | "mem"
    width: int


def _leaves(model: Model, expr: str = "s", prefix: str = "") -> list[Leaf]:
    names = emit_lean.state_names(model)
    out = []
    for v in model.states:
        out.append(Leaf(prefix + _norm(v.cell), f"{expr}.{emit_lean.field_path(names, v.name, str)}", "reg",
                        v.width))
    for m in model.memories:
        out.append(Leaf(prefix + _norm(m.cell), f"{expr}.{emit_lean.field_path(names, m.name, str)}", "mem",
                        m.width))
    for x in model.instances:
        out += _leaves(x.model, f"{expr}.{emit_lean.field_path(names, x.name, str)}",
                       prefix + _norm(x.origin) + ".")
    return out


@dataclass
class Match:
    field: str      # the flat State field
    path: str       # its access path in a flat State (`part0.x` when split)
    leaf: Leaf


def match_state(flat: Model, comp: Model) -> list[Match]:
    """Pair every flat register and memory with one composed leaf (fail closed)."""
    leaves = {}
    for leaf in _leaves(comp):
        if leaf.key in leaves:
            raise ASIClibError(f"cuts: two composed registers share the key {leaf.key}")
        leaves[leaf.key] = leaf
    names = emit_lean.state_names(flat)
    out, used = [], set()
    items = [(v.name, v.cell, "reg", v.width) for v in flat.states] + \
            [(m.name, m.cell, "mem", m.width) for m in flat.memories]
    for name, cell, kind, width in items:
        key = _norm(cell)
        leaf = leaves.get(key)
        if leaf is None or leaf.kind != kind or leaf.width != width:
            raise ASIClibError(f"cuts: flat {kind} {name} (cell {cell}) has no counterpart in the "
                               f"composed model" + (f" (found {leaf.kind} of width {leaf.width})" if leaf else ""))
        used.add(key)
        out.append(Match(name, emit_lean.field_path(names, name, str), leaf))
    # composed registers with no flat counterpart are dead logic that the flat
    # netlist's `opt_clean` removed (an unconnected cut output); `abs` drops them
    return out


def check_io(flat: Model, comp: Model) -> None:
    """The composed model reuses the flat `Input`/`Output`: they must agree field for field."""
    fi = [(s.name, s.width) for s in flat.inputs]
    ci = [(s.name, s.width) for s in comp.inputs]
    fo = [(s.name, s.width) for s, _ in flat.outputs]
    co = [(s.name, s.width) for s, _ in comp.outputs]
    if fi != ci:
        raise ASIClibError(f"cuts: inputs differ between the flat and composed models: {fi} vs {ci}")
    if fo != co:
        raise ASIClibError(f"cuts: outputs differ between the flat and composed models: {fo} vs {co}")


def elaborate_both(design: Design, workdir=None) -> tuple[Netlist, Netlist]:
    """The flat netlist (cuts ignored) and the netlist with the cuts kept."""
    if not design.cuts:
        raise ASIClibError("the design declares no cuts ([cuts] modules)")
    flat = elaborate(replace(design, cuts=[]), workdir)
    comp = elaborate(design, workdir)
    return flat, comp


def build_both(design: Design, name: str | None = None, workdir=None) -> tuple[Model, Model]:
    flat_net, comp_net = elaborate_both(design, workdir)
    flat = build(flat_net, design, name)
    comp = build(comp_net, design, flat.name)
    tops = {m.top for m in comp.submodels()}
    missing = [c for c in design.cuts
               if not any(t == c or t.startswith(f"$paramod\\{c}\\") for t in tops)]
    if missing:
        raise ASIClibError(f"cuts {missing}: no instance of these modules below {design.top}")
    check_io(flat, comp)
    return flat, comp


def _split(paths: list[str]) -> list[tuple[str, list[str]]] | None:
    """Field paths grouped by part (`part0.x`), or None when the structure is not split."""
    if not paths or "." not in paths[0]:
        return None
    parts: dict[str, list[str]] = {}
    for p in paths:
        part, rest = p.split(".", 1)
        parts.setdefault(part, []).append(rest)
    return sorted(parts.items(), key=lambda kv: int(kv[0][4:]))


def _ext_lemma(name: str, ty: str, fields: list[str]) -> list[str]:
    """`name x y h1 ... hn : x = y`. Proved by `mk.injEq` over free variables, so
    relating `x` to `mk x.f1 ... x.fn` is structure eta, not unfolding (an
    `@[ext]` attribute instead costs a `cases`/`subst` per field)."""
    if not fields:
        return [f"theorem {name} (x y : {ty}) : x = y := by cases x; cases y; rfl", ""]
    hyps = " ".join(f"(h{k} : x.{f} = y.{f})" for k, f in enumerate(fields))
    xs = " ".join(f"x.{f}" for f in fields)
    ys = " ".join(f"y.{f}" for f in fields)
    body = "h0" if len(fields) == 1 else "⟨" + ", ".join(f"h{k}" for k in range(len(fields))) + "⟩"
    return [f"theorem {name} (x y : {ty}) {hyps} : x = y :=",
            f"  ({ty}.mk.injEq {xs} {ys}).mpr {body}", ""]


def _ext_lemmas(local: str, ty: str, paths: list[str]) -> list[str]:
    groups = _split(paths)
    if groups is None:
        return _ext_lemma(f"{local}_ext", ty, paths)
    lines = []
    for part, fields in groups:
        lines += _ext_lemma(f"{local}_{part}_ext", f"{ty}Part{part[4:]}", fields)
    return lines + _ext_lemma(f"{local}_ext", ty, [part for part, _ in groups])


def _ext_term(local: str, paths: list[str], lhs: str, rhs: str, leaf_proof) -> str:
    """A proof of `lhs = rhs` from one proof per field, through `_ext_lemmas`."""
    groups = _split(paths)
    if groups is None:
        return f"{local}_ext ({lhs}) ({rhs}) " + " ".join(leaf_proof(p) for p in paths)
    subs = []
    for part, fields in groups:
        subs.append(f"({local}_{part}_ext ({lhs}).{part} ({rhs}).{part} "
                    + " ".join(leaf_proof(f"{part}.{f}") for f in fields) + ")")
    return f"{local}_ext ({lhs}) ({rhs}) " + " ".join(subs)


def _lemma_name(kind: str, path: str) -> str:
    return f"{kind}_{path.replace('.', '_')}"


def emit_equiv(flat: Model, fns: str, comp: Model, cns: str, fdefs: list[str], cdefs: list[str],
               imports: tuple[str, ...], ns: str) -> str:
    matches = match_state(flat, comp)
    out_paths = [emit_lean.field_path([s.name for s, _ in flat.outputs], s.name, str) for s, _ in flat.outputs]
    unfold = ", ".join(["abs"] + cdefs + fdefs)  # for `model_reduce`
    lines = [f"/-",
             f"  Generated by asiclib from `{flat.top}`: the composed model (cuts "
             f"{sorted({m.top for m in comp.submodels()})}) equals the flat one. Do not edit.",
             f"-/"]
    lines += [f"import {m}" for m in imports] + ["import ASIClib.Equiv", ""]
    lines += ["set_option autoImplicit false", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
              "set_option linter.all false", "", f"namespace {ns}", "", "open ASIClib", ""]
    lines += _ext_lemmas("State", f"{fns}.State", [m.path for m in matches])
    lines += _ext_lemmas("Output", f"{fns}.Output", out_paths)
    lines.append("/-- The flat state of a composed state: each register at its place in the hierarchy. -/")
    lines.append(f"def abs (s : {cns}.State) : {fns}.State :=")
    lines.append(emit_lean._record([(m.field, m.leaf.expr) for m in matches], f"{fns}.State"))
    lines.append("")
    tac = f"model_reduce [{unfold}]"
    for m in matches:
        name = _lemma_name("next", m.path)
        closer = "cone_eq" if m.leaf.kind == "reg" else "first | with_reducible rfl | (congr 1 <;> cone_eq)"
        lines += [f"theorem {name} (s : {cns}.State) (i : {fns}.Input) :",
                  f"    (abs ({cns}.next s i)).{m.path} = ({fns}.next (abs s) i).{m.path} := by",
                  f"  {tac}", f"  {closer}", ""]
    for p in out_paths:
        name = _lemma_name("out", p)
        lines += [f"theorem {name} (s : {cns}.State) (i : {fns}.Input) :",
                  f"    ({cns}.out s i).{p} = ({fns}.out (abs s) i).{p} := by",
                  f"  {tac}", "  cone_eq", ""]
    X, Y = f"{cns}.next s i", f"{fns}.next (abs s) i"
    state_term = _ext_term("State", [m.path for m in matches], f"abs ({X})", Y,
                           lambda p: f"({_lemma_name('next', p)} s i)")
    out_term = _ext_term("Output", out_paths, f"{cns}.out s i", f"{fns}.out (abs s) i",
                         lambda p: f"({_lemma_name('out', p)} s i)")
    lines += [f"theorem next_eq (s : {cns}.State) (i : {fns}.Input) : abs ({X}) = {Y} :=",
              f"  {state_term}", "",
              f"theorem out_eq (s : {cns}.State) (i : {fns}.Input) : {cns}.out s i = {fns}.out (abs s) i :=",
              f"  {out_term}", "",
              f"theorem init_eq : abs {cns}.init = {fns}.init := rfl", "",
              "/-- **The composed model equals the flat model**: equal outputs under every stimulus. -/",
              f"theorem composed_eq_flat : BoundedRefines {cns}.machine {cns}.init {fns}.machine {fns}.init noPrem :=",
              f"  BoundedRefines.ofFns abs next_eq out_eq init_eq", "",
              f"theorem flat_eq_composed : BoundedRefines {fns}.machine {fns}.init {cns}.machine {cns}.init noPrem :=",
              f"  composed_eq_flat.symm", "",
              f"end {ns}", ""]
    return "\n".join(lines)


@dataclass
class Generated:
    flat: Model
    comp: Model
    flat_text: str
    comp_text: str
    eq_text: str


def generate(flat: Model, comp: Model, fns: str, manifest_name: str = "",
             fmod: str | None = None, cmod: str | None = None) -> Generated:
    """The three Lean modules. With `fmod`/`cmod` (the flat and composed module
    names) the composed and equivalence files import their predecessors;
    without, they are meant to be concatenated by `bundle`."""
    cns, ens = f"{fns}.Cut", f"{fns}.CutEq"
    ftext, fdefs = emit_lean.emit_full(flat, fns, manifest_name)
    ctext, cdefs = emit_lean.emit_full(comp, cns, manifest_name, io_alias=fns,
                                       imports=(fmod,) if fmod else ())
    etext = emit_equiv(flat, fns, comp, cns, fdefs, cdefs,
                       tuple(m for m in (fmod, cmod) if m), ens)
    return Generated(flat, comp, ftext, ctext, etext)


def bundle(g: Generated) -> str:
    """One self-contained Lean file: flat model, composed model, equivalence."""
    imports, bodies = [], []
    for text in (g.flat_text, g.comp_text, g.eq_text):
        body = []
        for line in text.splitlines():
            if line.startswith("import "):
                if line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        bodies.append("\n".join(body))
    return "\n".join(imports) + "\n" + "\n".join(bodies) + "\n"


@dataclass
class ProofResult:
    ok: bool
    registers: int
    outputs: int
    seconds: float
    log: str

    def render(self) -> str:
        head = (f"composed_eq_flat: {'PROVED' if self.ok else 'FAILED'} "
                f"({self.registers} registers and memories, {self.outputs} outputs, {self.seconds:.1f} s)")
        return head if self.ok else head + "\n" + self.log[-4000:]


def prove(design: Design, workdir=None, name: str | None = None) -> ProofResult:
    """Generate the flat and composed models and check `composed_eq_flat` with Lean."""
    flat, comp = build_both(design, name, workdir)
    g = generate(flat, comp, f"CutCheck.{flat.name}")
    return check_bundle(g, workdir)


def check_bundle(g: Generated, workdir=None) -> ProofResult:
    from asiclib import tools
    from asiclib.difftest import REPO
    lake = tools.require("lake")
    with tempfile.TemporaryDirectory(prefix="asiclib-cuts-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        src = work / "CutCheck.lean"
        src.write_text(bundle(g), encoding="utf-8")
        t0 = time.monotonic()
        result = tools.run([lake, "env", "lean", src], REPO, timeout=3600)
        dt = time.monotonic() - t0
    ok = result.returncode == 0 and "error" not in result.stdout
    return ProofResult(ok, len(match_state(g.flat, g.comp)), len(g.flat.outputs), dt, result.stdout)
