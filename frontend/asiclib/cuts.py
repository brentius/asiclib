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
    if design.clock_relations:
        raise ASIClibError("clock ratios ([clock] related) are not supported with cuts yet")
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


def _own_defs(defs: list[str], ns: str) -> list[str]:
    """The definitions directly in `ns` (not in a cut's sub-namespace)."""
    return [d for d in defs if d.startswith(ns + ".") and "." not in d[len(ns) + 1:]]


def _step_lemmas(comp: Model, cns: str, fns: str, cdefs: list[str]) -> list[str]:
    """`(next s i).u = Sub.next s.u (u_input s i)` per instance: the parent
    steps each instance with the cut's own step (for `Machine.contract`)."""
    names = emit_lean.state_names(comp)
    unfold = ", ".join(_own_defs(cdefs, cns))
    lines = []
    for x in comp.instances:
        path = emit_lean.field_path(names, x.name, str)
        lines += [f"theorem {x.name}_step (s : {cns}.State) (i : {fns}.Input) :",
                  f"    ({cns}.next s i).{path} = {cns}.{x.model.name}.next s.{path} ({cns}.{x.name}_input s i) := by",
                  f"  model_reduce [{unfold}]", "  rfl", ""]
    return lines


# Above this many registers, prove them `GROUP` at a time (see `emit_map_equiv`).
GROUP_ABOVE = 400
GROUP = 64


def _lemma_name(kind: str, path: str) -> str:
    return f"{kind}_{path.replace('.', '_')}"


def emit_equiv(flat: Model, fns: str, comp: Model, cns: str, fdefs: list[str], cdefs: list[str],
               imports: tuple[str, ...], ns: str) -> str:
    """`composed_eq_flat`: `abs` maps a composed state to the flat one."""
    matches = [(m.field, m.path, m.leaf.expr, m.leaf.kind) for m in match_state(flat, comp)]
    title = (f"the composed model (cuts {sorted({m.top for m in comp.submodels()})}) equals the flat one")
    return emit_map_equiv(flat, fns, comp, cns, matches, fdefs, cdefs, imports, ns, title,
                          ("composed_eq_flat", "flat_eq_composed"),
                          "The flat state of a composed state: each register at its place in the hierarchy.",
                          "**The composed model equals the flat model**: equal outputs under every stimulus.",
                          extra=_step_lemmas(comp, cns, fns, cdefs))


def emit_map_equiv(tgt: Model, tns: str, src: Model, sns: str, matches: list[tuple[str, str, str, str]],
                   tdefs: list[str], sdefs: list[str], imports: tuple[str, ...], ns: str, title: str,
                   names: tuple[str, str], abs_doc: str, main_doc: str, init_ok: bool = True,
                   extra: list[str] = (), ons: str | None = None,
                   prelude: list[str] = (), unfold_extra: tuple[str, ...] = (),
                   inv: str | None = None, inv_doc: str = "") -> str:
    """Equivalence of `src` (the implementation side, namespace `sns`) and `tgt`
    (`tns`) through a state map `abs : src.State → tgt.State`.

    `matches` lists, per target state field, `(field, path, expr, kind)`:
    `expr` is the value as an expression of the source state `s`, and `kind` is
    "reg" or "mem"; an expression that calls a definition (a netlist flop
    holding a function of the source state) passes that definition's name in
    `unfold_extra`, and its text in `prelude`. The two models share `Input` and
    `Output`. The proof is one lemma per target field and per output (each
    touching only its cone), assembled through the cheap ext lemmas. With
    `init_ok`, the main theorems start both models at their own `init`.
    Otherwise (a netlist whose flops are stored inverted powers up in a
    different state) only the `_from` form is emitted: from any source start
    state and its image.

    With `inv` (a Lean `Bool` expression of the source state), the map is only
    expected to commute on states satisfying that invariant: synthesis merged
    duplicate registers or re-encoded a state machine, so `abs` is right on
    reachable states only. The file then proves `inv_init` and `inv_step`
    (`model_reduce` and `inv_decide`, like an M4 certificate), states every step
    and output lemma under `inv s = true`, and derives the main theorem with
    `BoundedRefines.ofInv`. The invariant is the caller's: it is checked here,
    never trusted."""
    out_paths = [emit_lean.field_path([s.name for s, _ in tgt.outputs], s.name, str) for s, _ in tgt.outputs]
    unfold = ", ".join((["abs"] + (["inv"] if inv is not None else []) + sdefs + tdefs
                        + list(unfold_extra)))  # for `model_reduce`
    cns, fns = sns, tns  # the lemma text below is shared with M3
    # the invariant is an arrow, not a named binder: `model_reduce` unfolds the
    # domain of a forallE, and `intro h` then leaves a reduced hypothesis
    pre = "inv s = true → " if inv is not None else ""
    harg = " h" if inv is not None else ""
    lines = [f"/-",
             f"  Generated by asiclib from `{tgt.top}`: {title}. Do not edit.",
             f"-/"]
    lines += [f"import {m}" for m in imports] + ["import ASIClib.Equiv"]
    if inv is not None:
        lines += ["import ASIClib.Invariant"]
    lines += [""]
    lines += ["set_option autoImplicit false", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
              "set_option linter.all false", "", f"namespace {ns}", "", "open ASIClib", ""]
    lines += list(prelude)
    lines += _ext_lemmas("State", f"{tns}.State", [m[1] for m in matches])
    # `Output` belongs to whichever model defines it (the other one aliases it)
    lines += _ext_lemmas("Output", f"{ons or tns}.Output", out_paths)
    lines.append(f"/-- {abs_doc} -/")
    lines.append(f"def abs (s : {sns}.State) : {tns}.State :=")
    lines.append(emit_lean._record([(m[0], m[2]) for m in matches], f"{tns}.State"))
    lines.append("")
    if inv is not None:
        lines += [f"/-- {inv_doc or 'The reachable-state invariant (checked here, not trusted).'} -/",
                  f"def inv (s : {sns}.State) : Bool :=", f"  {inv}", ""]
        iunfold = ", ".join(["inv"] + sdefs)
        lines += [f"theorem inv_init : inv {sns}.init = true := by",
                  f"  model_reduce [{iunfold}, {sns}.init]", "  inv_decide", "",
                  f"theorem inv_step (s : {sns}.State) (i : {fns}.Input) :",
                  f"    inv s = true → inv ({sns}.next s i) = true := by",
                  f"  model_reduce [{iunfold}]", "  inv_decide", ""]
    tac = f"model_reduce [{unfold}]"
    group = GROUP if len(matches) > GROUP_ABOVE else 1
    for g0 in range(0, len(matches), group):
        grp = matches[g0:g0 + group]
        if len(grp) == 1:
            field, path, expr, kind = grp[0]
            closer = "cone_eq" if kind == "reg" else "first | with_reducible rfl | (congr 1 <;> cone_eq)"
            if inv is not None:
                closer = "first | with_reducible rfl | ((try cells_simp); bv_decide) | (congr 1 <;> cone_eq)"
            lines += [f"theorem {_lemma_name('next', path)} (s : {cns}.State) (i : {fns}.Input) :",
                      f"    {pre}(abs ({cns}.next s i)).{path} = ({fns}.next (abs s) i).{path} := by",
                      f"  {tac}"]
            if inv is not None:
                lines += ["  intro h"]
            lines += [f"  {closer}", ""]
            continue
        # one reduction for the whole group: on a large model, unfolding the two
        # steps and `abs` costs far more than any one register's cone
        gname = f"next_group{g0 // group}"
        eqs = [f"(abs ({cns}.next s i)).{p} = ({fns}.next (abs s) i).{p}" for _, p, _, _ in grp]
        chain = ("all_goals first | with_reducible rfl | ((try cells_simp); bv_decide) | "
                 "(congr 1 <;> cone_eq)" if inv is not None else
                 "all_goals first | with_reducible rfl | cone_eq | (congr 1 <;> cone_eq)")
        lines += [f"theorem {gname} (s : {cns}.State) (i : {fns}.Input) :",
                  f"    {pre}" + " ∧\n    ".join(eqs) + " := by", f"  {tac}"]
        if inv is not None:
            lines += ["  intro h"]
        lines += ["  refine ⟨" + ", ".join("?_" for _ in grp) + "⟩",
                  f"  {chain}", ""]
        for k, (_, p, _, _) in enumerate(grp):
            proj = "".join(".2" for _ in range(k)) + (".1" if k < len(grp) - 1 else "")
            term = (f"fun h => ({gname} s i h){proj}" if inv is not None
                    else f"({gname} s i){proj}")
            lines += [f"theorem {_lemma_name('next', p)} (s : {cns}.State) (i : {fns}.Input) :",
                      f"    {pre}(abs ({cns}.next s i)).{p} = ({fns}.next (abs s) i).{p} :=",
                      f"  {term}", ""]
    for p in out_paths:
        name = _lemma_name("out", p)
        closer = ("first | with_reducible rfl | ((try cells_simp); bv_decide) | (congr 1 <;> cone_eq)"
                  if inv is not None else "cone_eq")
        lines += [f"theorem {name} (s : {cns}.State) (i : {fns}.Input) :",
                  f"    {pre}({cns}.out s i).{p} = ({fns}.out (abs s) i).{p} := by",
                  f"  {tac}"]
        if inv is not None:
            lines += ["  intro h"]
        lines += [f"  {closer}", ""]
    X, Y = f"{cns}.next s i", f"{fns}.next (abs s) i"
    state_term = _ext_term("State", [m[1] for m in matches], f"abs ({X})", Y,
                           lambda p: f"({_lemma_name('next', p)} s i{harg})")
    out_term = _ext_term("Output", out_paths, f"{cns}.out s i", f"{fns}.out (abs s) i",
                         lambda p: f"({_lemma_name('out', p)} s i{harg})")
    if inv is not None:
        from_head = f"theorem {names[0]}_from (c0 : {cns}.State) (h : inv c0 = true) :"
    else:
        from_head = f"theorem {names[0]}_from (c0 : {cns}.State) :"
    if inv is not None:
        lines += [f"theorem next_eq (s : {cns}.State) (i : {fns}.Input) : "
                  f"inv s = true → abs ({X}) = {Y} :=",
                  f"  fun h => {state_term}", "",
                  f"theorem out_eq (s : {cns}.State) (i : {fns}.Input) : "
                  f"inv s = true → {cns}.out s i = {fns}.out (abs s) i :=",
                  f"  fun h => {out_term}", ""]
    else:
        lines += [f"theorem next_eq (s : {cns}.State) (i : {fns}.Input) : abs ({X}) = {Y} :=",
                  f"  {state_term}", "",
                  f"theorem out_eq (s : {cns}.State) (i : {fns}.Input) : "
                  f"{cns}.out s i = {fns}.out (abs s) i :=",
                  f"  {out_term}", ""]
    lines += list(extra) + [
              f"/-- From any start state of `{src.top}` and its image. -/",
              from_head,
              f"    BoundedRefines {cns}.machine c0 {fns}.machine (abs c0) noPrem :="]
    if inv is not None:
        lines += [f"  BoundedRefines.ofInv (stepC := {cns}.next) (outC := {cns}.out)",
                  f"    (stepA := {fns}.next) (outA := {fns}.out) abs inv rfl h inv_step next_eq out_eq", ""]
    else:
        lines += [f"  BoundedRefines.ofFns (stepC := {cns}.next) (outC := {cns}.out) (stepA := {fns}.next)",
                  f"    (outA := {fns}.out) abs next_eq out_eq rfl", ""]
    if init_ok:
        if inv is not None:
            lines += [f"theorem init_eq : abs {cns}.init = {fns}.init := rfl", "",
                      f"/-- {main_doc} -/",
                      f"theorem {names[0]} : BoundedRefines {cns}.machine {cns}.init {fns}.machine {fns}.init noPrem :=",
                      f"  init_eq ▸ {names[0]}_from {cns}.init inv_init", "",
                      f"theorem {names[1]} : BoundedRefines {fns}.machine {fns}.init {cns}.machine {cns}.init noPrem :=",
                      f"  {names[0]}.symm", ""]
        else:
            lines += [f"theorem init_eq : abs {cns}.init = {fns}.init := rfl", "",
                      f"/-- {main_doc} -/",
                      f"theorem {names[0]} : BoundedRefines {cns}.machine {cns}.init {fns}.machine {fns}.init noPrem :=",
                      f"  init_eq ▸ {names[0]}_from {cns}.init", "",
                      f"theorem {names[1]} : BoundedRefines {fns}.machine {fns}.init {cns}.machine {cns}.init noPrem :=",
                      f"  {names[0]}.symm", ""]
    lines += [f"end {ns}", ""]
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
    label: str = "composed_eq_flat"
    what: str = "registers and memories"
    notes: str = ""      # what the proof searched for (the invariant's candidates)

    def render(self) -> str:
        head = (f"{self.label}: {'PROVED' if self.ok else 'FAILED'} "
                f"({self.registers} {self.what}, {self.outputs} outputs, {self.seconds:.1f} s)")
        if self.ok:
            return head + ("\n" + self.notes if self.notes else "")
        return head + ("\n" + self.notes if self.notes else "") + "\n" + self.log[-4000:]


def prove(design: Design, workdir=None, name: str | None = None) -> ProofResult:
    """Generate the flat and composed models and check `composed_eq_flat` with Lean."""
    flat, comp = build_both(design, name, workdir)
    g = generate(flat, comp, f"CutCheck.{flat.name}")
    return check_bundle(g, workdir)


def check_bundle(g: Generated, workdir=None) -> ProofResult:
    from asiclib import tools
    lake = tools.require("lake")
    with tempfile.TemporaryDirectory(prefix="asiclib-cuts-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        src = work / "CutCheck.lean"
        src.write_text(bundle(g), encoding="utf-8")
        t0 = time.monotonic()
        result = tools.run([lake, "env", "lean", src], tools.lean_root(), timeout=3600)
        dt = time.monotonic() - t0
    ok = result.returncode == 0 and "error" not in result.stdout
    return ProofResult(ok, len(match_state(g.flat, g.comp)), len(g.flat.outputs), dt, result.stdout)


# ---------------------------------------------------------------------------
# Contracts between cuts (M4)


@dataclass
class CutCert:
    sub: Model
    result: "object"      # invariant.ProveResult
    cert: str | None      # the certificate, in the composed model's namespace


def contracts(flat: Model, comp: Model, fns: str, workdir=None, timeout: float = 600,
              cmod: str | None = None, eqmod: str | None = None) -> tuple[list[CutCert], str]:
    """Prove each cut's own assertions once (under its own assumptions), and
    state, per instance, the guarantee the parent gets from it."""
    from asiclib import invariant
    cns = f"{fns}.Cut"
    _, cdefs = emit_lean.emit_full(comp, cns)
    certs: list[CutCert] = []
    for sub in comp.submodels():
        if not sub.asserts():
            continue
        if sub.instances:
            certs.append(CutCert(sub, None, None))  # nested cuts: prove the inner ones
            continue
        work = Path(workdir) / sub.name if workdir else None
        res = invariant.prove(sub, work, timeout)
        cert = None
        if res.ok:
            sns = f"{cns}.{sub.name}"
            sdefs = [d[len(sns) + 1:] for d in cdefs if d.startswith(sns + ".")]
            cert = invariant.emit_cert(sub, sns, invariant.to_lean(sub, res.invariant),
                                       [f"{sns}.{d}" for d in sdefs], res.engine,
                                       (cmod,) if cmod else ())
        certs.append(CutCert(sub, res, cert))
    proved = {c.sub.name for c in certs if c.cert}
    names = emit_lean.state_names(comp)
    lines = ["/-", f"  Generated by asiclib from `{comp.top}`: contracts between cuts. Do not edit.", "-/"]
    lines += [f"import {m}" for m in ((eqmod,) if eqmod else ())] + ["import ASIClib.Invariant", ""]
    lines += ["set_option autoImplicit false", "set_option maxHeartbeats 0", "",
              f"namespace {fns}.CutContracts", "", "open ASIClib", ""]
    for x in comp.instances:
        if x.model.name not in proved:
            continue
        S = f"{cns}.{x.model.name}"
        path = emit_lean.field_path(names, x.name, str)
        st = f"({cns}.machine.stateAt stim {cns}.init n)"
        at = f"({st}.{path}) ({cns}.{x.name}_input {st} (stim n))"
        if x.model.assumes():
            lines += [f"/-- Instance `{x.origin}` keeps the assertions of `{x.model.top}` while the parent "
                      f"meets its assumptions. -/",
                      f"theorem {x.name}_guarantee (stim : Nat → {fns}.Input)",
                      f"    (ha : ∀ n, {S}.assm {at} = true) (n : Nat) :",
                      f"    {S}.prop {at} = true :=",
                      f"  Machine.contract (step := {cns}.next) (out := {cns}.out) (init := {cns}.init)\n"
                      f"    (fun s => s.{path}) {cns}.{x.name}_input {S}.next "
                      f"{fns}.CutEq.{x.name}_step {S}.Inv.inv {S}.assm {S}.prop {S}.Inv.inv_init "
                      f"{S}.Inv.inv_step {S}.Inv.inv_prop stim ha n", ""]
        else:
            lines += [f"/-- Instance `{x.origin}` keeps the assertions of `{x.model.top}`. -/",
                      f"theorem {x.name}_guarantee (stim : Nat → {fns}.Input) (n : Nat) :",
                      f"    {S}.prop {at} = true :=",
                      f"  Machine.contract (step := {cns}.next) (out := {cns}.out) (init := {cns}.init)\n"
                      f"    (fun s => s.{path}) {cns}.{x.name}_input {S}.next "
                      f"{fns}.CutEq.{x.name}_step {S}.Inv.inv (fun _ _ => true) {S}.prop {S}.Inv.inv_init "
                      f"(fun s i _ h => {S}.Inv.inv_step s i h) (fun s i _ h => {S}.Inv.inv_prop s i h) "
                      f"stim (fun _ => rfl) n", ""]
    lines += [f"end {fns}.CutContracts", ""]
    return certs, "\n".join(lines)


def check_contracts(design: Design, workdir=None, timeout: float = 600) -> tuple[list[CutCert], ProofResult]:
    """Prove every cut's certificate and check the contracts in one Lean bundle."""
    flat, comp = build_both(design, None, workdir)
    fns = f"CutCheck.{flat.name}"
    g = generate(flat, comp, fns)
    certs, ctext = contracts(flat, comp, fns, workdir, timeout)
    extra = "\n".join(c.cert for c in certs if c.cert) + "\n" + ctext
    g2 = Generated(g.flat, g.comp, g.flat_text, g.comp_text, g.eq_text + "\n" + extra)
    return certs, check_bundle(g2, workdir)
