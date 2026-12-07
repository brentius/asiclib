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

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from pathlib import Path
import re
import tempfile
import time
import uuid

from asiclib import audit, emit_lean, parallel_proof
from asiclib.config import Design
from asiclib.errors import ASIClibError
from asiclib.ir import Model, Piece, Ref, build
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
    paths = emit_lean.field_paths(emit_lean.state_names(model))
    out = []
    for v in model.states:
        out.append(Leaf(prefix + _norm(v.cell), f"{expr}.{paths[v.name]}", "reg", v.width))
    for m in model.memories:
        out.append(Leaf(prefix + _norm(m.cell), f"{expr}.{paths[m.name]}", "mem", m.width))
    for x in model.instances:
        out += _leaves(x.model, f"{expr}.{paths[x.name]}",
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
    paths = emit_lean.field_paths(emit_lean.state_names(flat))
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
        out.append(Match(name, paths[name], leaf))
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


def elaborate_both(design: Design, workdir=None, *, flat_net=None) -> tuple[Netlist, Netlist]:
    """The flat netlist (cuts ignored) and the netlist with the cuts kept. A
    caller that already has the flat netlist passes it as `flat_net`."""
    if not design.cuts:
        raise ASIClibError("the design declares no cuts ([cuts] modules)")
    if flat_net is not None:
        return flat_net, elaborate(design, Path(workdir) / "comp" if workdir else None)
    with ThreadPoolExecutor(max_workers=2) as pool:
        flat_f = pool.submit(elaborate, replace(design, cuts=[]), Path(workdir) / "flat" if workdir else None)
        comp_f = pool.submit(elaborate, design, Path(workdir) / "comp" if workdir else None)
        return flat_f.result(), comp_f.result()


def build_both(design: Design, name: str | None = None, workdir=None, *,
               flat_net=None) -> tuple[Model, Model]:
    if design.clock_relations:
        raise ASIClibError("clock ratios ([clock] related) are not supported with cuts yet")
    flat_net, comp_net = elaborate_both(design, workdir, flat_net=flat_net)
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
    paths = emit_lean.field_paths(emit_lean.state_names(comp))
    unfold = ", ".join(_own_defs(cdefs, cns))
    lines = []
    for x in comp.instances:
        path = paths[x.name]
        lines += [f"theorem {x.name}_step (s : {cns}.State) (i : {fns}.Input) :",
                  f"    ({cns}.next s i).{path} = {cns}.{x.model.name}.next s.{path} ({cns}.{x.name}_input s i) := by",
                  f"  model_reduce [{unfold}]", "  rfl", ""]
    return lines


# Above this many registers, prove them `GROUP` at a time (see `emit_map_equiv`).
GROUP_ABOVE = 400
GROUP = 64


def _lemma_name(kind: str, path: str) -> str:
    return f"{kind}_{path.replace('.', '_')}"


def filter_inv_clauses(target_regs: frozenset[str], clause_regs: list[frozenset[str]]) -> list[int]:
    """Keep the clauses connected to the cone through shared registers."""
    regs = set(target_regs)
    needed: set[int] = set()
    while True:
        before = len(regs)
        for k, support in enumerate(clause_regs):
            if k not in needed and support & regs:
                needed.add(k)
                regs.update(support)
        if len(regs) == before:
            return sorted(needed)


def _src_clause_next_regs(src: Model, regs: frozenset[str]) -> frozenset[str]:
    """Source-state reads of the next values mentioned in an invariant clause."""
    states = [v for v in src.states if v.name in regs]
    reads = {v.name for v in states if v.next is None}
    for node in src.cone([v.next for v in states if v.next is not None]):
        for arg in node.args:
            for value in arg if isinstance(arg, list) else (arg,):
                ref = value.ref if isinstance(value, Piece) else value
                if isinstance(ref, Ref) and ref.space == "s":
                    reads.add(ref.name)
    return frozenset(reads)


def _inv_clause_lemmas(src: Model, sns: str, tns: str, sdefs: list[str],
                       clauses: list[tuple[str, str, frozenset[str]]]) -> list[str]:
    curr = [expr for expr, _, _ in clauses]
    support = [regs for _, _, regs in clauses]
    state = f"(s : {sns}.State)"
    args = f"{state} (i : {tns}.Input)"
    hyp = "(h : inv s = true)"
    lines = []
    last = len(clauses) - 1
    if last:
        # Bool conjunction associates to the left. Peel one conjunct at a time.
        for k in range(last, -1, -1):
            term = "h" if k == last else f"ASIClib.bool_and_left (inv_pfx_{k + 1} s h)"
            lines += [f"private theorem inv_pfx_{k} {state} {hyp} :",
                      f"    {' && '.join(curr[:k + 1])} = true := {term}", ""]
    for k, expr in enumerate(curr):
        if k:
            term = f"ASIClib.bool_and_right (inv_pfx_{k} s h)"
        else:
            term = "inv_pfx_0 s h" if last else "h"
        lines += [f"theorem inv_proj_{k} {state} {hyp} : {expr} = true := {term}", ""]
    step = "inv_step_0 s i h"
    for k, (_, expr, regs) in enumerate(clauses):
        needed = filter_inv_clauses(_src_clause_next_regs(src, regs), support)
        lines += [f"theorem inv_step_{k} {args} {hyp} :", f"    {expr} = true := by"]
        lines += [f"  have hc_{j} := inv_proj_{j} s h" for j in needed]
        lines += ["  clear h", f"  model_reduce [{', '.join(sdefs)}]", "  inv_decide", ""]
        if k:
            step = f"(Bool.and_eq_true _ _).mpr ⟨{step}, inv_step_{k} s i h⟩"
    lines += [f"theorem inv_step {args} :", f"    inv s = true → inv ({sns}.next s i) = true :=",
              f"  fun h => {step}", ""]
    return lines


@dataclass
class _EquivParts:
    header: list[str]
    imports: tuple[str, ...]
    opening: list[str]
    base: list[str]
    steps: list[list[str]]
    outputs: list[list[str]]
    final: list[str]
    ending: list[str]
    grouped: bool = False

    def single_file(self) -> str:
        lines = self.header + [f"import {m}" for m in self.imports] + self.opening + self.base
        for item in self.steps + self.outputs:
            lines += item
        return "\n".join(lines + self.final + self.ending)

    def sharded(self, src_text: str, tgt_text: str, src_imports: tuple[str, ...],
                tgt_imports: tuple[str, ...], base_mod: str, shard_prefix: str,
                shard_count: int | None) -> tuple[str, list[tuple[str, str]], str]:
        imports = dict.fromkeys((*src_imports, *tgt_imports, *self.imports))
        base = "\n".join([*self.header, *(f"import {m}" for m in imports), "",
                          src_text, tgt_text, *self.opening, *self.base, *self.ending])
        items = self.steps + self.outputs
        count = min(max(1, parallel_proof.PROOF_WORKERS if shard_count is None else shard_count), len(items))
        shards = []
        for k in range(count):
            lines = [f"import {base_mod}", *self.opening]
            for item in items[k::count]:
                lines += item
            shards.append((f"{shard_prefix}{k}", "\n".join(lines + self.ending)))
        final = "\n".join([f"import {base_mod}", *(f"import {name}" for name, _ in shards),
                           *self.opening, *self.final, *self.ending])
        return base, shards, final


def emit_equiv(flat: Model, fns: str, comp: Model, cns: str, fdefs: list[str], cdefs: list[str],
               imports: tuple[str, ...], ns: str) -> str:
    """`composed_eq_flat`: `abs` maps a composed state to the flat one."""
    return _cut_equiv_parts(flat, fns, comp, cns, fdefs, cdefs, imports, ns).single_file()


def _cut_equiv_parts(flat: Model, fns: str, comp: Model, cns: str, fdefs: list[str], cdefs: list[str],
                     imports: tuple[str, ...], ns: str) -> _EquivParts:
    matches = [(m.field, m.path, m.leaf.expr, m.leaf.kind) for m in match_state(flat, comp)]
    title = (f"the composed model (cuts {sorted({m.top for m in comp.submodels()})}) equals the flat one")
    return _map_equiv_parts(flat, fns, comp, cns, matches, fdefs, cdefs, imports, ns, title,
                          ("composed_eq_flat", "flat_eq_composed"),
                          "The flat state of a composed state: each register at its place in the hierarchy.",
                          "**The composed model equals the flat model**: equal outputs under every stimulus.",
                          extra=_step_lemmas(comp, cns, fns, cdefs))


def emit_map_equiv(tgt: Model, tns: str, src: Model, sns: str, matches: list[tuple[str, str, str, str]],
                   tdefs: list[str], sdefs: list[str], imports: tuple[str, ...], ns: str, title: str,
                   names: tuple[str, str], abs_doc: str, main_doc: str, init_ok: bool = True,
                   extra: list[str] = (), ons: str | None = None,
                   prelude: list[str] = (), unfold_extra: tuple[str, ...] = (),
                   inv: str | None = None, inv_doc: str = "", *,
                   inv_clauses: list[tuple[str, str, frozenset[str]]] | None = None,
                   cone_inv_clauses: dict[str, list[int]] | None = None,
                   cone_reg_support: dict[str, frozenset[str]] | None = None,
                   cutpoints_prelude: list[str] = (), cutpoints_unfold: tuple[str, ...] = (),
                   cone_cutpoints: dict[str, tuple[list[str], list[str], list[str]]] | None = None) -> str:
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
    never trusted.

    With `inv_clauses`, each clause supplies its expressions on `s` and
    `next s i` and the registers it reads. Cone proofs use explicit clause
    indices when supplied, or infer them from `cone_reg_support`. Cutpoint
    entries supply theorem calls, unfoldable definitions and generalization
    terms for a cone. `cutpoints_unfold` supplies shared cutpoint definitions."""
    return _map_equiv_parts(
        tgt, tns, src, sns, matches, tdefs, sdefs, imports, ns, title, names, abs_doc, main_doc,
        init_ok, extra, ons, prelude, unfold_extra, inv, inv_doc,
        inv_clauses=inv_clauses, cone_inv_clauses=cone_inv_clauses, cone_reg_support=cone_reg_support,
        cutpoints_prelude=cutpoints_prelude, cutpoints_unfold=cutpoints_unfold,
        cone_cutpoints=cone_cutpoints).single_file()


def emit_map_equiv_sharded(src_text: str, tgt_text: str, src_imports: tuple[str, ...],
                           tgt_imports: tuple[str, ...], *args, base_mod: str = "EquivBase",
                           shard_prefix: str = "EquivShard", shard_count: int | None = None,
                           **kwargs) -> tuple[str, list[tuple[str, str]], str]:
    """Emit Base, independent cone proof modules, and the final assembly.

    After the model bodies and imports, accepts the arguments of `emit_map_equiv`.
    """
    return _map_equiv_parts(*args, **kwargs).sharded(
        src_text, tgt_text, src_imports, tgt_imports, base_mod, shard_prefix, shard_count)


def _map_equiv_parts(tgt: Model, tns: str, src: Model, sns: str, matches: list[tuple[str, str, str, str]],
                     tdefs: list[str], sdefs: list[str], imports: tuple[str, ...], ns: str, title: str,
                     names: tuple[str, str], abs_doc: str, main_doc: str, init_ok: bool = True,
                     extra: list[str] = (), ons: str | None = None,
                     prelude: list[str] = (), unfold_extra: tuple[str, ...] = (),
                     inv: str | None = None, inv_doc: str = "", *,
                     inv_clauses: list[tuple[str, str, frozenset[str]]] | None = None,
                     cone_inv_clauses: dict[str, list[int]] | None = None,
                     cone_reg_support: dict[str, frozenset[str]] | None = None,
                     cutpoints_prelude: list[str] = (), cutpoints_unfold: tuple[str, ...] = (),
                     cone_cutpoints: dict[str, tuple[list[str], list[str], list[str]]] | None = None
                     ) -> _EquivParts:
    if inv_clauses:
        inv = " &&\n    ".join(expr for expr, _, _ in inv_clauses)
    legacy_inv = inv is not None and not inv_clauses
    out_map = emit_lean.field_paths([s.name for s, _ in tgt.outputs])
    out_paths = [out_map[s.name] for s, _ in tgt.outputs]
    unfold = ", ".join((["abs"] + (["inv"] if legacy_inv else []) + sdefs + tdefs
                        + list(unfold_extra)))  # for `model_reduce`
    cns, fns = sns, tns  # the lemma text below is shared with M3
    # the invariant is an arrow, not a named binder: `model_reduce` unfolds the
    # domain of a forallE, and `intro h` then leaves a reduced hypothesis
    pre = "inv s = true → " if inv is not None else ""
    harg = " h" if inv is not None else ""
    header = ["/-", f"  Generated by asiclib from `{tgt.top}`: {title}. Do not edit.", "-/"]
    imports = (*imports, "ASIClib.Equiv")
    if inv is not None:
        imports += ("ASIClib.Invariant",)
    opening = ["", "set_option autoImplicit false", "set_option maxRecDepth 100000",
               "set_option maxHeartbeats 0", "set_option linter.all false", "",
               f"namespace {ns}", "", "open ASIClib", ""]
    lines = list(prelude)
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
                  f"  model_reduce [{iunfold}, {sns}.init]", "  inv_decide", ""]
        if inv_clauses:
            lines += _inv_clause_lemmas(src, sns, tns, sdefs, inv_clauses)
        else:
            lines += [f"theorem inv_step (s : {sns}.State) (i : {fns}.Input) :",
                      f"    inv s = true → inv ({sns}.next s i) = true := by",
                      f"  model_reduce [{iunfold}]", "  inv_decide", ""]
    base = lines + list(cutpoints_prelude)
    steps: list[list[str]] = []
    outputs: list[list[str]] = []
    tac = f"model_reduce [{unfold}]"
    args = f"(s : {cns}.State) (i : {fns}.Input)"
    clause_regs = [regs for _, _, regs in inv_clauses or ()]
    explicit = cone_inv_clauses or {}
    support = cone_reg_support or {}
    cutpoints = cone_cutpoints or {}
    legacy_closer = "first | with_reducible rfl | ((try cells_simp); bv_decide) | (congr 1 <;> cone_eq)"

    def clauses_for(key: str) -> list[int]:
        if not clause_regs:
            return []
        if key in explicit:
            return explicit[key]
        if key in support:
            return filter_inv_clauses(support[key], clause_regs)
        return list(range(len(clause_regs)))

    def local_facts(needed, cp_info) -> list[str]:
        facts = [f"have hcp_{k} := {call}" for k, call in enumerate(cp_info[0])] if cp_info else []
        if inv_clauses:
            facts += [f"have hc_{k} := inv_proj_{k} s h" for k in needed] + ["clear h"]
        return facts

    def finish(kind, needed, cp_info) -> list[str]:
        if legacy_inv:
            closer = legacy_closer
        elif kind == "mem":
            closer = "first | with_reducible rfl | (congr 1 <;> cone_eq)"
        else:
            closer = "cone_eq_inv" if needed else "cone_eq"
        if cp_info:
            calls, defs, gen_terms = cp_info
            cp_defs = ", ".join(dict.fromkeys((*cutpoints_unfold, *defs)))
            hyps_list = [f"hcp_{k}" for k in range(len(calls))]
            hyps = ", ".join(hyps_list)
            generalizing = f" generalizing [{', '.join(gen_terms)}]" if gen_terms else ""
            clear_hyps = f"clear {' '.join(hyps_list)}; " if hyps_list else ""
            return [f"first | (apply_cutpoints [{cp_defs}] [{hyps}]{generalizing}; {closer}) | ({clear_hyps}{closer})"]
        return [closer]

    def single(kind, lemma, path, eq) -> list[str]:
        key = f"{lemma}.{path}"
        needed, cp_info = clauses_for(key), cutpoints.get(key)
        facts = local_facts(needed, cp_info)
        if inv_clauses:
            proof = ["intro h", *facts, tac]
        elif legacy_inv:
            proof = [tac, "intro h", *facts]
        else:
            proof = [*facts, tac]
        proof += finish(kind, needed, cp_info)
        return [f"theorem {_lemma_name(lemma, path)} {args} :", f"    {pre}{eq} := by",
                *(f"  {line}" for line in proof), ""]

    grouped = len(matches) > GROUP_ABOVE
    group = GROUP if grouped else 1
    for g0 in range(0, len(matches), group):
        grp = matches[g0:g0 + group]
        eqs = [f"(abs ({cns}.next s i)).{p} = ({fns}.next (abs s) i).{p}" for _, p, _, _ in grp]
        if len(grp) == 1:
            _, path, _, kind = grp[0]
            steps.append(single(kind, "next", path, eqs[0]))
            continue
        # one reduction for the whole group: on a large model, unfolding the two
        # steps and `abs` costs far more than any one register's cone
        gname = f"next_group{g0 // group}"
        cones = [(kind, clauses_for(f"next.{p}"), cutpoints.get(f"next.{p}")) for _, p, _, kind in grp]
        has_local_facts = any(needed or cp_info for _, needed, cp_info in cones)
        lines = [f"theorem {gname} {args} :", f"    {pre}" + " ∧\n    ".join(eqs) + " := by"]
        if inv_clauses:
            lines += ["  intro h" if has_local_facts else "  intro _"]
        lines += [f"  {tac}"]
        if legacy_inv:
            lines += ["  intro h"]
        lines += ["  refine ⟨" + ", ".join("?_" for _ in grp) + "⟩"]
        if has_local_facts:
            for kind, needed, cp_info in cones:
                proof = local_facts(needed, cp_info) + finish(kind, needed, cp_info)
                lines += [f"  · {proof[0]}", *(f"    {line}" for line in proof[1:])]
        else:
            chain = legacy_closer if legacy_inv else "first | with_reducible rfl | cone_eq | (congr 1 <;> cone_eq)"
            lines += [f"  all_goals {chain}"]
        lines += [""]
        for k, ((_, p, _, _), eq) in enumerate(zip(grp, eqs)):
            proj = "".join(".2" for _ in range(k)) + (".1" if k < len(grp) - 1 else "")
            term = (f"fun h => ({gname} s i h){proj}" if inv is not None
                    else f"({gname} s i){proj}")
            lines += [f"theorem {_lemma_name('next', p)} {args} :", f"    {pre}{eq} :=", f"  {term}", ""]
        steps.append(lines)
    for p in out_paths:
        outputs.append(single("reg", "out", p, f"({cns}.out s i).{p} = ({fns}.out (abs s) i).{p}"))
    lines = []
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
    return _EquivParts(header, imports, opening, base, steps, outputs, lines, [f"end {ns}", ""], grouped)


@dataclass
class Generated:
    flat: Model
    comp: Model
    flat_text: str
    comp_text: str
    eq_text: str
    _parts: _EquivParts | None = field(default=None, repr=False, compare=False)

    def sharded(self, prefix: str) -> tuple[str, list[tuple[str, str]], str] | None:
        parts = self._parts
        if parts is None or not parts.grouped or not parallel_proof.should_shard(len(parts.steps)):
            return None
        # A caller may append additional proofs to the bundle.
        if self.eq_text != parts.single_file():
            return None
        src_body, src_imports = _split_lean_imports(self.flat_text)
        tgt_body, tgt_imports = _split_lean_imports(self.comp_text)
        run_id = uuid.uuid4().hex[:8]
        return parts.sharded(src_body, tgt_body, src_imports, tgt_imports,
                             f"{prefix}_{run_id}_Base", f"{prefix}_{run_id}_Shard", None)


def _split_lean_imports(text: str) -> tuple[str, tuple[str, ...]]:
    body, imports = [], []
    for line in text.splitlines():
        if line.startswith("import "):
            imports.append(line.removeprefix("import "))
        else:
            body.append(line)
    return "\n".join(body), tuple(imports)


def generate(flat: Model, comp: Model, fns: str, manifest_name: str = "",
             fmod: str | None = None, cmod: str | None = None) -> Generated:
    """The three Lean modules. With `fmod`/`cmod` (the flat and composed module
    names) the composed and equivalence files import their predecessors;
    without, they are meant to be concatenated by `bundle`."""
    cns, ens = f"{fns}.Cut", f"{fns}.CutEq"
    ftext, fdefs = emit_lean.emit_full(flat, fns, manifest_name)
    ctext, cdefs = emit_lean.emit_full(comp, cns, manifest_name, io_alias=fns,
                                       imports=(fmod,) if fmod else ())
    parts = _cut_equiv_parts(flat, fns, comp, cns, fdefs, cdefs,
                             tuple(m for m in (fmod, cmod) if m), ens)
    return Generated(flat, comp, ftext, ctext, parts.single_file(), parts)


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
    axioms: list[str] = field(default_factory=list)

    def render(self) -> str:
        head = (f"{self.label}: {'PROVED' if self.ok else 'FAILED'} "
                f"({self.registers} {self.what}, {self.outputs} outputs, {self.seconds:.1f} s)")
        if self.ok:
            return head + ("\n" + self.notes if self.notes else "")
        return head + ("\n" + self.notes if self.notes else "") + "\n" + self.log[-4000:]


def prove(design: Design, workdir=None, name: str | None = None, *, flat_net=None) -> ProofResult:
    """Generate the flat and composed models and check `composed_eq_flat` with Lean."""
    flat, comp = build_both(design, name, workdir, flat_net=flat_net)
    g = generate(flat, comp, f"CutCheck.{flat.name}")
    return check_bundle(g, workdir)


def add_audit(text: str, audit_lines: list[str]) -> str:
    """Insert `import ASIClib.Audit` with the file's imports and append audit commands."""
    if not audit_lines:
        return text
    lines = text.splitlines()
    if "import ASIClib.Audit" not in lines:
        idx = next((i for i, line in enumerate(lines) if line.startswith("import ")), 0)
        lines.insert(idx, "import ASIClib.Audit")
    return "\n".join(lines).rstrip() + "\n\n" + "\n".join(audit_lines) + "\n"


def _cut_audit_lines(g: Generated) -> tuple[list[str], list[str]]:
    m = re.search(r"^namespace\s+(\S+)\.CutEq\b", g.eq_text, re.M)
    if not m:
        return [], []
    fns = m.group(1)
    cns, ens = f"{fns}.Cut", f"{fns}.CutEq"
    checks = [
        (f"{ens}.composed_eq_flat",
         f"ASIClib.BoundedRefines {cns}.machine {cns}.init {fns}.machine {fns}.init ASIClib.noPrem"),
        (f"{ens}.flat_eq_composed",
         f"ASIClib.BoundedRefines {fns}.machine {fns}.init {cns}.machine {cns}.init ASIClib.noPrem"),
        (f"{ens}.composed_eq_flat_from",
         f"∀ (c0 : {cns}.State), ASIClib.BoundedRefines {cns}.machine c0 {fns}.machine ({ens}.abs c0) ASIClib.noPrem"),
    ]
    lines = [audit.audit_line(thm, expected_type=ty) for thm, ty in checks]
    thms = [thm for thm, _ in checks]
    cm = re.search(
        rf"^namespace\s+{re.escape(fns)}\.CutContracts\b(.*?)^end\s+{re.escape(fns)}\.CutContracts\b",
        g.eq_text,
        re.M | re.S,
    )
    if cm:
        for gm in re.finditer(r"^theorem\s+([A-Za-z0-9_]+_guarantee)\b", cm.group(1), re.M):
            gthm = f"{fns}.CutContracts.{gm.group(1)}"
            lines.append(audit.audit_line(gthm, required_ns=cns))
            thms.append(gthm)
    return lines, thms


def check_bundle(g: Generated, workdir=None) -> ProofResult:
    from asiclib import lean_worker
    audit_lines, expected_thms = _cut_audit_lines(g)
    with tempfile.TemporaryDirectory(prefix="asiclib-cuts-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        sharded = g.sharded("CutCheck")
        if sharded is not None:
            base, shards, final = sharded
            ok, dt, log = parallel_proof.run_sharded_lean(
                "CutCheck", base, shards, add_audit(final, audit_lines), work, timeout=3600)
        else:
            src = work / "CutCheck.lean"
            text = add_audit(bundle(g), audit_lines)
            src.write_text(text, encoding="utf-8")
            t0 = time.monotonic()
            ok, log = lean_worker.check(src, text, module_name="CutCheck", warning_as_error=True,
                                        timeout=3600, raise_on_timeout=True)
            dt = time.monotonic() - t0
    axioms: list[str] = []
    if ok:
        if not expected_thms:
            ok = False
            log = f"missing audit target: no CutEq namespace found in bundle\n{log}"
        else:
            ar = audit.parse_audit(log, expected_thms)
            if not ar.ok:
                ok = False
                log = f"{ar.error}\n{log}"
            axioms = ar.axioms
    return ProofResult(ok, len(match_state(g.flat, g.comp)), len(g.flat.outputs), dt, log, axioms=axioms)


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
    paths = emit_lean.field_paths(emit_lean.state_names(comp))
    lines = ["/-", f"  Generated by asiclib from `{comp.top}`: contracts between cuts. Do not edit.", "-/"]
    lines += [f"import {m}" for m in ((eqmod,) if eqmod else ())] + ["import ASIClib.Invariant", ""]
    lines += ["set_option autoImplicit false", "set_option maxHeartbeats 0", "",
              f"namespace {fns}.CutContracts", "", "open ASIClib", ""]
    for x in comp.instances:
        if x.model.name not in proved:
            continue
        S = f"{cns}.{x.model.name}"
        path = paths[x.name]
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
