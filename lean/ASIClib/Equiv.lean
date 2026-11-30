import ASIClib.Cells
import ASIClib.Refine
import Std.Tactic.BVDecide
import ASIClib.CellsBVAttr
import Lean.Elab.Tactic.Basic
import Lean.Meta.Transform
import Lean.Meta.Tactic.Replace

/-!
# Equivalence proofs between generated models

Two generated models of the same design (a composed model built from cuts and
the flat netlist; later RTL and a gate-level netlist) are related by a state
map. The emitter proves, per register and per output, that the map commutes
with the step; each such goal is a pure bit-vector statement once the model
definitions and `ASIClib.Cells` are unfolded, so `bv_decide` (a SAT solver
whose LRAT certificate the kernel checks) closes it.

`model_reduce [defs]` first rewrites the goal to its cone: it unfolds the
given model definitions, `let`s and structure projections *lazily*, so a goal
about one register touches only the nodes that register depends on (a plain
`simp` would unfold the whole step for every register). Shared subterms stay
shared. The kernel re-checks the rewrite as a definitional equality.

`cells_simp` then unfolds every
`Cells` function that `bv_decide` understands, and rewrites the fast
primitives back to core `BitVec` operations. Cells it cannot reason about
(division, `$pow`, `$lut`, memories, ...) stay folded: `bv_decide` treats them
as atoms, which is enough when both sides apply them to the same arguments.
-/

namespace ASIClib.Cells

theorem isZero_eq {n : Nat} (x : BitVec n) : isZero x = (x == 0#n) := by
  simp only [isZero]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]

theorem toNat_beq_zero {n : Nat} (x : BitVec n) : (x.toNat == 0) = (x == 0#n) := isZero_eq x

theorem toNat_bne_zero {n : Nat} (x : BitVec n) : (x.toNat != 0) = (x != 0#n) := by
  rw [bne, toNat_beq_zero, bne]

end ASIClib.Cells

namespace ASIClib.Cells

theorem shiftLeft_toNat {w v : Nat} (x : BitVec w) (y : BitVec v) : x <<< y.toNat = x <<< y :=
  BitVec.shiftLeft_eq'.symm

theorem ushiftRight_toNat {w v : Nat} (x : BitVec w) (y : BitVec v) : x >>> y.toNat = x >>> y :=
  (BitVec.ushiftRight_eq' x y).symm

/-- `$shiftx` without the intermediate width `max y n`: `bv_decide` cannot
bit-blast a `setWidth` to a width that is not a numeral (a ROM lookup is a
`$shiftx` on a wide constant). -/
theorem shiftx_free (sb : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) :
    shiftx sb y a b =
      if sb && b.msb then (a.setWidth y) <<< (-b).toNat else (a >>> b.toNat).setWidth y := by
  simp only [shiftx, truncF_eq, shlF_eq, negF_eq]
  split
  · ext j hj
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getElem_shiftLeft, BitVec.getLsbD_setWidth]
    cases ha : a.getLsbD (j - (2 ^ m - b.toNat) % 2 ^ m)
    · simp
    · have := BitVec.lt_of_getLsbD ha
      have : j < max y n := by omega
      simp_all; omega
  · ext j hj
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    intro ha; have := BitVec.lt_of_getLsbD ha; omega

/-- `$shift` when the output is at least as wide as `A`: the width `max y n` is
`y` (generated widths are numerals: `cells_simp` includes the `Nat.reduceLeDiff`
simproc, so simp's default discharger proves `n ≤ y`). Like
`shiftx_free`, this keeps `bv_decide` from meeting `setWidth (max y n)`. -/
theorem shift_le {s sb : Bool} {y n m : Nat} (h : n ≤ y) (a : BitVec n) (b : BitVec m) :
    shift s sb y a b =
      if sb && b.msb then truncF y (shlF (ext s y a) (negF b).toNat)
      else truncF y (ext s y a >>> b.toNat) := by
  have e : max y n = y := Nat.max_eq_left h
  simp only [shift]
  rw [e]

/-- `$shift` when `A` is wider than the output: the width `max y n` is `n`. -/
theorem shift_ge {s sb : Bool} {y n m : Nat} (h : y ≤ n) (a : BitVec n) (b : BitVec m) :
    shift s sb y a b =
      if sb && b.msb then truncF y (shlF (ext s n a) (negF b).toNat)
      else truncF y (ext s n a >>> b.toNat) := by
  have e : max y n = n := Nat.max_eq_right h
  simp only [shift]
  rw [e]

end ASIClib.Cells

-- `$shift` is rewritten only through these (never unfolded: that leaves `max y n`)
attribute [cells_bv] ASIClib.Cells.shift_le ASIClib.Cells.shift_ge

attribute [cells_bv] ASIClib.Cells.arst
  ASIClib.Cells.mux ASIClib.Cells.bwmux ASIClib.Cells.ext
  ASIClib.Cells.ofBool ASIClib.Cells.isZero_eq ASIClib.Cells.toNat_beq_zero
  ASIClib.Cells.toNat_bne_zero
  ASIClib.Cells.not ASIClib.Cells.pos ASIClib.Cells.neg
  ASIClib.Cells.and ASIClib.Cells.or ASIClib.Cells.xor ASIClib.Cells.xnor
  ASIClib.Cells.add ASIClib.Cells.sub ASIClib.Cells.mul
  ASIClib.Cells.lt ASIClib.Cells.le ASIClib.Cells.gt ASIClib.Cells.ge
  ASIClib.Cells.eq ASIClib.Cells.ne
  ASIClib.Cells.reduceAnd ASIClib.Cells.reduceOr ASIClib.Cells.reduceBool
  ASIClib.Cells.logicNot ASIClib.Cells.logicAnd ASIClib.Cells.logicOr
  ASIClib.Cells.shl ASIClib.Cells.sshl ASIClib.Cells.shr ASIClib.Cells.sshr
  ASIClib.Cells.shiftx_free ASIClib.Cells.sshrF ASIClib.Cells.shrN
  ASIClib.Cells.ofNatF_eq ASIClib.Cells.lit_eq ASIClib.Cells.zeroF_eq ASIClib.Cells.addF_eq
  ASIClib.Cells.subF_eq ASIClib.Cells.mulF_eq ASIClib.Cells.negF_eq ASIClib.Cells.notF_eq
  ASIClib.Cells.allOnesF_eq ASIClib.Cells.truncF_eq ASIClib.Cells.sliceF_eq
  ASIClib.Cells.catF_eq ASIClib.Cells.shlF_eq ASIClib.Cells.signExtF_eq
  ASIClib.Cells.sltF_eq ASIClib.Cells.sleF_eq
  ASIClib.Cells.shiftLeft_toNat ASIClib.Cells.ushiftRight_toNat
  Bool.false_eq_true

/-- Unfold the bit-vector-friendly `Cells` and rewrite the fast primitives to core `BitVec`. -/
macro "cells_simp" : tactic => `(tactic| simp only [cells_bv, Nat.reduceLeDiff])

/-- `cells_simp`, or nothing when there is nothing to rewrite. -/
macro "cells_simp?" : tactic => `(tactic| try simp only [cells_bv, Nat.reduceLeDiff])

/-- The closer for one register or output: identical cones by `rfl` (checked
at reducible transparency, so a mismatch fails fast), otherwise `bv_decide`. -/
macro "cone_eq" : tactic => `(tactic| first
  | with_reducible rfl
  | (cells_simp; all_goals bv_decide)
  | (simp only [ASIClib.Cells.pmux, Nat.fold_succ, Nat.fold_zero, cells_bv, Nat.reduceLeDiff]; all_goals bv_decide))

namespace ASIClib.Equiv

open Lean Meta Elab Tactic

/-- Field `idx` of a constructor application, if `s` is one. -/
def ctorField? (s : Expr) (idx : Nat) : MetaM (Option Expr) := do
  let .const c _ := s.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  if s.getAppNumArgs != ci.numParams + ci.numFields then return none
  return some (s.getArg! (ci.numParams + idx))

/-- Head-reduce `e` through the definitions in `unfold`, `let`, beta and
projections of constructor applications; anything else is left as it is.
Results are memoised in `cache` (one per goal): a chunked model projects
hundreds of fields out of the same chunk application, and unfolding that
chunk's whole `let` telescope once per field is what made large goals slow. -/
partial def headModel (unfold : NameSet) (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) :
    MetaM Expr := do
  if let some r := (← cache.get)[e]? then return r
  let r ← headModel1 unfold cache e
  cache.modify (·.insert e r)
  return r
where
  headModel1 (unfold : NameSet) (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) : MetaM Expr := do
  let headModel := fun (_ : NameSet) (x : Expr) => ASIClib.Equiv.headModel unfold cache x
  match e with
  | .mdata _ b => headModel unfold b
  | .letE .. =>
    -- a whole `let` telescope at once: linear, where one `instantiate1` per `let` is quadratic
    let rec go (e : Expr) (vals : Array Expr) : Expr :=
      match e with
      | .letE _ _ v b _ => go b (vals.push (v.instantiateRev vals))
      | _ => e.instantiateRev vals
    headModel unfold (go e #[])
  | .proj _ idx s =>
    let s' ← headModel unfold s
    match ← ctorField? s' idx with
    | some f => headModel unfold f
    | none => return if s' == s then e else e.updateProj! s'
  | .const n lvls =>
    if unfold.contains n then
      let some info := (← getEnv).find? n | return e
      let some v := info.value? | return e
      return ← headModel unfold (v.instantiateLevelParams info.levelParams lvls)
    return e
  | .app .. =>
    let f := e.getAppFn
    if f.isLambda then return ← headModel unfold e.headBeta
    let .const n lvls := f | return e
    if unfold.contains n then
      let some info := (← getEnv).find? n | return e
      let some v := info.value? | return e
      return ← headModel unfold ((v.instantiateLevelParams info.levelParams lvls).beta e.getAppArgs)
    if let some pinfo ← getProjectionFnInfo? n then
      let args := e.getAppArgs
      if args.size == pinfo.numParams + 1 then
        let s' ← headModel unfold args[pinfo.numParams]!
        if let some fld ← ctorField? s' pinfo.i then
          return ← headModel unfold fld
    return e
  | _ => return e

/-- Reduce projections before visiting their children, so a projected step only
traverses the selected field's cone. Retry after visiting children in case a
reduction exposes a new redex. -/
def reduceModel (unfold : NameSet) (e : Expr) : MetaM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let reduce x := do
    let y ← headModel unfold cache x
    return if y == x then TransformStep.continue else .visit y
  transform e (pre := reduce) (post := reduce)

/-- `model_reduce [f, g, ...]`: rewrite the goal to its cone through `f, g, ...`. -/
elab "model_reduce" " [" ids:ident,* "]" : tactic => do
  let mut names : NameSet := {}
  for id in ids.getElems do
    names := names.insert (← realizeGlobalConstNoOverloadWithInfo id)
  let g ← getMainGoal
  let t ← reduceModel names (← instantiateMVars (← g.getType))
  replaceMainGoal [← g.replaceTargetDefEq t]

end ASIClib.Equiv
