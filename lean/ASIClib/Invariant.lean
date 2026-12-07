import ASIClib.Machine
import ASIClib.Equiv

/-!
# Invariant certificates

A safety property `prop s i` of a machine (its embedded assertions, say) holds
on every cycle once an inductive invariant is known: it holds initially, every
step preserves it, and it implies the property. An untrusted model checker
(IC3/PDR) finds the invariant; the three obligations are then plain
bit-vector statements about the generated model, which `inv_decide` (cone
reduction, `cells_simp`, `bv_decide`) re-proves.
-/

set_option autoImplicit false

namespace ASIClib

/-- **Invariant certificate.** Stated for a machine given by its functions, as
generated proofs are (see `BoundedRefines.ofFns`). -/
theorem Machine.always_of_inv {S I O : Type} {step : S → I → S} {out : S → I → O} {init : S}
    (inv : S → Bool) (prop : S → I → Bool) (h0 : inv init = true)
    (hs : ∀ s i, inv s = true → inv (step s i) = true)
    (hp : ∀ s i, inv s = true → prop s i = true) (stim : Nat → I) (n : Nat) :
    prop ((⟨step, out⟩ : Machine S I O).stateAt stim init n) (stim n) = true :=
  hp _ _ (Machine.invariant ⟨step, out⟩ stim init (fun s => inv s = true) h0
    (fun s i h => hs s i h) n)

/-- **Invariant certificate under assumptions**: `assm` (the design's
`assume`s, or a cut's input contract) must hold on every cycle of the run. -/
theorem Machine.always_of_inv_under {S I O : Type} {step : S → I → S} {out : S → I → O} {init : S}
    (inv : S → Bool) (assm prop : S → I → Bool) (h0 : inv init = true)
    (hs : ∀ s i, assm s i = true → inv s = true → inv (step s i) = true)
    (hp : ∀ s i, assm s i = true → inv s = true → prop s i = true) (stim : Nat → I)
    (ha : ∀ n, assm ((⟨step, out⟩ : Machine S I O).stateAt stim init n) (stim n) = true) (n : Nat) :
    prop ((⟨step, out⟩ : Machine S I O).stateAt stim init n) (stim n) = true := by
  have hinv : ∀ k, inv ((⟨step, out⟩ : Machine S I O).stateAt stim init k) = true := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact hs _ _ (ha k) ih
  exact hp _ _ (ha n) (hinv n)

/-- **A state map along a trace**, when it commutes with the step only on states
that satisfy an inductive invariant. Synthesis can merge duplicate registers or
re-encode a state machine, so `f` may fail on unreachable states (see M5
"netlists whose state is not RTL bits"). -/
theorem Machine.stateAt_map_of_inv {SC SA I O : Type} {stepC : SC → I → SC} {outC : SC → I → O}
    {stepA : SA → I → SA} {outA : SA → I → O} (f : SC → SA) (inv : SC → Bool)
    {c0 : SC} {a0 : SA} (h0 : f c0 = a0) (hinv0 : inv c0 = true)
    (hs : ∀ c i, inv c = true → inv (stepC c i) = true)
    (hstep : ∀ c i, inv c = true → f (stepC c i) = stepA (f c) i) (stim : Nat → I) :
    ∀ n, f ((⟨stepC, outC⟩ : Machine SC I O).stateAt stim c0 n)
      = (⟨stepA, outA⟩ : Machine SA I O).stateAt stim a0 n := by
  have hAll : ∀ k, inv ((⟨stepC, outC⟩ : Machine SC I O).stateAt stim c0 k) = true :=
    Machine.invariant _ stim c0 (fun s => inv s = true) hinv0 (fun s i h => hs s i h)
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    show f (stepC _ _) = stepA _ _
    rw [hstep _ _ (hAll n), ih]

/-- **Refinement through a reachable-state invariant.** `f` maps the
implementation's states to the reference's, but only commutes with the step and
preserves the outputs on states satisfying `inv` (`inv` holds at the start and is
inductive). This is `BoundedRefines.ofFns` with the all-states hypothesis
replaced by `inv s = true`; with `inv := fun _ => true` it is that theorem. -/
theorem BoundedRefines.ofInv {SC SA I O : Type} {stepC : SC → I → SC} {outC : SC → I → O}
    {stepA : SA → I → SA} {outA : SA → I → O} (f : SC → SA) (inv : SC → Bool)
    {c0 : SC} {a0 : SA} (h0 : f c0 = a0) (hinv0 : inv c0 = true)
    (hs : ∀ c i, inv c = true → inv (stepC c i) = true)
    (hstep : ∀ c i, inv c = true → f (stepC c i) = stepA (f c) i)
    (hout : ∀ c i, inv c = true → outC c i = outA (f c) i) :
    BoundedRefines ⟨stepC, outC⟩ c0 ⟨stepA, outA⟩ a0 noPrem := by
  intro stim N _ n _
  have hAll : ∀ k, inv ((⟨stepC, outC⟩ : Machine SC I O).stateAt stim c0 k) = true :=
    Machine.invariant _ stim c0 (fun s => inv s = true) hinv0 (fun s i h => hs s i h)
  show outC _ _ = outA _ _
  rw [← Machine.stateAt_map_of_inv f inv h0 hinv0 hs hstep stim n]
  exact hout _ _ (hAll n)

/-- **A contract between cuts.** A cut whose own certificate proves its
assertions `propS` under its assumptions `assmS` (on its inputs) keeps them
inside a parent, provided the parent always drives the cut so that `assmS`
holds. `proj` reads the instance's state from the parent's and `inp` the
instance's inputs; `hproj` (generated, by `rfl`) says the parent steps the
instance with the cut's own step. -/
theorem Machine.contract {S I O Ss Is : Type} {step : S → I → S} {out : S → I → O} {init : S}
    (proj : S → Ss) (inp : S → I → Is) (stepS : Ss → Is → Ss)
    (hproj : ∀ s i, proj (step s i) = stepS (proj s) (inp s i))
    (invS : Ss → Bool) (assmS propS : Ss → Is → Bool) (h0 : invS (proj init) = true)
    (hs : ∀ s i, assmS s i = true → invS s = true → invS (stepS s i) = true)
    (hp : ∀ s i, assmS s i = true → invS s = true → propS s i = true) (stim : Nat → I)
    (ha : ∀ n, assmS (proj ((⟨step, out⟩ : Machine S I O).stateAt stim init n))
      (inp ((⟨step, out⟩ : Machine S I O).stateAt stim init n) (stim n)) = true) (n : Nat) :
    propS (proj ((⟨step, out⟩ : Machine S I O).stateAt stim init n))
      (inp ((⟨step, out⟩ : Machine S I O).stateAt stim init n) (stim n)) = true := by
  have hinv : ∀ k, invS (proj ((⟨step, out⟩ : Machine S I O).stateAt stim init k)) = true := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      show invS (proj (step _ _)) = true
      rw [hproj]; exact hs _ _ (ha k) ih
  exact hp _ _ (ha n) (hinv n)

/-- **Transfer through a state map**, e.g. from the flat model to a composed one:
a property of the flat states holds of the images of the composed states. -/
theorem Machine.stateAt_map {SC SA I O : Type} {stepC : SC → I → SC} {outC : SC → I → O}
    {stepA : SA → I → SA} {outA : SA → I → O} (f : SC → SA)
    (hstep : ∀ c i, f (stepC c i) = stepA (f c) i) (stim : Nat → I) (c0 : SC) :
    ∀ n, f ((⟨stepC, outC⟩ : Machine SC I O).stateAt stim c0 n)
      = (⟨stepA, outA⟩ : Machine SA I O).stateAt stim (f c0) n
  | 0 => rfl
  | n + 1 => by
    show f (stepC _ _) = stepA _ _
    rw [hstep, Machine.stateAt_map f hstep stim c0 n]

/-- The left conjunct of an invariant `a && b` (a filtered invariant hypothesis
keeps only the conjuncts a goal needs). -/
theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1

/-- The right conjunct of an invariant `a && b`. -/
theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2

end ASIClib

/-- Close an invariant obligation after `model_reduce`. An invariant relates
values through the logic, so `$pmux` is unrolled too (one `if` per select bit;
`Nat.fold` over a literal width), where an equivalence proof keeps it an atom. -/
macro "inv_decide" : tactic =>
  `(tactic| ((try cells_simp); (try simp only [ASIClib.Cells.pmux, Nat.fold_succ, Nat.fold_zero, cells_bv, Nat.reduceLeDiff]); first | cone_norm_close | bv_decide))
