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

end ASIClib

/-- Close an invariant obligation after `model_reduce`. An invariant relates
values through the logic, so `$pmux` is unrolled too (one `if` per select bit;
`Nat.fold` over a literal width), where an equivalence proof keeps it an atom. -/
macro "inv_decide" : tactic =>
  `(tactic| ((try cells_simp); (try simp only [ASIClib.Cells.pmux, Nat.fold_succ, Nat.fold_zero, cells_bv]); bv_decide))
