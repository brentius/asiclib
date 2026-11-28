import ASIClib.Machine

/-!
# Refinement as an optional plug-in

Every end-to-end theorem in ASIClib can be stated directly about the model the
checker runs (typically the model generated from the RTL), with no reference
at all. Refinement is only needed when a *different* model should do the
running: a fast compiled or hand-written reference standing in for a slow
bit-level one, or a cut-by-cut model standing in for the flat netlist.

`BoundedRefines C ic A ia prem2` is the one interface between the two: under
any stimulus, if the reference-side premise checker `prem2` holds on every
reference cycle below `N`, the implementation's outputs equal the reference's
on every cycle up to `N`. It is the shape of Metronome's `chip_pins_upto`.
`prem2 s i s'` receives the next state `s' = A.step s i` so the checker never
recomputes it.

`Simulation` is the usual way to obtain one: a relation preserved by every
step whose premise holds, under which the outputs agree.
-/

set_option autoImplicit false

namespace ASIClib

variable {SC SA I O : Type}

/-- The trivial premise checker. -/
def noPrem {S I : Type} : S → I → S → Bool := fun _ _ _ => true

/-- The premise checker `prem2` holds on every cycle below `N` of `A`'s trace. -/
def PremUpTo (A : Machine SA I O) (ia : SA) (prem2 : SA → I → SA → Bool)
    (stim : Nat → I) (N : Nat) : Prop :=
  ∀ n, n < N → prem2 (A.stateAt stim ia n) (stim n) (A.stateAt stim ia (n + 1)) = true

/-- **Bounded output refinement** of implementation `C` (from `ic`) by
reference `A` (from `ia`) under the reference-side premise checker `prem2`. -/
def BoundedRefines (C : Machine SC I O) (ic : SC) (A : Machine SA I O) (ia : SA)
    (prem2 : SA → I → SA → Bool) : Prop :=
  ∀ (stim : Nat → I) (N : Nat), PremUpTo A ia prem2 stim N →
    ∀ n, n ≤ N → C.outAt stim ic n = A.outAt stim ia n

/-- A step simulation: `R` relates the start states, is preserved by every step
whose premise holds, and makes the outputs agree. -/
structure Simulation (C : Machine SC I O) (A : Machine SA I O)
    (prem2 : SA → I → SA → Bool) (R : SC → SA → Prop) : Prop where
  step : ∀ c a i, R c a → prem2 a i (A.step a i) = true → R (C.step c i) (A.step a i)
  out : ∀ c a i, R c a → C.out c i = A.out a i

/-- A simulation relates the two traces up to the premise horizon. -/
theorem Simulation.trace {C : Machine SC I O} {A : Machine SA I O}
    {prem2 : SA → I → SA → Bool} {R : SC → SA → Prop} (h : Simulation C A prem2 R)
    {ic : SC} {ia : SA} (h0 : R ic ia) (stim : Nat → I) (N : Nat)
    (hp : PremUpTo A ia prem2 stim N) :
    ∀ n, n ≤ N → R (C.stateAt stim ic n) (A.stateAt stim ia n)
  | 0, _ => h0
  | n + 1, hn => h.step _ _ _ (Simulation.trace h h0 stim N hp n (by omega)) (hp n (by omega))

/-- **A simulation gives a bounded refinement.** -/
theorem Simulation.bounded {C : Machine SC I O} {A : Machine SA I O}
    {prem2 : SA → I → SA → Bool} {R : SC → SA → Prop} (h : Simulation C A prem2 R)
    {ic : SC} {ia : SA} (h0 : R ic ia) : BoundedRefines C ic A ia prem2 :=
  fun stim N hp n hn => h.out _ _ _ (h.trace h0 stim N hp n hn)

/-- A state map that commutes with the step and preserves the outputs is a
simulation (under the trivial premise). -/
theorem Simulation.ofMap {C : Machine SC I O} {A : Machine SA I O} (f : SC → SA)
    (hstep : ∀ c i, f (C.step c i) = A.step (f c) i) (hout : ∀ c i, C.out c i = A.out (f c) i) :
    Simulation C A noPrem (fun c a => f c = a) where
  step c a i h _ := by subst h; exact hstep c i
  out c a i h := by subst h; exact hout c i

/-- **Exact refinement by a state map**, e.g. a composed model and its flat netlist. -/
theorem BoundedRefines.ofMap {C : Machine SC I O} {A : Machine SA I O} (f : SC → SA)
    (hstep : ∀ c i, f (C.step c i) = A.step (f c) i) (hout : ∀ c i, C.out c i = A.out (f c) i)
    {ic : SC} {ia : SA} (h0 : f ic = ia) : BoundedRefines C ic A ia noPrem :=
  (Simulation.ofMap f hstep hout).bounded h0

/-- `ofMap` for machines given by their step and output functions. Generated
proofs use this form: their lemmas are about `next`/`out` directly, and
matching `Machine.step machine` against `next` could make the elaborator
unfold a whole generated model. -/
theorem BoundedRefines.ofFns {stepC : SC → I → SC} {outC : SC → I → O}
    {stepA : SA → I → SA} {outA : SA → I → O} (f : SC → SA)
    (hstep : ∀ c i, f (stepC c i) = stepA (f c) i) (hout : ∀ c i, outC c i = outA (f c) i)
    {ic : SC} {ia : SA} (h0 : f ic = ia) : BoundedRefines ⟨stepC, outC⟩ ic ⟨stepA, outA⟩ ia noPrem :=
  BoundedRefines.ofMap (C := ⟨stepC, outC⟩) (A := ⟨stepA, outA⟩) f hstep hout h0

/-- With the trivial premise, a bounded refinement is trace equivalence. -/
theorem BoundedRefines.equiv {C : Machine SC I O} {ic : SC} {A : Machine SA I O} {ia : SA}
    (h : BoundedRefines C ic A ia noPrem) (stim : Nat → I) (n : Nat) :
    C.outAt stim ic n = A.outAt stim ia n :=
  h stim n (fun _ _ => rfl) n (Nat.le_refl n)

/-- With the trivial premise, refinement is symmetric. -/
theorem BoundedRefines.symm {C : Machine SC I O} {ic : SC} {A : Machine SA I O} {ia : SA}
    (h : BoundedRefines C ic A ia noPrem) : BoundedRefines A ia C ic noPrem :=
  fun stim _ _ n _ => (h.equiv stim n).symm

/-- Every machine refines itself. -/
theorem BoundedRefines.refl (M : Machine SA I O) (s : SA) (prem2 : SA → I → SA → Bool) :
    BoundedRefines M s M s prem2 :=
  fun _ _ _ _ _ => rfl

end ASIClib
