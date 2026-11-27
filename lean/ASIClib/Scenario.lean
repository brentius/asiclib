import ASIClib.Protocol
import ASIClib.Refine

/-!
# Scenarios: a directed test becomes a theorem over all its data

A `Scenario` is data only:

* `params`: the finite parameter space (bytes, clock rates, phases, ...);
* `pre`: the input waveform shared by every parameter (reset, setup), as a list;
* `body a`: the waveform of parameter `a` that follows it;
* `idle`: what the inputs hold after the body;
* `N`: the horizon in cycles; `okL a`: a Bool predicate on the first `N` output
  samples (see `ASIClib.Expect`).

The stimulus is `(pre ++ body a).getD n idle`, an ordinary definition, so the
final statement is transparent. `Scenario.check` runs the prefix once and
then every parameter's tail, walking the waveform lists (no indexing, so no
quadratic cost), optionally with a per-cycle premise checker.

`Scenario.sound` turns one passing `check` into the theorem **about the machine
the check ran**, for every parameter. Run it on the model generated from the
RTL and the result is a statement about the RTL with no spec in sight:

    theorem tx_frames : ∀ b ∈ sc.params, sc.okL b (sc.trace Gen.machine Gen.init b) = true :=
      sc.holds Gen.machine Gen.init (by native_decide)

`Scenario.refined` transfers the same check from a fast reference model to an
implementation through a `BoundedRefines` hypothesis.

Adapted from Metronome's `E2E/Scenario.lean` (with the `Fast.lean` factoring
folded into a direct proof), made generic over the machine.
-/

set_option autoImplicit false

namespace ASIClib

open Machine

variable {S I O : Type}

/-! ## 1. A list-driven pass -/

/-- Run `M` over the waveform `w` from `s`: output samples, next-state premise
bits, end state. -/
def passL (M : Machine S I O) (prem2 : S → I → S → Bool) : List I → S → List O × List Bool × S
  | [], s => ([], [], s)
  | p :: ps, s =>
      let s' := M.step s p
      let r := passL M prem2 ps s'
      (M.out s p :: r.1, prem2 s p s' :: r.2.1, r.2.2)

/-- The output during cycle `P + m` is the output `m` cycles after the state at `P`. -/
theorem outAt_add (M : Machine S I O) (stim : Nat → I) (init : S) (P m : Nat) :
    M.outAt stim init (P + m) = M.outAt (stimFrom stim P) (M.stateAt stim init P) m := by
  simp only [outAt, stateAt_add M stim init P m]
  rfl

/-- **`passL` is the trace** of any indexed stimulus that agrees with the list
from cycle `j` on. -/
theorem passL_spec (M : Machine S I O) (prem2 : S → I → S → Bool) (f : Nat → I) (d : I) :
    ∀ (w : List I) (j : Nat) (s : S), (∀ i, i < w.length → f (j + i) = w.getD i d) →
      passL M prem2 w s
        = ((List.range w.length).map (M.outAt (stimFrom f j) s),
           (List.range w.length).map (fun m =>
              prem2 (M.stateAt (stimFrom f j) s m) (stimFrom f j m)
                (M.stateAt (stimFrom f j) s (m + 1))),
           M.stateAt (stimFrom f j) s w.length)
  | [], _, _, _ => rfl
  | p :: ps, j, s, h => by
    have h0 : f j = p := by simpa using h 0 (by simp)
    have hs : ∀ i, i < ps.length → f (j + 1 + i) = ps.getD i d := fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    have ih := passL_spec M prem2 f d ps (j + 1) (M.step s p) hs
    rw [← h0] at ih ⊢
    simp only [passL, ih, List.length_cons, list_range_succ_map, outAt, stateAt_shift,
      stimFrom_succ_apply]
    rfl

/-! ## 2. Scenarios -/

/-- A test scenario: data only (see the module docstring). -/
structure Scenario (α I O : Type) where
  /-- The finite parameter space. -/
  params : List α
  /-- The waveform shared by every parameter (reset, setup). -/
  pre : List I
  /-- The waveform of one parameter, after `pre`. -/
  body : α → List I
  /-- The inputs after the body, to the horizon. -/
  idle : I
  /-- The horizon in cycles. -/
  N : Nat
  /-- The Bool predicate on the first `N` output samples (index = cycle). -/
  okL : α → List O → Bool

namespace Scenario

variable {α : Type} (sc : Scenario α I O)

/-- The stimulus of parameter `a`: the shared prefix, the body, then `idle`. -/
def stim (a : α) (n : Nat) : I := (sc.pre ++ sc.body a).getD n sc.idle

/-- The waveform a parameter's tail runs over: the body padded with `idle` and
cut to the rest of the horizon. -/
def tail (a : α) : List I := ((sc.body a) ++ List.replicate sc.N sc.idle).take (sc.N - sc.pre.length)

/-- The first `N` output samples of `M` from `init` under parameter `a`. -/
def trace (M : Machine S I O) (init : S) (a : α) : List O :=
  (List.range sc.N).map (M.outAt (sc.stim a) init)

/-- **The checker.** The prefix once from `init`, then every parameter's tail
from the prefix's end state; the predicate on the `N` samples and the premise
checker on every cycle. Also checks that the prefix fits the horizon. -/
def check (M : Machine S I O) (init : S) (prem2 : S → I → S → Bool := noPrem) : Bool :=
  let r0 := passL M prem2 sc.pre init
  Nat.ble sc.pre.length sc.N &&
    sc.params.all fun a =>
      let r := passL M prem2 (sc.tail a) r0.2.2
      sc.okL a (r0.1 ++ r.1) && (r0.2.1 ++ r.2.1).all id

/-- The scenario as an indexed `ProtocolSpec`. -/
def toSpec : ProtocolSpec α I O where
  params := sc.params
  stim := sc.stim
  N := sc.N
  okL := sc.okL

/-! ### List lemmas -/

theorem getD_append_replicate (l : List I) (m i : Nat) (d : I) :
    (l ++ List.replicate m d).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
      List.getElem?_eq_none (show l.length ≤ i by omega)]
    split <;> rfl

theorem tail_length (a : α) (hP : sc.pre.length ≤ sc.N) :
    (sc.tail a).length = sc.N - sc.pre.length := by
  simp only [tail, List.length_take, List.length_append, List.length_replicate]
  omega

theorem stim_pre (a : α) (n : Nat) (hn : n < sc.pre.length) :
    sc.stim a n = sc.pre.getD n sc.idle := by
  simp only [stim, List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

theorem stim_tail (a : α) (i : Nat) (hi : i < sc.N - sc.pre.length) :
    sc.stim a (sc.pre.length + i) = (sc.tail a).getD i sc.idle := by
  have h1 : sc.stim a (sc.pre.length + i) = (sc.body a).getD i sc.idle := by
    simp only [stim, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have h2 : (sc.tail a).getD i sc.idle
      = ((sc.body a) ++ List.replicate sc.N sc.idle).getD i sc.idle := by
    simp only [tail, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true]
  rw [h1, h2, getD_append_replicate]

/-! ## 3. Soundness, on the machine the check ran -/

/-- **Soundness of a scenario check.** If `check` passes, then for every
parameter the predicate holds on `M`'s output trace and the premise checker
holds on every cycle below the horizon. -/
theorem sound (M : Machine S I O) (init : S) (prem2 : S → I → S → Bool)
    (h : sc.check M init prem2 = true) :
    ∀ a ∈ sc.params, sc.okL a (sc.trace M init a) = true ∧ PremUpTo M init prem2 (sc.stim a) sc.N := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hP, hall⟩ := h
  have hP : sc.pre.length ≤ sc.N := Nat.le_of_ble_eq_true hP
  intro a ha
  obtain ⟨hok, hprem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall a ha)
  have h0 := passL_spec M prem2 (sc.stim a) sc.idle sc.pre 0 init
    (fun i hi => by rw [Nat.zero_add]; exact sc.stim_pre a i hi)
  rw [stimFrom_zero] at h0
  have hT := passL_spec M prem2 (sc.stim a) sc.idle (sc.tail a) sc.pre.length
    (M.stateAt (sc.stim a) init sc.pre.length)
    (fun i hi => sc.stim_tail a i (by rw [sc.tail_length a hP] at hi; exact hi))
  rw [sc.tail_length a hP] at hT
  rw [h0] at hok hprem
  dsimp only at hok hprem
  rw [hT] at hok hprem
  dsimp only at hok hprem
  refine ⟨?_, ?_⟩
  · have htr : sc.trace M init a
        = (List.range sc.pre.length).map (M.outAt (sc.stim a) init)
          ++ (List.range (sc.N - sc.pre.length)).map
              (M.outAt (stimFrom (sc.stim a) sc.pre.length)
                (M.stateAt (sc.stim a) init sc.pre.length)) := by
      rw [trace, range_map_split _ sc.pre.length sc.N hP]
      congr 1
      exact List.map_congr_left (fun m _ => outAt_add M _ init _ m)
    rw [htr]
    exact hok
  · let g : Nat → Bool := fun n =>
      prem2 (M.stateAt (sc.stim a) init n) (sc.stim a n) (M.stateAt (sc.stim a) init (n + 1))
    have hg : (List.range sc.N).map g
        = (List.range sc.pre.length).map g
          ++ (List.range (sc.N - sc.pre.length)).map (fun m =>
              prem2 (M.stateAt (stimFrom (sc.stim a) sc.pre.length)
                  (M.stateAt (sc.stim a) init sc.pre.length) m)
                (stimFrom (sc.stim a) sc.pre.length m)
                (M.stateAt (stimFrom (sc.stim a) sc.pre.length)
                  (M.stateAt (sc.stim a) init sc.pre.length) (m + 1))) := by
      rw [range_map_split g sc.pre.length sc.N hP]
      congr 1
      refine List.map_congr_left (fun m _ => ?_)
      simp only [g, ← stateAt_add, stimFrom_apply]
      rfl
    rw [← hg] at hprem
    intro n hn
    exact List.all_eq_true.mp hprem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

/-- **A scenario with no premises holds on the machine it ran.** The instance
proof is `sc.holds M init (by native_decide)`. -/
theorem holds (M : Machine S I O) (init : S) (h : sc.check M init = true) :
    ∀ a ∈ sc.params, sc.okL a (sc.trace M init a) = true :=
  fun a ha => (sc.sound M init noPrem h a ha).1

/-- **Transfer through a refinement.** A check that passes on the reference
`A` (with the premise checker of the refinement) proves the predicate on the
implementation `C`'s outputs. -/
theorem refined {SC : Type} (C : Machine SC I O) (ic : SC) (A : Machine S I O) (ia : S)
    (prem2 : S → I → S → Bool) (href : BoundedRefines C ic A ia prem2)
    (h : sc.check A ia prem2 = true) :
    ∀ a ∈ sc.params, sc.okL a (sc.trace C ic a) = true := by
  intro a ha
  obtain ⟨hok, hp⟩ := sc.sound A ia prem2 h a ha
  have htr : sc.trace C ic a = sc.trace A ia a :=
    List.map_congr_left (fun n hn =>
      href (sc.stim a) sc.N hp n (Nat.le_of_lt (List.mem_range.mp hn)))
  rw [htr]
  exact hok

/-! ## 4. Splitting the parameter space (for parallel `native_decide` modules) -/

/-- The same scenario with other parameters. -/
def withParams (p : List α) : Scenario α I O := { sc with params := p }

/-- The check of a concatenation is the conjunction of the checks. -/
theorem check_append (M : Machine S I O) (init : S) (prem2 : S → I → S → Bool) (p q : List α) :
    (sc.withParams (p ++ q)).check M init prem2
      = ((sc.withParams p).check M init prem2 && (sc.withParams q).check M init prem2) := by
  have ht : ∀ r : List α, (sc.withParams r).tail = sc.tail := fun _ => rfl
  simp only [check, ht]
  simp only [withParams, List.all_append]
  cases Nat.ble sc.pre.length sc.N <;> simp

/-- Diagnostics (not part of any proof): for each parameter, whether `okL`
holds and the first cycle whose premise bit is false. -/
def diagnose (M : Machine S I O) (init : S) (prem2 : S → I → S → Bool := noPrem) :
    List (Bool × Option Nat) :=
  let r0 := passL M prem2 sc.pre init
  sc.params.map fun a =>
    let r := passL M prem2 (sc.tail a) r0.2.2
    (sc.okL a (r0.1 ++ r.1), (r0.2.1 ++ r.2.1).findIdx? (· == false))

end Scenario

end ASIClib
