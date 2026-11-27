import ASIClib.Machine

/-!
# Sound bounded protocol checks on any machine

A `ProtocolSpec` is a finite parameter space (the bytes of a protocol, phases,
rates, ...), an input stimulus for each parameter, a horizon `N`, and a Bool
predicate on the first `N` output samples. `ProtocolSpec.check` runs the
machine once per parameter and evaluates both the predicate and a per-cycle
premise checker `prem`.

`protocol_sound` says a passing check implies, for every parameter, the
predicate on the true output trace and the premise on every cycle below the
horizon. It is proved by unfolding the checker: no evaluation, no
`native_decide`. The one per-protocol obligation is the computation
`spec.check M init prem = true`, which an instance discharges by `decide` or
`native_decide`.

This is how a directed test becomes a theorem: the test's data becomes the
parameter, and the theorem covers every value of it.

Adapted from Metronome's `E2E/Protocol.lean`, made generic over the machine.
-/

set_option autoImplicit false

namespace ASIClib

open Machine

variable {S I O : Type}

/-- A single-pass run returning the output samples and the premise results of
`k` cycles from `s`, reading the stimulus at the absolute cycle `j`. -/
def pass (M : Machine S I O) (prem : S → I → Bool) (stim : Nat → I) :
    Nat → Nat → S → List O × List Bool
  | 0, _, _ => ([], [])
  | k + 1, j, s =>
      let r := pass M prem stim k (j + 1) (M.step s (stim j))
      (M.out s (stim j) :: r.1, prem s (stim j) :: r.2)

/-- `List.range (k+1)` under a map, in cons form with `m + 1`. -/
theorem list_range_succ_map {β : Type} (f : Nat → β) (k : Nat) :
    (List.range (k + 1)).map f = f 0 :: (List.range k).map (fun m => f (m + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- **The horizon splits** into the first `P` samples and the rest. -/
theorem range_map_split {β : Type} (f : Nat → β) (P N : Nat) (hPN : P ≤ N) :
    (List.range N).map f
      = (List.range P).map f ++ (List.range (N - P)).map (fun m => f (P + m)) := by
  have h : List.range N = List.range (P + (N - P)) := by rw [Nat.add_sub_of_le hPN]
  rw [h, List.range_add, List.map_append, List.map_map]
  rfl

/-- The samples of `pass` are the outputs of the trace. -/
theorem pass_fst (M : Machine S I O) (prem : S → I → Bool) (stim : Nat → I) :
    ∀ (k j : Nat) (s : S),
      (pass M prem stim k j s).1 = (List.range k).map (M.outAt (stimFrom stim j) s)
  | 0, _, _ => rfl
  | k + 1, j, s => by
    simp only [pass]
    rw [pass_fst M prem stim k (j + 1) (M.step s (stim j)), list_range_succ_map]
    simp only [outAt, stateAt_shift, stimFrom_succ_apply]
    rfl

/-- The premise results of `pass` are `prem` on the trace. -/
theorem pass_snd (M : Machine S I O) (prem : S → I → Bool) (stim : Nat → I) :
    ∀ (k j : Nat) (s : S),
      (pass M prem stim k j s).2
        = (List.range k).map (fun m =>
            prem (M.stateAt (stimFrom stim j) s m) (stimFrom stim j m))
  | 0, _, _ => rfl
  | k + 1, j, s => by
    simp only [pass]
    rw [pass_snd M prem stim k (j + 1) (M.step s (stim j)), list_range_succ_map]
    simp only [stateAt_shift, stimFrom_succ_apply]
    rfl

/-- A protocol under check. -/
structure ProtocolSpec (α I O : Type) where
  /-- The finite parameter space (e.g. all 256 bytes). -/
  params : List α
  /-- The input stimulus of one parameter: cycle → inputs driven that cycle. -/
  stim : α → Nat → I
  /-- The horizon: cycles observed by the check. -/
  N : Nat
  /-- The output predicate, on the first `N` output samples (index = cycle). -/
  okL : α → List O → Bool

namespace ProtocolSpec

variable {α : Type}

/-- The first `N` output samples of `M` from `init` under parameter `a`. -/
def trace (spec : ProtocolSpec α I O) (M : Machine S I O) (init : S) (a : α) : List O :=
  (List.range spec.N).map (M.outAt (spec.stim a) init)

/-- Run every parameter from `init`, checking `okL` on the outputs and `prem`
on every cycle. -/
def check (spec : ProtocolSpec α I O) (M : Machine S I O) (init : S)
    (prem : S → I → Bool) : Bool :=
  spec.params.all fun a =>
    let r := pass M prem (spec.stim a) spec.N 0 init
    spec.okL a r.1 && r.2.all id

theorem check_eq (spec : ProtocolSpec α I O) (M : Machine S I O) (init : S)
    (prem : S → I → Bool) :
    spec.check M init prem
      = spec.params.all (fun a =>
          spec.okL a (pass M prem (spec.stim a) spec.N 0 init).1
            && (pass M prem (spec.stim a) spec.N 0 init).2.all id) := rfl

end ProtocolSpec

/-- **Soundness of a protocol check.** If `check` passes, then for every
parameter the predicate holds on the machine's output trace and the premise
checker holds on every cycle below the horizon. -/
theorem protocol_sound {α : Type} (spec : ProtocolSpec α I O) (M : Machine S I O) (init : S)
    (prem : S → I → Bool) (hcheck : spec.check M init prem = true) :
    ∀ a ∈ spec.params,
      spec.okL a (spec.trace M init a) = true ∧
        ∀ n, n < spec.N → prem (M.stateAt (spec.stim a) init n) (spec.stim a n) = true := by
  rw [ProtocolSpec.check_eq] at hcheck
  intro a ha
  obtain ⟨hok, hprem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcheck a ha)
  rw [pass_fst, stimFrom_zero] at hok
  rw [pass_snd, stimFrom_zero] at hprem
  refine ⟨hok, fun n hn => ?_⟩
  exact List.all_eq_true.mp hprem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

/-- **Soundness, in Prop form**, for a premise checker known sound for `P`. -/
theorem protocol_sound_prop {α : Type} (spec : ProtocolSpec α I O) (M : Machine S I O) (init : S)
    (prem : S → I → Bool) (P : S → I → Prop) (hsound : ∀ s i, prem s i = true → P s i)
    (hcheck : spec.check M init prem = true) :
    ∀ a ∈ spec.params,
      spec.okL a (spec.trace M init a) = true ∧
        ∀ n, n < spec.N → P (M.stateAt (spec.stim a) init n) (spec.stim a n) := by
  intro a ha
  obtain ⟨hok, hb⟩ := protocol_sound spec M init prem hcheck a ha
  exact ⟨hok, fun n hn => hsound _ _ (hb n hn)⟩

end ASIClib
