/-!
# Synchronous machines and their traces

Every design ASIClib handles, and every reference it is compared against, is a
`Machine S I O`: a state type `S`, an input type `I` (one sample of the input
pins per clock cycle), an output type `O`, a next-state function `step` and an
output function `out`. Outputs are Mealy (`out` may read the current input);
a Moore machine simply ignores it.

`stateAt stim init n` is the state sampled during cycle `n`, after `n` clock
edges from `init`, with input `stim k` applied on cycle `k`. `outAt` is the
output during cycle `n`.

Adapted from Metronome's `Transition.lean` and the trace lemmas of
`E2E/Protocol.lean` / `E2E/Fast.lean`, made generic over the machine.
-/

set_option autoImplicit false

namespace ASIClib

/-- A single-clock synchronous machine with Mealy outputs. -/
structure Machine (S I O : Type) where
  /-- The state after one clock edge with input `i` applied. -/
  step : S → I → S
  /-- The outputs during a cycle, from the state and that cycle's input. -/
  out : S → I → O

namespace Machine

variable {S I O : Type}

/-- A Moore machine: outputs depend on the state only. -/
def moore (step : S → I → S) (out : S → O) : Machine S I O := ⟨step, fun s _ => out s⟩

/-- The state during cycle `n`: `n` edges from `init`, input `stim k` on cycle `k`. -/
def stateAt (M : Machine S I O) (stim : Nat → I) (init : S) : Nat → S
  | 0 => init
  | n + 1 => M.step (M.stateAt stim init n) (stim n)

/-- The outputs during cycle `n`. -/
def outAt (M : Machine S I O) (stim : Nat → I) (init : S) (n : Nat) : O :=
  M.out (M.stateAt stim init n) (stim n)

/-- The stimulus from cycle `j` on. -/
def stimFrom (stim : Nat → I) (j : Nat) : Nat → I := fun i => stim (j + i)

theorem stateAt_zero (M : Machine S I O) (stim : Nat → I) (init : S) :
    M.stateAt stim init 0 = init := rfl

theorem stateAt_succ (M : Machine S I O) (stim : Nat → I) (init : S) (n : Nat) :
    M.stateAt stim init (n + 1) = M.step (M.stateAt stim init n) (stim n) := rfl

theorem stimFrom_apply (stim : Nat → I) (j i : Nat) : stimFrom stim j i = stim (j + i) := rfl

theorem stimFrom_zero (stim : Nat → I) : stimFrom stim 0 = stim :=
  funext fun i => congrArg stim (Nat.zero_add i)

theorem stimFrom_succ_apply (stim : Nat → I) (j m : Nat) :
    stimFrom stim j (m + 1) = stimFrom stim (j + 1) m :=
  congrArg stim (by omega)

/-- **Invariants.** A predicate that holds initially and is preserved by every
step holds on every cycle. -/
theorem invariant (M : Machine S I O) (stim : Nat → I) (init : S) (inv : S → Prop)
    (h0 : inv init) (hstep : ∀ s i, inv s → inv (M.step s i)) :
    ∀ n, inv (M.stateAt stim init n)
  | 0 => h0
  | n + 1 => hstep _ _ (invariant M stim init inv h0 hstep n)

/-- Two machines whose steps agree pointwise have the same trace. -/
theorem stateAt_congr_step {M N : Machine S I O} (h : ∀ s i, M.step s i = N.step s i)
    (stim : Nat → I) (init : S) : ∀ n, M.stateAt stim init n = N.stateAt stim init n
  | 0 => rfl
  | n + 1 => by rw [stateAt_succ, stateAt_succ, stateAt_congr_step h stim init n, h]

/-- **Causality.** The state during cycle `n` depends only on the inputs before `n`. -/
theorem stateAt_congr (M : Machine S I O) (stim₁ stim₂ : Nat → I) (init : S) :
    ∀ n, (∀ i, i < n → stim₁ i = stim₂ i) → M.stateAt stim₁ init n = M.stateAt stim₂ init n
  | 0, _ => rfl
  | n + 1, h => by
    rw [stateAt_succ, stateAt_succ,
      stateAt_congr M stim₁ stim₂ init n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

/-- One step shifts the stimulus. -/
theorem stateAt_shift (M : Machine S I O) (stim : Nat → I) (j : Nat) (s : S) :
    ∀ m, M.stateAt (stimFrom stim j) s (m + 1)
      = M.stateAt (stimFrom stim (j + 1)) (M.step s (stim j)) m
  | 0 => by
    show M.step s (stimFrom stim j 0) = M.step s (stim j)
    rfl
  | m + 1 => by
    rw [stateAt_succ, stateAt_shift M stim j s m, stateAt_succ, stimFrom_succ_apply]

/-- **The trace splits at `P`.** -/
theorem stateAt_add (M : Machine S I O) (stim : Nat → I) (init : S) (P : Nat) :
    ∀ m, M.stateAt stim init (P + m) = M.stateAt (stimFrom stim P) (M.stateAt stim init P) m
  | 0 => rfl
  | m + 1 => by
    rw [show P + (m + 1) = P + m + 1 from rfl, stateAt_succ, stateAt_succ,
      stateAt_add M stim init P m]
    rfl

/-- The state recursion used by the executable checkers: `k` steps from `s`,
reading the stimulus at the absolute cycle `j`. -/
def runTo (M : Machine S I O) (stim : Nat → I) : Nat → Nat → S → S
  | 0, _, s => s
  | k + 1, j, s => M.runTo stim k (j + 1) (M.step s (stim j))

theorem runTo_eq (M : Machine S I O) (stim : Nat → I) :
    ∀ (k j : Nat) (s : S), M.runTo stim k j s = M.stateAt (stimFrom stim j) s k
  | 0, _, _ => rfl
  | k + 1, j, s => by
    rw [runTo, runTo_eq M stim k (j + 1), stateAt_shift]

end Machine

end ASIClib
