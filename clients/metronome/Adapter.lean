import ASIClib
import Metronome.E2E.Chip
import Metronome.E2E.Scenario

/-!
# Metronome as an ASIClib client (adapter sketch, compiled against a copy)

The cut model and the machine spec as ASIClib `System`s, Metronome's
`chip_pins_upto` as an ASIClib `BoundedRefines`, and Metronome's
`Scenario.chip_of` recovered as an instance of `ASIClib.Scenario.refined`.
-/

set_option autoImplicit false

namespace Metronome.ASIClibAdapter

open Metronome

/-- The RTL-extracted cut model. -/
def cut : ASIClib.System ChipCut.State Machine.PinIn E2E.Pins := ⟨ChipCut.step, ChipCut.pinsOf⟩

/-- The executable machine spec. -/
def spec : ASIClib.System Machine.State Machine.PinIn E2E.Pins := ⟨Machine.step, Machine.pinsOut⟩

theorem cut_stateAt (pins : Nat → Machine.PinIn) (init : ChipCut.State) :
    ∀ n, ChipCut.cutStateAt pins init n = cut.toMachine.stateAt pins init n
  | 0 => rfl
  | n + 1 => by rw [ChipCut.cutStateAt_succ, cut_stateAt pins init n]; rfl

theorem spec_stateAt (pins : Nat → Machine.PinIn) (init : Machine.State) :
    ∀ n, ChipCut.machineStateAt pins init n = spec.toMachine.stateAt pins init n
  | 0 => rfl
  | n + 1 => by
    show Machine.step (ChipCut.machineStateAt pins init n) (pins n) = _
    rw [spec_stateAt pins init n]; rfl

/-- **Metronome's capstone, as an ASIClib bounded refinement.** -/
theorem refines (cont : ChipCut.Contents) (tables : ChipCut.Tables)
    (initial : ChipCut.InitialConditions cont) :
    ASIClib.BoundedRefines cut.toMachine (ChipCut.resetState cont)
      spec.toMachine (E2E.startState cont) E2E.machPinPremisesB2 := by
  intro stim N hp n hn
  show ChipCut.pinsOf (cut.toMachine.stateAt stim _ n) = Machine.pinsOut (spec.toMachine.stateAt stim _ n)
  rw [← cut_stateAt, ← spec_stateAt]
  exact E2E.chip_pins_upto stim cont tables initial N (fun k hk =>
    E2E.machPinPremisesB2_sound _ _ _ (by
      have := hp k hk
      rw [← spec_stateAt, ← spec_stateAt] at this
      exact this) rfl) n hn

/-- A Metronome scenario as a generic one. -/
def toGeneric {α : Type} (sc : E2E.Scenario α) : ASIClib.Scenario α Machine.PinIn E2E.Pins :=
  ⟨sc.params, sc.pre, sc.body, sc.idle, sc.N, sc.okL⟩

/-- **Metronome's `Scenario.chip_of`, recovered from ASIClib.** The generic check
is definitionally the Metronome one; the conclusion is on the cut's own pins. -/
theorem scenario_chip_of {α : Type} (sc : E2E.Scenario α) (cont : ChipCut.Contents)
    (tables : ChipCut.Tables) (initial : ChipCut.InitialConditions cont)
    (h : (toGeneric sc).check spec.toMachine (E2E.startState cont) E2E.machPinPremisesB2 = true) :
    ∀ a ∈ sc.params, sc.okL a (sc.chipTrace a cont) = true := by
  intro a ha
  have := (toGeneric sc).refined cut.toMachine (ChipCut.resetState cont) spec.toMachine
    (E2E.startState cont) E2E.machPinPremisesB2 (refines cont tables initial) h a ha
  have htr : sc.chipTrace a cont = (toGeneric sc).trace cut.toMachine (ChipCut.resetState cont) a := by
    refine List.map_congr_left (fun n _ => ?_)
    show ChipCut.pinsOf _ = ChipCut.pinsOf _
    rw [cut_stateAt]
    rfl
  rw [htr]
  exact this

theorem passL_same (prem2 : Machine.State → Machine.PinIn → Machine.State → Bool) :
    ∀ (w : List Machine.PinIn) (s : Machine.State),
      ASIClib.passL spec.toMachine prem2 w s = E2E.passL prem2 w s
  | [], _ => rfl
  | p :: ps, s => by
    simp only [ASIClib.passL, E2E.passL, passL_same prem2 ps]
    rfl

/-- The generic checker is the Metronome checker (so existing `native_decide`
certificates carry over unchanged). -/
theorem check_same {α : Type} (sc : E2E.Scenario α) (init : Machine.State) :
    (toGeneric sc).check spec.toMachine init E2E.machPinPremisesB2 = sc.check init E2E.machPinPremisesB2 := by
  simp only [ASIClib.Scenario.check, E2E.Scenario.check, passL_same]
  rfl

end Metronome.ASIClibAdapter
