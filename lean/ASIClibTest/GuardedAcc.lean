import ASIClib
import ASIClibTest.Gen.GuardedAccCutContracts

/-!
# Contracts between cuts

`sat_acc`'s certificate (`Gen.GuardedAcc.Cut.SatAcc.Inv`) proves its assertion
under its assumption `d < 8`, once for the module. The generated
`u0_guarantee`/`u1_guarantee` carry it into the parent under the parent's
obligation; here the obligation holds by the wiring alone (the parent
zero-extends 3-bit values), so one `bv_decide` per instance discharges it.
-/

set_option autoImplicit false

namespace ASIClibTest.GuardedAcc

open ASIClib Gen.GuardedAcc

theorem u0_assm (s : Cut.State) (i : Input) : Cut.SatAcc.assm s.u0 (Cut.u0_input s i) = true := by
  model_reduce [Cut.SatAcc.assm, Cut.u0_input]
  inv_decide

theorem u1_assm (s : Cut.State) (i : Input) : Cut.SatAcc.assm s.u1 (Cut.u1_input s i) = true := by
  model_reduce [Cut.SatAcc.assm, Cut.u1_input]
  inv_decide

/-- Both instances keep `acc ≤ 207` on every cycle, under every stimulus. -/
theorem both_bounded (stim : Nat → Input) (n : Nat) :
    Cut.SatAcc.prop ((Cut.machine.stateAt stim Cut.init n).u0)
        (Cut.u0_input (Cut.machine.stateAt stim Cut.init n) (stim n)) = true ∧
    Cut.SatAcc.prop ((Cut.machine.stateAt stim Cut.init n).u1)
        (Cut.u1_input (Cut.machine.stateAt stim Cut.init n) (stim n)) = true :=
  ⟨CutContracts.u0_guarantee stim (fun _ => u0_assm _ _) n,
   CutContracts.u1_guarantee stim (fun _ => u1_assm _ _) n⟩

end ASIClibTest.GuardedAcc
