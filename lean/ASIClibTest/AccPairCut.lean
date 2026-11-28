import ASIClib
import ASIClibTest.Gen.AccPairCutEq

/-!
# Cuts: a check on the composed model, a theorem about the flat one

`Gen.AccPair.Cut` is the model of `examples/acc_pair` built from its cut
module `acc` (two instances, each its own `Acc.next`/`Acc.out`);
`Gen.AccPair` is the flat netlist. `Gen.AccPair.CutEq.flat_eq_composed`
(proved register by register by `bv_decide`) carries a scenario checked on
the composed model over to the flat one.
-/

set_option autoImplicit false

namespace ASIClibTest.AccPairCut

open ASIClib

def reset : Gen.AccPair.Input := ⟨0#1, 0#1, 0#8⟩
def hold : Gen.AccPair.Input := ⟨1#1, 0#1, 0#8⟩

/-- Reset, load `b` into `u0` (sel = 1), then two cycles with `u0` disabled:
`q0` must read `b` on the last cycle. -/
def sc : Scenario (Fin 256) Gen.AccPair.Input Gen.AccPair.Output where
  params := List.finRange 256
  pre := [reset]
  body b := [⟨1#1, 1#1, BitVec.ofNat 8 b.val⟩]
  idle := hold
  N := 4
  okL b outs := outs.getLast?.map (·.q0) == some (BitVec.ofNat 8 b.val)

/-- Checked on the composed model, stated about the flat one. -/
theorem flat_loads : ∀ b ∈ sc.params, sc.okL b (sc.trace Gen.AccPair.machine Gen.AccPair.init b) = true :=
  sc.refined Gen.AccPair.machine Gen.AccPair.init Gen.AccPair.Cut.machine Gen.AccPair.Cut.init noPrem
    Gen.AccPair.CutEq.flat_eq_composed (by native_decide)

end ASIClibTest.AccPairCut
