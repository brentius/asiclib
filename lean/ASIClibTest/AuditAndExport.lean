import ASIClib
import ASIClibTest.Gen.RrArbiterInv
import ASIClibTest.Gen.UartTxNetlistEq
import ASIClibTest.UartGen

set_option autoImplicit false

namespace ASIClibTest.AuditAndExport

open ASIClib

#asiclib_audit Gen.RrArbiter.Inv.always :
  ∀ (stim : Nat → Gen.RrArbiter.Input) (n : Nat),
    Gen.RrArbiter.prop (Gen.RrArbiter.machine.stateAt stim Gen.RrArbiter.init n) (stim n) = true

#asiclib_audit UartGen.tx_frames :
  ∀ b ∈ UartGen.sc.params,
    UartGen.sc.okL b (UartGen.sc.trace Gen.UartTx.machine Gen.UartTx.init b) = true

#asiclib_audit_in Gen.UartTx.NetlistEq.rtl_eq_netlist_from Gen.UartTx

#asiclib_audit_pure Machine.invariant :
  ∀ {S I O : Type} (M : Machine S I O) (stim : Nat → I) (init : S) (inv : S → Prop),
    inv init → (∀ s i, inv s → inv (M.step s i)) → ∀ n, inv (M.stateAt stim init n)

#asiclib_audit_in_pure Machine.invariant ASIClib.Machine

end ASIClibTest.AuditAndExport
