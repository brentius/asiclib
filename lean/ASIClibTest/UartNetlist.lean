import ASIClib
import ASIClibTest.UartGen
import ASIClibTest.Gen.UartTxNetlistEq

/-!
# The UART scenario on the gate-level netlist

`Gen.UartTx.Netlist` is the model of `examples/uart_tx/gl/uart_tx.v`, a
netlist on `examples/lib/demo.lib` read through each cell's Liberty
`function`/`ff`. `rtl_eq_netlist_from` (one `bv_decide` per flop) carries the
all-bytes check run on the RTL model over to the netlist.

Synthesis stores `tx` inverted (its flop can only clear, and `tx` resets
to 1), so the netlist's power-on state is not `abs init`; the theorem starts
the netlist in the state corresponding to the RTL's, `abs init`.
-/

set_option autoImplicit false

namespace ASIClibTest.UartNetlist

open ASIClib Gen.UartTx ASIClibTest.UartGen

/-- **Every byte**, on the gate-level netlist. -/
theorem netlist_frames :
    ∀ b ∈ sc.params, sc.okL b (sc.trace Netlist.machine (NetlistEq.abs init) b) = true :=
  sc.refined Netlist.machine (NetlistEq.abs init) machine init noPrem
    (NetlistEq.rtl_eq_netlist_from init).symm (by native_decide)

end ASIClibTest.UartNetlist
