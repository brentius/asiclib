import ASIClib
import ASIClibTest.Gen.UartTx

/-!
# The UART scenario on the *generated* model

`Gen.UartTx` is emitted by `asiclib gen examples/uart_tx/design.toml` from the
Verilog in `examples/uart_tx/rtl`. The theorem is the same test-turned-theorem
as the hand-written toy, now about the model of the RTL itself.
-/

set_option autoImplicit false

namespace ASIClibTest.UartGen

open ASIClib Gen.UartTx

def reset : Input := ⟨0#1, 0#1, 0#8⟩
def idle : Input := ⟨1#1, 0#1, 0#8⟩

/-- Reset for one cycle, idle for two, then send byte `b`. -/
def sc : Scenario (Fin 256) Input Output where
  params := List.finRange 256
  pre := [reset] ++ Stim.hold 2 idle
  body b := [⟨1#1, 1#1, BitVec.ofNat 8 b.val⟩]
  idle := idle
  N := 52
  okL b := Expect.asyncFrame (fun o => o.tx.toNat) 1 0 8 (Expect.uartLevels 8 b.val)
    [List.replicate 10 4]

/-- **Every byte**, on the model generated from the RTL. -/
theorem tx_frames : ∀ b ∈ sc.params, sc.okL b (sc.trace machine init b) = true :=
  sc.holds machine init (by native_decide)

/-- And a wrong frame is rejected. -/
example : ({ sc with okL := fun b => sc.okL (b + 1) } : Scenario (Fin 256) Input Output).check
    machine init = false := by native_decide

end ASIClibTest.UartGen
