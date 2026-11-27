import ASIClib

/-!
# Smoke test: a scenario over all 256 bytes, and a closed loop

`Toy.tx` is a hand-written UART transmitter (4 cycles per bit) standing in for
a model generated from RTL until the M1 frontend exists. The theorems are
about that model directly: no spec, no abstraction, no premises.
-/

set_option autoImplicit false

namespace ASIClibTest.Toy

open ASIClib

structure In where
  start : Bool
  data : BitVec 8
deriving DecidableEq, Repr

structure St where
  /-- Frame bits still to send, LSB first (start, 8 data, stop). -/
  frame : BitVec 10
  /-- Bits left in the frame (0 = idle). -/
  left : Fin 11
  /-- Cycles left in the current bit. -/
  tick : Fin 4
  /-- The registered line. -/
  line : Bool
deriving DecidableEq, Repr

def init : St := ⟨0, 0, 0, true⟩

def step (s : St) (i : In) : St :=
  if s.left.val = 0 then
    if i.start then
      let f : BitVec 10 := (1#1 ++ i.data ++ 0#1)
      ⟨f, 10, 3, f.getLsbD 0⟩
    else { s with line := true }
  else if s.tick.val = 0 then
    let f := s.frame >>> 1
    let l : Fin 11 := ⟨s.left.val - 1, by omega⟩
    if l.val = 0 then ⟨0, 0, 0, true⟩ else ⟨f, l, 3, f.getLsbD 0⟩
  else { s with tick := ⟨s.tick.val - 1, by omega⟩ }

def tx : System St In Bool := ⟨step, St.line⟩

def idle : In := ⟨false, 0⟩

/-- Send byte `b` after two idle cycles; the line must carry its 8N1 frame. -/
def sc : Scenario (Fin 256) In Bool where
  params := List.finRange 256
  pre := Stim.hold 2 idle
  body b := [⟨true, BitVec.ofNat 8 b.val⟩]
  idle := idle
  N := 50
  okL b := Expect.asyncFrame (fun l => if l then 1 else 0) 1 0 8 (Expect.uartLevels 8 b.val)
    [List.replicate 10 4]

/-- **Every byte**, on the model itself. -/
theorem tx_frames : ∀ b ∈ sc.params, sc.okL b (sc.trace tx.toMachine init b) = true :=
  sc.holds tx.toMachine init (by native_decide)

/-- A closed loop: a peer that waits for the line to go idle-high for 3 cycles
and then requests byte `b` once. -/
def waiter (b : Fin 256) : Peer (Nat × Bool) In Bool where
  init := (0, false)
  step q line :=
    if q.2 then (idle, q)
    else if q.1 ≥ 3 then (⟨true, BitVec.ofNat 8 b.val⟩, (0, true))
    else (idle, (if line then q.1 + 1 else 0, false))

def lp : Loop (Fin 256) (Nat × Bool) In Bool where
  params := List.finRange 256
  pre := Stim.hold 1 idle
  peer := waiter
  idle := idle
  N := 60
  okL b := Expect.asyncFrame (fun l => if l then 1 else 0) 1 0 10 (Expect.uartLevels 8 b.val)
    [List.replicate 10 4]

theorem tx_closed_loop : ∀ b ∈ lp.params, lp.okL b (lp.trace tx b init) = true :=
  lp.holds tx init (by native_decide)

/-- Refinement plumbing: the model refines itself, so the transfer theorem
instantiates. (A real use puts a fast reference model on the right.) -/
theorem tx_closed_loop' : ∀ b ∈ lp.params, lp.okL b (lp.trace tx b init) = true :=
  lp.refined tx init tx init noPrem (BoundedRefines.refl _ _ _) (by native_decide)

/-- A wrong predicate fails: the frame of `b + 1` is not on the line. -/
example : sc.check tx.toMachine init = true := by native_decide
example : ({ sc with okL := fun b => sc.okL (b + 1) } : Scenario (Fin 256) In Bool).check
    tx.toMachine init = false := by native_decide

end ASIClibTest.Toy
