import ASIClib
import Gen.Counter

/-!
# Specification of `counter.v`

A 4-bit counter that counts `0, 1, ..., 9, 0, ...` while `en` is high and returns
to `0` when `rst_n` is low. `specMachine` is that behaviour as a clean abstract
machine over `Nat`; `rtl_eq_spec` says the machine generated from the RTL
(`Gen.Counter.machine`) has exactly its outputs on every cycle.

The proof is a simulation: the relation `R` ties the register to the abstract
count and records `count < 10`. It is closed by the Lean kernel alone: no
`bv_decide`, no `native_decide`, no `sorry`, no new axiom.
-/

set_option autoImplicit false

namespace CounterSpec

open ASIClib

/-- The reference step: reset to 0, count mod 10 while enabled, else hold. -/
def specStep (n : Nat) (i : Gen.Counter.Input) : Nat :=
  if i.rst_n == 0#1 then 0 else if i.en == 1#1 then (n + 1) % 10 else n

/-- The reference outputs. The reset is asynchronous, so a low `rst_n` shows `0`
in the same cycle. -/
def specOut (n : Nat) (i : Gen.Counter.Input) : Gen.Counter.Output :=
  ⟨if i.rst_n == 0#1 then 0#4 else BitVec.ofNat 4 n⟩

def specMachine : Machine Nat Gen.Counter.Input Gen.Counter.Output := ⟨specStep, specOut⟩

def specInit : Nat := 0

/-- The abstract count is the register, and it is below 10. -/
def R (c : Gen.Counter.State) (a : Nat) : Prop := c.q.toNat = a ∧ a < 10

/-- The register after a step, over every register value and input pair: a finite
check, closed by the kernel (`decide`). -/
theorem step_ok : ∀ (q : BitVec 4) (r e : BitVec 1), q.toNat < 10 →
    (Gen.Counter.next ⟨q⟩ ⟨r, e⟩).q.toNat = specStep q.toNat ⟨r, e⟩ ∧
      specStep q.toNat ⟨r, e⟩ < 10 := by
  decide

theorem out_ok : ∀ (q : BitVec 4) (r e : BitVec 1),
    Gen.Counter.out ⟨q⟩ ⟨r, e⟩ = specOut q.toNat ⟨r, e⟩ := by
  decide

theorem rtl_eq_spec :
    BoundedRefines Gen.Counter.machine Gen.Counter.init specMachine specInit noPrem := by
  refine Simulation.bounded (R := R) ⟨?_, ?_⟩ ⟨rfl, by decide⟩
  · rintro ⟨q⟩ a ⟨r, e⟩ ⟨hq, ha⟩ _
    subst hq
    exact step_ok q r e ha
  · rintro ⟨q⟩ a ⟨r, e⟩ ⟨hq, _⟩
    subst hq
    exact out_ok q r e

end CounterSpec
