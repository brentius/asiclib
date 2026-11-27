import ASIClib.Scenario

/-!
# Closed-loop protocols: a design coupled with a reactive peer

A `Scenario` drives the design with a waveform fixed in advance. Many
protocols are not like that: an I2C target acknowledges what the controller
sends, a handshake waits for a ready line, a bus arbitrates. Here the other
side of the wire is a **peer**: any state machine that, every cycle, sees the
design's outputs of that cycle and chooses the design's inputs for that cycle.

That loop is well defined only when the outputs do not depend combinationally
on the inputs, so closed loops are stated over a `System`: a Moore machine
(`obs : S → O`). A generated model whose outputs are registered is one.

`Loop.sound` proves, once for every loop: if `Loop.check` passes, the predicate
holds on the closed-loop trace of the system the check ran, for every
parameter. `Loop.refined` transfers a check on a reference system to an
implementation through `BoundedRefines`: the peer is fed the
*implementation's* outputs, never the reference's.

Proof idea of the transfer: the reference closed loop defines an input
sequence `sysInput`; under that fixed sequence the refinement makes the
implementation's outputs equal the reference's, so the peer fed by the
implementation sees the same outputs, chooses the same inputs, and the
implementation's closed loop is the implementation driven by `sysInput`.

Adapted from Metronome's `E2E/Reactive.lean`, made generic.
-/

set_option autoImplicit false

namespace ASIClib

open Machine

/-- A Moore machine: outputs depend on the state only. -/
structure System (S I O : Type) where
  step : S → I → S
  obs : S → O

/-- A `System` as a `Machine`. -/
def System.toMachine {S I O : Type} (D : System S I O) : Machine S I O := Machine.moore D.step D.obs

/-- A peer device: a state machine that sees the design's outputs of a cycle
and drives its inputs for that cycle. -/
structure Peer (σ I O : Type) where
  init : σ
  step : σ → O → I × σ

namespace Peer

variable {I O : Type}

/-- The open-loop peer: play `w`, then `idle`, ignoring the design. -/
def replay (w : List I) (idle : I) : Peer Nat I O where
  init := 0
  step n _ := (w.getD n idle, n + 1)

/-- A stateless peer: the inputs are a function of this cycle's outputs. -/
def comb (f : O → I) : Peer Unit I O where
  init := ()
  step _ o := (f o, ())

/-- An open-drain bus with a responder. `bus` is the mask of bus lines; the
design pulls line `k` low when bit `k` of `oe o` is set and bit `k` of
`drive o` is clear; the responder sees the outputs and its state and returns
the lines it pulls low and its next state. The design reads the wired AND,
placed into its inputs by `toIn`. -/
def openDrain {σ : Type} (init : σ) (bus : Nat) (drive oe : O → Nat) (toIn : Nat → I)
    (resp : σ → O → Nat × σ) : Peer σ I O where
  init := init
  step q o :=
    let r := resp q o
    let chipLow := oe o &&& (bus ^^^ (bus &&& drive o))
    let low := chipLow ||| r.1
    (toIn (bus ^^^ (bus &&& low)), r.2)

end Peer

/-- A closed-loop protocol: an open-loop prefix, then a peer per parameter. -/
structure Loop (α σ I O : Type) where
  params : List α
  /-- Open-loop prefix shared by every parameter, run once by the checker. -/
  pre : List I
  /-- The peer that drives the inputs after the prefix. -/
  peer : α → Peer σ I O
  /-- Default input for `getD` (unused within the prefix). -/
  idle : I
  N : Nat
  okL : α → List O → Bool

variable {S I O σ : Type}

/-- The closed-loop run for `k` cycles from system state `s` and peer state
`q`: output samples, premise bits, and the inputs the peer chose. -/
def loopRun (D : System S I O) (prem2 : S → I → S → Bool) (peer : Peer σ I O) :
    Nat → σ → S → List O × List Bool × List I
  | 0, _, _ => ([], [], [])
  | k + 1, q, s =>
      let o := D.obs s
      let r := peer.step q o
      let s' := D.step s r.1
      let rest := loopRun D prem2 peer k r.2 s'
      (o :: rest.1, prem2 s r.1 s' :: rest.2.1, r.1 :: rest.2.2)

namespace Loop

variable {α : Type} (L : Loop α σ I O)

/-- **The checker**: the prefix once, then every parameter's closed loop from
the prefix's end state. -/
def check (D : System S I O) (init : S) (prem2 : S → I → S → Bool := noPrem) : Bool :=
  let r0 := passL D.toMachine prem2 L.pre init
  Nat.ble L.pre.length L.N &&
    L.params.all fun a =>
      let r := loopRun D prem2 (L.peer a) (L.N - L.pre.length) (L.peer a).init r0.2.2
      L.okL a (r0.1 ++ r.1) && (r0.2.1 ++ r.2.1).all id

/-! ## The closed-loop system -/

/-- One closed-loop cycle: the prefix's input during the prefix, the peer's
choice afterwards. -/
def sysStep (D : System S I O) (a : α) (n : Nat) (x : S × σ) : S × σ :=
  if n < L.pre.length then (D.step x.1 (L.pre.getD n L.idle), x.2)
  else (D.step x.1 ((L.peer a).step x.2 (D.obs x.1)).1, ((L.peer a).step x.2 (D.obs x.1)).2)

/-- The closed-loop system after `n` cycles: design state and peer state. -/
def sys (D : System S I O) (a : α) (s0 : S) : Nat → S × σ
  | 0 => (s0, (L.peer a).init)
  | n + 1 => L.sysStep D a n (sys D a s0 n)

/-- The input the closed-loop system applies at cycle `n`. -/
def sysInput (D : System S I O) (a : α) (s0 : S) (n : Nat) : I :=
  if n < L.pre.length then L.pre.getD n L.idle
  else ((L.peer a).step (L.sys D a s0 n).2 (D.obs (L.sys D a s0 n).1)).1

/-- The first `N` output samples of the closed loop. -/
def trace (D : System S I O) (a : α) (s0 : S) : List O :=
  (List.range L.N).map fun n => D.obs (L.sys D a s0 n).1

theorem sys_succ (D : System S I O) (a : α) (s0 : S) (n : Nat) :
    L.sys D a s0 (n + 1)
      = (D.step (L.sys D a s0 n).1 (L.sysInput D a s0 n),
         if n < L.pre.length then (L.sys D a s0 n).2
         else ((L.peer a).step (L.sys D a s0 n).2 (D.obs (L.sys D a s0 n).1)).2) := by
  simp only [sys, sysStep, sysInput]
  split <;> rfl

/-- The closed loop's design state is the open-loop trace under its own inputs. -/
theorem sys_fst (D : System S I O) (a : α) (s0 : S) :
    ∀ n, (L.sys D a s0 n).1 = D.toMachine.stateAt (L.sysInput D a s0) s0 n
  | 0 => rfl
  | n + 1 => by rw [sys_succ, stateAt_succ, ← sys_fst D a s0 n]; rfl

/-- During the prefix the peer state stays at `init`. -/
theorem sys_snd_pre (D : System S I O) (a : α) (s0 : S) :
    ∀ n, n ≤ L.pre.length → (L.sys D a s0 n).2 = (L.peer a).init
  | 0, _ => rfl
  | n + 1, h => by
    rw [sys_succ, ite_eq_left_of_eq_true _ _ (eq_true (show n < L.pre.length by omega))]
    exact sys_snd_pre D a s0 n (by omega)

/-- **The checker's closed-loop run is the closed-loop system**, from any
cycle past the prefix. -/
theorem loopRun_eq (D : System S I O) (prem2 : S → I → S → Bool) (a : α) (s0 : S) :
    ∀ k j, L.pre.length ≤ j →
      loopRun D prem2 (L.peer a) k (L.sys D a s0 j).2 (L.sys D a s0 j).1
        = ((List.range k).map fun m => D.obs (L.sys D a s0 (j + m)).1,
           (List.range k).map fun m => prem2 (L.sys D a s0 (j + m)).1 (L.sysInput D a s0 (j + m))
              (L.sys D a s0 (j + m + 1)).1,
           (List.range k).map fun m => L.sysInput D a s0 (j + m))
  | 0, _, _ => rfl
  | k + 1, j, hj => by
    have hn : ¬ j < L.pre.length := by omega
    have hin : L.sysInput D a s0 j
        = ((L.peer a).step (L.sys D a s0 j).2 (D.obs (L.sys D a s0 j).1)).1 := by
      unfold sysInput
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
    have hnext : L.sys D a s0 (j + 1)
        = (D.step (L.sys D a s0 j).1 ((L.peer a).step (L.sys D a s0 j).2 (D.obs (L.sys D a s0 j).1)).1,
           ((L.peer a).step (L.sys D a s0 j).2 (D.obs (L.sys D a s0 j).1)).2) := by
      rw [sys_succ, ite_eq_right_of_eq_false _ _ (eq_false hn), hin]
    have ih := loopRun_eq D prem2 a s0 k (j + 1) (by omega)
    rw [hnext] at ih
    simp only [loopRun]
    rw [ih, list_range_succ_map, list_range_succ_map, list_range_succ_map]
    simp only [Nat.add_zero, hin, hnext, Nat.add_assoc, Nat.add_comm 1]

/-! ## Soundness -/

/-- **Soundness of a closed-loop check**, on the system the check ran: the
predicate on the closed-loop outputs and the premise checker on every cycle
below the horizon. -/
theorem sound (D : System S I O) (init : S) (prem2 : S → I → S → Bool)
    (h : L.check D init prem2 = true) :
    ∀ a ∈ L.params, L.okL a (L.trace D a init) = true ∧
      PremUpTo D.toMachine init prem2 (L.sysInput D a init) L.N := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hP, hall⟩ := h
  have hP : L.pre.length ≤ L.N := Nat.le_of_ble_eq_true hP
  intro a ha
  obtain ⟨hok, hprem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall a ha)
  have hagree : ∀ i, i < L.pre.length → L.sysInput D a init (0 + i) = L.pre.getD i L.idle := by
    intro i hi
    unfold sysInput
    rw [Nat.zero_add, ite_eq_left_of_eq_true _ _ (eq_true hi)]
  have h0 := passL_spec D.toMachine prem2 (L.sysInput D a init) L.idle L.pre 0 init hagree
  rw [stimFrom_zero, ← sys_fst] at h0
  have hq : (L.peer a).init = (L.sys D a init L.pre.length).2 :=
    (L.sys_snd_pre D a init L.pre.length (Nat.le_refl _)).symm
  have hloop := L.loopRun_eq D prem2 a init (L.N - L.pre.length) L.pre.length (Nat.le_refl _)
  rw [h0] at hok hprem
  dsimp only at hok hprem
  rw [hq, hloop] at hok hprem
  dsimp only at hok hprem
  have hpre1 : (List.range L.pre.length).map (D.toMachine.outAt (L.sysInput D a init) init)
      = (List.range L.pre.length).map fun n => D.obs (L.sys D a init n).1 :=
    List.map_congr_left (fun m _ => by rw [sys_fst]; rfl)
  have hpre2 : (List.range L.pre.length).map (fun m =>
        prem2 (D.toMachine.stateAt (L.sysInput D a init) init m) (L.sysInput D a init m)
          (D.toMachine.stateAt (L.sysInput D a init) init (m + 1)))
      = (List.range L.pre.length).map fun n =>
          prem2 (L.sys D a init n).1 (L.sysInput D a init n) (L.sys D a init (n + 1)).1 :=
    List.map_congr_left (fun m _ => by rw [sys_fst, sys_fst])
  rw [hpre1] at hok
  rw [hpre2] at hprem
  refine ⟨?_, ?_⟩
  · rw [trace, range_map_split _ L.pre.length L.N hP]
    exact hok
  · rw [← range_map_split (fun n =>
        prem2 (L.sys D a init n).1 (L.sysInput D a init n) (L.sys D a init (n + 1)).1)
      L.pre.length L.N hP] at hprem
    intro n hn
    have := List.all_eq_true.mp hprem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)
    rw [sys_fst, sys_fst] at this
    exact this

/-- **A closed loop with no premises holds on the system it ran.** -/
theorem holds (D : System S I O) (init : S) (h : L.check D init = true) :
    ∀ a ∈ L.params, L.okL a (L.trace D a init) = true :=
  fun a ha => (L.sound D init noPrem h a ha).1

/-- **Transfer through a refinement, closed loop.** A check that passes on the
reference `A` proves the predicate on the closed loop of the implementation
`C` with the peer (the peer sees `C`'s own outputs). -/
theorem refined {SC : Type} (C : System SC I O) (ic : SC) (A : System S I O) (ia : S)
    (prem2 : S → I → S → Bool) (href : BoundedRefines C.toMachine ic A.toMachine ia prem2)
    (h : L.check A ia prem2 = true) :
    ∀ a ∈ L.params, L.okL a (L.trace C a ic) = true := by
  intro a ha
  obtain ⟨hok, hp⟩ := L.sound A ia prem2 h a ha
  -- `C`, driven open-loop by the reference loop's inputs, shows the reference's outputs
  have hpins : ∀ n, n ≤ L.N →
      C.obs (C.toMachine.stateAt (L.sysInput A a ia) ic n)
        = A.obs (L.sys A a ia n).1 := by
    intro n hn
    rw [sys_fst]
    exact href (L.sysInput A a ia) L.N hp n hn
  -- so `C`'s closed loop is that open-loop run, with the reference loop's peer states
  have hsys : ∀ n, n ≤ L.N →
      L.sys C a ic n = (C.toMachine.stateAt (L.sysInput A a ia) ic n, (L.sys A a ia n).2) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      have hp := hpins n (by omega)
      have hin : L.sysInput C a ic n = L.sysInput A a ia n := by
        unfold sysInput
        split
        · rfl
        · rw [ihn]
          dsimp only
          rw [hp]
      rw [sys_succ, sys_succ (D := A), hin, ihn]
      dsimp only
      rw [hp]
      rfl
  have htrace : L.trace C a ic = L.trace A a ia := by
    refine List.map_congr_left (fun n hn => ?_)
    have hn' := Nat.le_of_lt (List.mem_range.mp hn)
    rw [hsys n hn']
    exact hpins n hn'
  rw [htrace]
  exact hok

/-! ## Splitting the parameter space -/

/-- The same loop with other parameters. -/
def withParams (p : List α) : Loop α σ I O := { L with params := p }

theorem check_append (D : System S I O) (init : S) (prem2 : S → I → S → Bool) (p q : List α) :
    (L.withParams (p ++ q)).check D init prem2
      = ((L.withParams p).check D init prem2 && (L.withParams q).check D init prem2) := by
  simp only [check, withParams, List.all_append]
  cases Nat.ble L.pre.length L.N <;> simp

/-- Diagnostics (not part of any proof): for each parameter, whether `okL`
holds, the first failing premise cycle, and the output samples. -/
def diagnose (D : System S I O) (init : S) (prem2 : S → I → S → Bool := noPrem) :
    List (Bool × Option Nat × List O) :=
  let r0 := passL D.toMachine prem2 L.pre init
  L.params.map fun a =>
    let r := loopRun D prem2 (L.peer a) (L.N - L.pre.length) (L.peer a).init r0.2.2
    (L.okL a (r0.1 ++ r.1), (r0.2.1 ++ r.2.1).findIdx? (· == false), r0.1 ++ r.1)

end Loop

end ASIClib
