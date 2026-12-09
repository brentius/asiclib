import ASIClib.Invariant

/-! Reduce fixed-size memory accesses to ordinary bit-vector expressions in
invariant certificates. The machine continues to use `Cells.memRead` and
`Cells.memWrite` on arrays. -/

set_option autoImplicit false

namespace ASIClib.MemInvariant

variable {w k : Nat}

/-- An invariant's word index, measured from the start of the array. -/
def memWord (mem : Array (BitVec w)) (index : Nat) : BitVec w :=
  mem.getD index 0

/-- Compare an address with a natural number without wrapping the number. -/
def addrIs (addr : BitVec k) (n : Nat) : Bool :=
  if n < 2 ^ k then addr == BitVec.ofNat k n else false

private theorem addrIs_iff {addr : BitVec k} {n : Nat} :
    addrIs addr n = true ↔ addr.toNat = n := by
  unfold addrIs
  split
  · rename_i h
    rw [beq_iff_eq]
    have hv : (BitVec.ofNat k n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    constructor
    · intro eq
      simpa only [eq] using hv
    · intro eq
      exact BitVec.eq_of_toNat_eq (eq.trans hv.symm)
  · have := addr.isLt
    simp only [Bool.false_eq_true, false_iff]
    omega

/-- A read expanded over a prefix of the array. Each branch uses a static word index. -/
def readWords (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k) : Nat → BitVec w
  | 0 => 0
  | n + 1 => if addrIs addr (offset + n) then memWord mem n else readWords mem offset addr n

@[cells_bv] theorem readWords_zero (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k) :
    readWords mem offset addr 0 = 0 := rfl

@[cells_bv] theorem readWords_succ (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k) (n : Nat) :
    readWords mem offset addr (n + 1) =
      if addrIs addr (offset + n) then memWord mem n else readWords mem offset addr n := rfl

private theorem readWords_eq (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k) (n : Nat) :
    readWords mem offset addr n =
      if offset ≤ addr.toNat ∧ addr.toNat - offset < n then memWord mem (addr.toNat - offset) else 0 := by
  induction n with
  | zero => simp [readWords]
  | succ n ih =>
    rw [readWords_succ, ih]
    by_cases hit : addrIs addr (offset + n) = true
    · have eq := addrIs_iff.mp hit
      simp [hit, eq]
    · have ne := mt addrIs_iff.mpr hit
      have bound : (offset ≤ addr.toNat ∧ addr.toNat - offset < n + 1) ↔
          (offset ≤ addr.toNat ∧ addr.toNat - offset < n) := by omega
      simp only [ite_eq_right hit, bound]

@[cells_bv] theorem memRead_eq (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k) :
    Cells.memRead mem offset addr = readWords mem offset addr mem.size := by
  rw [readWords_eq]
  simp only [Cells.memRead, Cells.zeroF_eq, memWord]
  split <;> rename_i h
  · by_cases hi : addr.toNat - offset < mem.size
    · simp [h, hi]
    · simp [h, hi, Array.getD]
  · simp [h]

@[cells_bv] theorem size_memWrite (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k)
    (data en : BitVec w) : (Cells.memWrite mem offset addr data en).size = mem.size := by
  simp only [Cells.memWrite]
  split <;> simp

@[cells_bv] theorem memWord_write (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k)
    (data en : BitVec w) (index : Nat) :
    memWord (Cells.memWrite mem offset addr data en) index =
      if index < mem.size then
        if addrIs addr (offset + index) && !Cells.isZero en then
          (memWord mem index &&& ~~~en) ||| (data &&& en)
        else memWord mem index
      else memWord mem index := by
  simp only [Cells.memWrite, memWord, Array.getD_eq_getD_getElem?]
  by_cases h : addrIs addr (offset + index) = true
  · have eq := addrIs_iff.mp h
    have lo : ¬ addr.toNat < offset := by omega
    have i : addr.toNat - offset = index := by omega
    by_cases he : Cells.isZero en = true
    · simp [h, he]
    · simp [h, he, lo, i, Array.getElem?_modify, Cells.notF_eq]
      split <;> rename_i hi
      · rw [Array.getElem?_eq_getElem hi]; rfl
      · rw [Array.getElem?_eq_none (Nat.le_of_not_gt hi)]; rfl
  · have ne := mt addrIs_iff.mpr h
    simp [h]
    split <;> rename_i hw
    · rfl
    · have lo : ¬ addr.toNat < offset := by
        exact fun hlo => hw (by simp [hlo])
      have diff : addr.toNat - offset ≠ index := by omega
      simp [Array.getElem?_modify, diff]

attribute [cells_bv] addrIs

open Lean Meta Elab Tactic in
/-- Normalize literal width maxima even in dependent BitVec arguments that `simp`
does not traverse. The rewritten goal is definitionally equal to the original. -/
elab "mem_inv_widths" : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let target ← transform (← instantiateMVars (← g.getType)) (post := fun e => do
      if e.isAppOfArity ``Max.max 4 && e.getArg! 0 == mkConst ``Nat then
        if let (some a, some b) := (← getNatValue? (e.getArg! 2), ← getNatValue? (e.getArg! 3)) then
          return .done (mkNatLit (max a b))
      return .continue)
    g.replaceTargetDefEq target
  replaceMainGoal [g']

end ASIClib.MemInvariant
