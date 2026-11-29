import ASIClib.Equiv

/-! Regression: `cone_eq` on shifts whose cell definition widens to `max y n`.
`bv_decide` cannot bit-blast `setWidth (max y n)`, so `cells_bv` must rewrite
these cells to numeral widths first (`shift_le`, `shift_ge`, `shiftx_free`).
Metronome v2's netlist proof failed on the first shape (`1 << k` in 16 bits). -/

open ASIClib

-- `$shift`, output wider than `A` (y > n)
example (b : BitVec 4) : Cells.shift false false 16 (1#1) (0#1 ++ b) = (1#16) >>> (0#1 ++ b) := by
  cone_eq

-- `$shift` with a signed amount: a negative `B` shifts left
example (b : BitVec 5) :
    Cells.shift false true 16 (1#1) b = (if b.msb then (1#16) <<< (-b) else (1#16) >>> b) := by
  cone_eq

-- `$shift`, `A` wider than the output (y < n)
example (a : BitVec 20) (b : BitVec 3) : Cells.shift true false 8 a b = (a >>> b).setWidth 8 := by
  cone_eq

-- `$shiftx`: a ROM lookup
example (b : BitVec 3) :
    Cells.shiftx false 4 (0x12345678#32) (b ++ 0#2) = ((0x12345678#32) >>> (b ++ 0#2)).setWidth 4 := by
  cone_eq
