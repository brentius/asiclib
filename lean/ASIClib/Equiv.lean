import ASIClib.Cells
import ASIClib.Refine
import Std.Tactic.BVDecide
import ASIClib.CellsBVAttr
import Lean.Elab.Tactic.Basic
import Lean.Meta.Transform
import Lean.Meta.Tactic.Replace
import Lean.Meta.Tactic.Rewrite
import Lean.Meta.Tactic.Generalize
import Lean.Meta.Tactic.Clear
import Lean.Elab.Tactic.ElabTerm

/-!
# Equivalence proofs between generated models

Two generated models of the same design (a composed model built from cuts and
the flat netlist; later RTL and a gate-level netlist) are related by a state
map. The emitter proves, per register and per output, that the map commutes
with the step; each such goal is a pure bit-vector statement once the model
definitions and `ASIClib.Cells` are unfolded. `rfl` and `cone_norm_close` close
trivial and algebraically normalized goals in the Lean kernel, while
`bv_decide` checks SAT LRAT certificates via compiled evaluation (adding
generated `_native.bv_decide.ax_*` axioms that trust the Lean compiler).

`model_reduce [defs]` first rewrites the goal to its cone: it unfolds the
given model definitions, `let`s and structure projections *lazily*, so a goal
about one register touches only the nodes that register depends on (a plain
`simp` would unfold the whole step for every register). Shared subterms stay
shared. The kernel re-checks the rewrite as a definitional equality.

`cells_simp` then unfolds every `Cells` function that `bv_decide` understands,
and rewrites the fast primitives back to core `BitVec` operations. `cells_norm`
is a best-effort normalizer tried before falling back to `bv_decide`. Cells it
cannot reason about (division, `$pow`, `$sop`, memories, ...) stay folded:
`bv_decide` treats them as atoms, which is enough when both sides apply them to
the same arguments.
-/

namespace ASIClib.Cells

theorem isZero_eq {n : Nat} (x : BitVec n) : isZero x = (x == 0#n) := by
  simp only [isZero]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]

theorem toNat_beq_zero {n : Nat} (x : BitVec n) : (x.toNat == 0) = (x == 0#n) := isZero_eq x

theorem toNat_bne_zero {n : Nat} (x : BitVec n) : (x.toNat != 0) = (x != 0#n) := by
  rw [bne, toNat_beq_zero, bne]

end ASIClib.Cells

namespace ASIClib.Cells

theorem shiftLeft_toNat {w v : Nat} (x : BitVec w) (y : BitVec v) : x <<< y.toNat = x <<< y :=
  BitVec.shiftLeft_eq'.symm

theorem ushiftRight_toNat {w v : Nat} (x : BitVec w) (y : BitVec v) : x >>> y.toNat = x >>> y :=
  (BitVec.ushiftRight_eq' x y).symm

/-- `$shiftx` without the intermediate width `max y n`: `bv_decide` cannot
bit-blast a `setWidth` to a width that is not a numeral (a ROM lookup is a
`$shiftx` on a wide constant). -/
theorem shiftx_free (sb : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) :
    shiftx sb y a b =
      if sb && b.msb then (a.setWidth y) <<< (-b).toNat else (a >>> b.toNat).setWidth y := by
  simp only [shiftx, truncF_eq, shlF_eq, negF_eq]
  split
  · ext j hj
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getElem_shiftLeft, BitVec.getLsbD_setWidth]
    cases ha : a.getLsbD (j - (2 ^ m - b.toNat) % 2 ^ m)
    · simp
    · have := BitVec.lt_of_getLsbD ha
      have : j < max y n := by omega
      simp_all; omega
  · ext j hj
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    intro ha; have := BitVec.lt_of_getLsbD ha; omega

/-- `$shift` when the output is at least as wide as `A`: the width `max y n` is
`y` (generated widths are numerals: `cells_simp` includes the `Nat.reduceLeDiff`
simproc, so simp's default discharger proves `n ≤ y`). Like
`shiftx_free`, this keeps `bv_decide` from meeting `setWidth (max y n)`. -/
theorem shift_le {s sb : Bool} {y n m : Nat} (h : n ≤ y) (a : BitVec n) (b : BitVec m) :
    shift s sb y a b =
      if sb && b.msb then truncF y (shlF (ext s y a) (negF b).toNat)
      else truncF y (ext s y a >>> b.toNat) := by
  have e : max y n = y := Nat.max_eq_left h
  simp only [shift]
  rw [e]

/-- `$shift` when `A` is wider than the output: the width `max y n` is `n`. -/
theorem shift_ge {s sb : Bool} {y n m : Nat} (h : y ≤ n) (a : BitVec n) (b : BitVec m) :
    shift s sb y a b =
      if sb && b.msb then truncF y (shlF (ext s n a) (negF b).toNat)
      else truncF y (ext s n a >>> b.toNat) := by
  have e : max y n = n := Nat.max_eq_right h
  simp only [shift]
  rw [e]

/-! ### Reductions, selections and LUTs for `bv_decide`

`parity` is a `Nat.fold`, and `$bmux`/`$demux`/`$lut` index by `toNat`, which
`bv_decide` cannot bit-blast: left folded, they are opaque atoms, so a property
that depends on what `^vec` computes (a parity check, a Gray code) does not
re-prove. The rewrites below state each in core `BitVec`/`Bool` operations.
Widths in generated models are numerals, so `parityUpTo_succ` unrolls `^vec`
into an `n`-long XOR chain of `getLsbD` (and stops: a non-numeral width does
not match `k + 1`), and the widths `n + w` and `2 ^ n` below are closed terms
that `bv_decide` evaluates. -/

/-- XOR of bits `0 .. k-1` of `a`: `parity` by structural recursion, so that
unrolling it builds no `Nat.fold` lambdas. -/
def parityUpTo {n : Nat} (a : BitVec n) : Nat → Bool
  | 0 => false
  | k + 1 => parityUpTo a k ^^ a.getLsbD k

theorem parityUpTo_zero {n : Nat} (a : BitVec n) : parityUpTo a 0 = false := rfl

theorem parityUpTo_succ {n : Nat} (a : BitVec n) (k : Nat) :
    parityUpTo a (k + 1) = (parityUpTo a k ^^ a.getLsbD k) := rfl

theorem fold_xor_getLsbD {n : Nat} (a : BitVec n) :
    ∀ k, Nat.fold k (fun i (_ : i < k) acc => acc ^^ a.getLsbD i) false = parityUpTo a k
  | 0 => rfl
  | k + 1 => by rw [Nat.fold_succ, fold_xor_getLsbD a k]; rfl

theorem parity_eq {n : Nat} (a : BitVec n) : parity a = parityUpTo a n := fold_xor_getLsbD a n

/-- `s * w` computed in `n + w` bits does not wrap (`s < 2^n`, `w < 2^w`). -/
theorem toNat_scaled {n : Nat} (s : BitVec n) (w : Nat) :
    (s.setWidth (n + w) * BitVec.ofNat (n + w) w).toNat = s.toNat * w := by
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  have hs : s.toNat < 2 ^ n := s.isLt
  have hw' : w < 2 ^ (n + w) :=
    Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (Nat.le_add_left w n))
  have hs' : s.toNat < 2 ^ (n + w) :=
    Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n w))
  have hp : s.toNat * w < 2 ^ (n + w) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' hs hw
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw', Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt hp]

/-- `$bmux` as a shift by a bit-vector amount (`sel * w`, without wrapping). -/
theorem bmux_eq (w : Nat) {m n : Nat} (a : BitVec m) (sel : BitVec n) :
    bmux w a sel = (a >>> (sel.setWidth (n + w) * BitVec.ofNat (n + w) w)).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  simp only [bmux, sliceF_eq, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.ushiftRight_eq', toNat_scaled]

/-- `$demux` as a shift by a bit-vector amount (`sel * w`, without wrapping). -/
theorem demux_eq (y : Nat) {w n : Nat} (a : BitVec w) (sel : BitVec n) :
    demux y a sel = (truncF y a) <<< (sel.setWidth (n + w) * BitVec.ofNat (n + w) w) := by
  rw [BitVec.shiftLeft_eq', toNat_scaled]; simp only [demux, shlF_eq]

/-! ### Comparisons and right shifts without `max` widths

`lt`, `le`, `eq`, `ne` extend both operands to `max n m`, and `shr`, `sshr` extend
`A` to `max y n`. Unfolded as is, a mixed-width cell leaves `setWidth (max 8 4)`,
which `bv_decide` abstracts as an opaque atom (a spurious counterexample). Like
`shift_le`/`shift_ge`, these name the wider width instead; generated widths are
numerals, so simp's discharger proves the side condition (`Nat.reduceLeDiff`). -/

theorem lt_ge {s : Bool} {y n m : Nat} (h : m ≤ n) (a : BitVec n) (b : BitVec m) :
    lt s y a b = ofBool y (if s then sltF (ext s n a) (ext s n b) else (ext s n a).ult (ext s n b)) := by
  have e : max n m = n := Nat.max_eq_left h
  simp only [lt]; rw [e]
theorem lt_le {s : Bool} {y n m : Nat} (h : n ≤ m) (a : BitVec n) (b : BitVec m) :
    lt s y a b = ofBool y (if s then sltF (ext s m a) (ext s m b) else (ext s m a).ult (ext s m b)) := by
  have e : max n m = m := Nat.max_eq_right h
  simp only [lt]; rw [e]
theorem le_ge {s : Bool} {y n m : Nat} (h : m ≤ n) (a : BitVec n) (b : BitVec m) :
    le s y a b = ofBool y (if s then sleF (ext s n a) (ext s n b) else (ext s n a).ule (ext s n b)) := by
  have e : max n m = n := Nat.max_eq_left h
  simp only [le]; rw [e]
theorem le_le {s : Bool} {y n m : Nat} (h : n ≤ m) (a : BitVec n) (b : BitVec m) :
    le s y a b = ofBool y (if s then sleF (ext s m a) (ext s m b) else (ext s m a).ule (ext s m b)) := by
  have e : max n m = m := Nat.max_eq_right h
  simp only [le]; rw [e]
theorem eq_ge {s : Bool} {y n m : Nat} (h : m ≤ n) (a : BitVec n) (b : BitVec m) :
    eq s y a b = ofBool y (ext s n a == ext s n b) := by
  have e : max n m = n := Nat.max_eq_left h
  simp only [eq]; rw [e]
theorem eq_le {s : Bool} {y n m : Nat} (h : n ≤ m) (a : BitVec n) (b : BitVec m) :
    eq s y a b = ofBool y (ext s m a == ext s m b) := by
  have e : max n m = m := Nat.max_eq_right h
  simp only [eq]; rw [e]
theorem ne_ge {s : Bool} {y n m : Nat} (h : m ≤ n) (a : BitVec n) (b : BitVec m) :
    ne s y a b = ofBool y (ext s n a != ext s n b) := by
  have e : max n m = n := Nat.max_eq_left h
  simp only [ne]; rw [e]
theorem ne_le {s : Bool} {y n m : Nat} (h : n ≤ m) (a : BitVec n) (b : BitVec m) :
    ne s y a b = ofBool y (ext s m a != ext s m b) := by
  have e : max n m = m := Nat.max_eq_right h
  simp only [ne]; rw [e]

theorem shr_le {s : Bool} {y n m : Nat} (h : n ≤ y) (a : BitVec n) (b : BitVec m) :
    shr s y a b = truncF y (ext s y a >>> b.toNat) := by
  have e : max y n = y := Nat.max_eq_left h
  simp only [shr]; rw [e]
theorem shr_ge {s : Bool} {y n m : Nat} (h : y ≤ n) (a : BitVec n) (b : BitVec m) :
    shr s y a b = truncF y (ext s n a >>> b.toNat) := by
  have e : max y n = n := Nat.max_eq_right h
  simp only [shr]; rw [e]
theorem sshr_le {s : Bool} {y n m : Nat} (h : n ≤ y) (a : BitVec n) (b : BitVec m) :
    sshr s y a b =
      if s then truncF y (sshrF (ext true y a) b.toNat) else truncF y (ext false y a >>> b.toNat) := by
  have e : max y n = y := Nat.max_eq_left h
  simp only [sshr, shr]; rw [e]
theorem sshr_ge {s : Bool} {y n m : Nat} (h : y ≤ n) (a : BitVec n) (b : BitVec m) :
    sshr s y a b =
      if s then truncF y (sshrF (ext true n a) b.toNat) else truncF y (ext false n a >>> b.toNat) := by
  have e : max y n = n := Nat.max_eq_right h
  simp only [sshr, shr]; rw [e]

/-- `$lut`: bit `A` of the table, as the low bit of the `2^n`-bit table shifted by `A`. -/
theorem lut_eq (y table : Nat) {n : Nat} (a : BitVec n) :
    lut y table a = ofBool y ((BitVec.ofNat (2 ^ n) table >>> a).getLsbD 0) := by
  simp only [lut, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, Nat.add_zero,
    BitVec.getLsbD_ofNat, a.isLt, decide_true, Bool.true_and]

/-! ### Division and modulo as core `BitVec` operations

`div`, `mod`, `divfloor` and `modfloor` are defined on full-precision integers.
These rewrite them to `BitVec` division at a width holding both operands (and,
when signed, the output), so `bv_decide` can bit-blast them. Each comes in one
variant per operand that can be the widest; the side conditions are numeral
comparisons, discharged by `Nat.reduceLeDiff`. Division by zero agrees by
construction: `x / 0 = 0` and `x % 0 = x` in `BitVec` (`udiv`, `sdiv`, `umod`,
`srem`, `smod`), matching the x-choices of `Int.tdiv`, `Int.tmod`, `Int.fmod`.
Signed `divfloor` has no `BitVec` counterpart and stays folded. -/

private theorem lt_two_pow_of_le {n W : Nat} (x : BitVec n) (h : n ≤ W) : x.toNat < 2 ^ W :=
  Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)

theorem div_u_ge (y : Nat) {n m : Nat} (h : n ≤ m) (a : BitVec n) (b : BitVec m) :
    div false y a b = BitVec.setWidth y (BitVec.setWidth m a / b) := by
  simp only [div, toIntF_false, ← Int.ofNat_tdiv, ofIntF_eq, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_udiv, Nat.mod_eq_of_lt (lt_two_pow_of_le a h)]

theorem div_u_le (y : Nat) {n m : Nat} (h : m ≤ n) (a : BitVec n) (b : BitVec m) :
    div false y a b = BitVec.setWidth y (a / BitVec.setWidth n b) := by
  simp only [div, toIntF_false, ← Int.ofNat_tdiv, ofIntF_eq, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_udiv, Nat.mod_eq_of_lt (lt_two_pow_of_le b h)]

theorem mod_u_ge (y : Nat) {n m : Nat} (h : n ≤ m) (a : BitVec n) (b : BitVec m) :
    mod false y a b = BitVec.setWidth y (BitVec.setWidth m a % b) := by
  simp only [mod, toIntF_false, ← Int.ofNat_tmod, ofIntF_eq, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_umod, Nat.mod_eq_of_lt (lt_two_pow_of_le a h)]

theorem mod_u_le (y : Nat) {n m : Nat} (h : m ≤ n) (a : BitVec n) (b : BitVec m) :
    mod false y a b = BitVec.setWidth y (a % BitVec.setWidth n b) := by
  simp only [mod, toIntF_false, ← Int.ofNat_tmod, ofIntF_eq, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_umod, Nat.mod_eq_of_lt (lt_two_pow_of_le b h)]

/-- Unsigned operands are non-negative, so floor and truncating division agree. -/
theorem divfloor_u (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) :
    divfloor false y a b = div false y a b := by
  simp only [divfloor, div, toIntF_false]
  rw [Int.fdiv_eq_tdiv_of_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)]

theorem modfloor_u (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) :
    modfloor false y a b = mod false y a b := by
  simp only [modfloor, mod, toIntF_false]
  rw [Int.fmod_eq_tmod_of_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)]

private theorem bmod_two_pow_bmod {x : Int} {y W : Nat} (hy : y ≤ W) :
    (x.bmod (2 ^ W)).bmod (2 ^ y) = x.bmod (2 ^ y) :=
  Int.bmod_bmod_of_dvd (by exact_mod_cast Nat.pow_dvd_pow 2 hy)

/-- Signed `$div` through `sdiv` at any width `W` holding the operands and the
output: the one overflow of `sdiv` (`intMin / -1`) wraps exactly as truncating
the true quotient to `y ≤ W` bits does. -/
theorem div_s (W : Nat) {y n m : Nat} (hn : n ≤ W) (hm : m ≤ W) (hy : y ≤ W)
    (a : BitVec n) (b : BitVec m) :
    div true y a b = BitVec.signExtend y (BitVec.sdiv (a.signExtend W) (b.signExtend W)) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le hn,
    BitVec.toInt_signExtend_of_le hm, Nat.min_eq_left hy, bmod_two_pow_bmod hy]
  simp only [div, toIntF_true, ofIntF_eq, BitVec.toInt_ofInt]

theorem mod_s (W : Nat) {y n m : Nat} (hn : n ≤ W) (hm : m ≤ W) (hy : y ≤ W)
    (a : BitVec n) (b : BitVec m) :
    mod true y a b = BitVec.signExtend y (BitVec.srem (a.signExtend W) (b.signExtend W)) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, BitVec.toInt_srem, BitVec.toInt_signExtend_of_le hn,
    BitVec.toInt_signExtend_of_le hm, Nat.min_eq_left hy]
  simp only [mod, toIntF_true, ofIntF_eq, BitVec.toInt_ofInt]

theorem modfloor_s (W : Nat) {y n m : Nat} (hn : n ≤ W) (hm : m ≤ W) (hy : y ≤ W)
    (a : BitVec n) (b : BitVec m) :
    modfloor true y a b = BitVec.signExtend y (BitVec.smod (a.signExtend W) (b.signExtend W)) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, BitVec.toInt_smod, BitVec.toInt_signExtend_of_le hn,
    BitVec.toInt_signExtend_of_le hm, Nat.min_eq_left hy]
  simp only [modfloor, toIntF_true, ofIntF_eq, BitVec.toInt_ofInt]

-- One instance per choice of the widest of `y`, `n`, `m` (for `simp`, whose
-- discharger proves the numeral side conditions).
theorem div_s_y {y n m : Nat} (hn : n ≤ y) (hm : m ≤ y) (a : BitVec n) (b : BitVec m) :
    div true y a b = BitVec.signExtend y (BitVec.sdiv (a.signExtend y) (b.signExtend y)) :=
  div_s y hn hm (Nat.le_refl y) a b
theorem div_s_n {y n m : Nat} (hm : m ≤ n) (hy : y ≤ n) (a : BitVec n) (b : BitVec m) :
    div true y a b = BitVec.signExtend y (BitVec.sdiv (a.signExtend n) (b.signExtend n)) :=
  div_s n (Nat.le_refl n) hm hy a b
theorem div_s_m {y n m : Nat} (hn : n ≤ m) (hy : y ≤ m) (a : BitVec n) (b : BitVec m) :
    div true y a b = BitVec.signExtend y (BitVec.sdiv (a.signExtend m) (b.signExtend m)) :=
  div_s m hn (Nat.le_refl m) hy a b
theorem mod_s_y {y n m : Nat} (hn : n ≤ y) (hm : m ≤ y) (a : BitVec n) (b : BitVec m) :
    mod true y a b = BitVec.signExtend y (BitVec.srem (a.signExtend y) (b.signExtend y)) :=
  mod_s y hn hm (Nat.le_refl y) a b
theorem mod_s_n {y n m : Nat} (hm : m ≤ n) (hy : y ≤ n) (a : BitVec n) (b : BitVec m) :
    mod true y a b = BitVec.signExtend y (BitVec.srem (a.signExtend n) (b.signExtend n)) :=
  mod_s n (Nat.le_refl n) hm hy a b
theorem mod_s_m {y n m : Nat} (hn : n ≤ m) (hy : y ≤ m) (a : BitVec n) (b : BitVec m) :
    mod true y a b = BitVec.signExtend y (BitVec.srem (a.signExtend m) (b.signExtend m)) :=
  mod_s m hn (Nat.le_refl m) hy a b
theorem modfloor_s_y {y n m : Nat} (hn : n ≤ y) (hm : m ≤ y) (a : BitVec n) (b : BitVec m) :
    modfloor true y a b = BitVec.signExtend y (BitVec.smod (a.signExtend y) (b.signExtend y)) :=
  modfloor_s y hn hm (Nat.le_refl y) a b
theorem modfloor_s_n {y n m : Nat} (hm : m ≤ n) (hy : y ≤ n) (a : BitVec n) (b : BitVec m) :
    modfloor true y a b = BitVec.signExtend y (BitVec.smod (a.signExtend n) (b.signExtend n)) :=
  modfloor_s n (Nat.le_refl n) hm hy a b
theorem modfloor_s_m {y n m : Nat} (hn : n ≤ m) (hy : y ≤ m) (a : BitVec n) (b : BitVec m) :
    modfloor true y a b = BitVec.signExtend y (BitVec.smod (a.signExtend m) (b.signExtend m)) :=
  modfloor_s m hn (Nat.le_refl m) hy a b

end ASIClib.Cells

-- `$shift` is rewritten only through these (never unfolded: that leaves `max y n`)
attribute [cells_bv] ASIClib.Cells.shift_le ASIClib.Cells.shift_ge

-- Division and modulo, likewise only through these
attribute [cells_bv] ASIClib.Cells.div_u_ge ASIClib.Cells.div_u_le
  ASIClib.Cells.mod_u_ge ASIClib.Cells.mod_u_le
  ASIClib.Cells.divfloor_u ASIClib.Cells.modfloor_u
  ASIClib.Cells.div_s_y ASIClib.Cells.div_s_n ASIClib.Cells.div_s_m
  ASIClib.Cells.mod_s_y ASIClib.Cells.mod_s_n ASIClib.Cells.mod_s_m
  ASIClib.Cells.modfloor_s_y ASIClib.Cells.modfloor_s_n ASIClib.Cells.modfloor_s_m

attribute [cells_bv] ASIClib.Cells.arst
  ASIClib.Cells.mux ASIClib.Cells.bwmux ASIClib.Cells.ext
  ASIClib.Cells.ofBool ASIClib.Cells.isZero_eq ASIClib.Cells.toNat_beq_zero
  ASIClib.Cells.toNat_bne_zero
  ASIClib.Cells.not ASIClib.Cells.pos ASIClib.Cells.neg
  ASIClib.Cells.and ASIClib.Cells.or ASIClib.Cells.xor ASIClib.Cells.xnor
  ASIClib.Cells.add ASIClib.Cells.sub ASIClib.Cells.mul
  ASIClib.Cells.lt_ge ASIClib.Cells.lt_le ASIClib.Cells.le_ge ASIClib.Cells.le_le
  ASIClib.Cells.gt ASIClib.Cells.ge
  ASIClib.Cells.eq_ge ASIClib.Cells.eq_le ASIClib.Cells.ne_ge ASIClib.Cells.ne_le
  ASIClib.Cells.reduceAnd ASIClib.Cells.reduceOr ASIClib.Cells.reduceBool
  ASIClib.Cells.reduceXor ASIClib.Cells.reduceXnor ASIClib.Cells.parity_eq
  ASIClib.Cells.parityUpTo_succ ASIClib.Cells.parityUpTo_zero
  ASIClib.Cells.bmux_eq ASIClib.Cells.demux_eq ASIClib.Cells.lut_eq
  ASIClib.Cells.logicNot ASIClib.Cells.logicAnd ASIClib.Cells.logicOr
  ASIClib.Cells.shl ASIClib.Cells.sshl
  ASIClib.Cells.shr_le ASIClib.Cells.shr_ge ASIClib.Cells.sshr_le ASIClib.Cells.sshr_ge
  ASIClib.Cells.shiftx_free ASIClib.Cells.sshrF ASIClib.Cells.shrN
  ASIClib.Cells.ofNatF_eq ASIClib.Cells.lit_eq ASIClib.Cells.zeroF_eq ASIClib.Cells.addF_eq
  ASIClib.Cells.subF_eq ASIClib.Cells.mulF_eq ASIClib.Cells.negF_eq ASIClib.Cells.notF_eq
  ASIClib.Cells.allOnesF_eq ASIClib.Cells.truncF_eq ASIClib.Cells.sliceF_eq
  ASIClib.Cells.catF_eq ASIClib.Cells.shlF_eq ASIClib.Cells.signExtF_eq
  ASIClib.Cells.sltF_eq ASIClib.Cells.sleF_eq
  ASIClib.Cells.shiftLeft_toNat ASIClib.Cells.ushiftRight_toNat
  Bool.false_eq_true

/-! ## `cells_norm`: closing a cone without the SAT solver

After `cells_simp`, many register goals differ only by double complements,
constant operands, the encoding of a 1-bit select (`x.getLsbD 0` against
`x == 1#1`, `ofBool`), nested enables, or the order of operands. These
rewrites stay in the core `BitVec`/`Bool` fragment (no `toNat`): each one
removes an operator, moves `ofBool`/`getLsbD` inward until they cancel, or
merges two `if`s, so `simp only [cells_norm]` terminates. Commutativity and
associativity are left to `ac_rfl` (Lean's `BitVec` already registers
`Std.Associative`/`Std.Commutative` for `&&&`, `|||`, `^^^`, `+` and `*`). -/

namespace ASIClib.CellsNorm

variable {w : Nat}

/-! ### Complement -/

@[cells_norm] theorem not_not (x : BitVec w) : ~~~(~~~x) = x := BitVec.not_not
@[cells_norm] theorem bnot_bnot (b : Bool) : (!(!b)) = b := by cases b <;> rfl
@[cells_norm] theorem not_zero1 : ~~~(0#1) = 1#1 := by decide
@[cells_norm] theorem not_one1 : ~~~(1#1) = 0#1 := by decide
@[cells_norm] theorem not_zero : ~~~(0#w) = BitVec.allOnes w := BitVec.not_zero
@[cells_norm] theorem not_allOnes : ~~~(BitVec.allOnes w) = 0#w := BitVec.not_allOnes
@[cells_norm] theorem not_beq_not (x y : BitVec w) : (~~~x == ~~~y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by rw [← BitVec.not_not (b := x), h, BitVec.not_not], fun h => h ▸ rfl⟩

/-! ### Bitwise identities -/

@[cells_norm] theorem and_self (x : BitVec w) : x &&& x = x := BitVec.and_self
@[cells_norm] theorem or_self (x : BitVec w) : x ||| x = x := BitVec.or_self
@[cells_norm] theorem xor_self (x : BitVec w) : x ^^^ x = 0#w := BitVec.xor_self
@[cells_norm] theorem and_zero (x : BitVec w) : x &&& 0#w = 0#w := BitVec.and_zero
@[cells_norm] theorem zero_and (x : BitVec w) : 0#w &&& x = 0#w := BitVec.zero_and
@[cells_norm] theorem or_zero (x : BitVec w) : x ||| 0#w = x := BitVec.or_zero
@[cells_norm] theorem zero_or (x : BitVec w) : 0#w ||| x = x := BitVec.zero_or
@[cells_norm] theorem xor_zero (x : BitVec w) : x ^^^ 0#w = x := BitVec.xor_zero
@[cells_norm] theorem zero_xor (x : BitVec w) : 0#w ^^^ x = x := BitVec.zero_xor
@[cells_norm] theorem and_allOnes (x : BitVec w) : x &&& BitVec.allOnes w = x := BitVec.and_allOnes
@[cells_norm] theorem allOnes_and (x : BitVec w) : BitVec.allOnes w &&& x = x := BitVec.allOnes_and
@[cells_norm] theorem or_allOnes (x : BitVec w) : x ||| BitVec.allOnes w = BitVec.allOnes w :=
  BitVec.or_allOnes
@[cells_norm] theorem allOnes_or (x : BitVec w) : BitVec.allOnes w ||| x = BitVec.allOnes w :=
  BitVec.allOnes_or
@[cells_norm] theorem xor_allOnes (x : BitVec w) : x ^^^ BitVec.allOnes w = ~~~x := BitVec.xor_allOnes
@[cells_norm] theorem allOnes_xor (x : BitVec w) : BitVec.allOnes w ^^^ x = ~~~x := BitVec.allOnes_xor
@[cells_norm] theorem and_not_self (x : BitVec w) : x &&& ~~~x = 0#w := BitVec.and_not_self x
@[cells_norm] theorem not_and_self (x : BitVec w) : ~~~x &&& x = 0#w := BitVec.not_and_self x
@[cells_norm] theorem or_not_self (x : BitVec w) : x ||| ~~~x = BitVec.allOnes w := BitVec.or_not_self x
@[cells_norm] theorem not_or_self (x : BitVec w) : ~~~x ||| x = BitVec.allOnes w := BitVec.not_or_self x
@[cells_norm] theorem allOnes_one : BitVec.allOnes 1 = 1#1 := by decide
/- `allOnes 1` is rewritten to `1#1` first (simp works bottom-up), so the
`allOnes` identities have 1-bit forms. -/
@[cells_norm] theorem and_one1 (x : BitVec 1) : x &&& 1#1 = x := BitVec.and_allOnes
@[cells_norm] theorem one_and1 (x : BitVec 1) : 1#1 &&& x = x := BitVec.allOnes_and
@[cells_norm] theorem or_one1 (x : BitVec 1) : x ||| 1#1 = 1#1 := BitVec.or_allOnes
@[cells_norm] theorem one_or1 (x : BitVec 1) : 1#1 ||| x = 1#1 := BitVec.allOnes_or
@[cells_norm] theorem xor_one1 (x : BitVec 1) : x ^^^ 1#1 = ~~~x := BitVec.xor_allOnes
@[cells_norm] theorem one_xor1 (x : BitVec 1) : 1#1 ^^^ x = ~~~x := BitVec.allOnes_xor
/- A complement under `^^^` moves out, where it meets another one (`not_not`). -/
@[cells_norm] theorem xor_not (x y : BitVec w) : x ^^^ ~~~y = ~~~(x ^^^ y) := BitVec.not_xor_right.symm
@[cells_norm] theorem not_xor (x y : BitVec w) : ~~~x ^^^ y = ~~~(x ^^^ y) := BitVec.not_xor_left.symm

/-! ### 1-bit `BitVec` / `Bool` bridges -/

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := BitVec.eq_zero_or_eq_one x

@[cells_norm] theorem getLsbD_one1 : (1#1 : BitVec 1).getLsbD 0 = true := by decide
@[cells_norm] theorem getLsbD_zero1 : (0#1 : BitVec 1).getLsbD 0 = false := by decide
@[cells_norm] theorem getLsbD_ofBool (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by
  cases b <;> decide
@[cells_norm] theorem ofBool_getLsbD (x : BitVec 1) : BitVec.ofBool (x.getLsbD 0) = x := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
@[cells_norm] theorem beq_one1 (x : BitVec 1) : (x == 1#1) = x.getLsbD 0 := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
@[cells_norm] theorem beq_zero1 (x : BitVec 1) : (x == 0#1) = !x.getLsbD 0 := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
@[cells_norm] theorem bne_zero1 (x : BitVec 1) : (x != 0#1) = x.getLsbD 0 := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
@[cells_norm] theorem bne_one1 (x : BitVec 1) : (x != 1#1) = !x.getLsbD 0 := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
@[cells_norm] theorem getLsbD_not1 (x : BitVec 1) : (~~~x).getLsbD 0 = !x.getLsbD 0 := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
@[cells_norm] theorem getLsbD_and1 (x y : BitVec 1) :
    (x &&& y).getLsbD 0 = (x.getLsbD 0 && y.getLsbD 0) := BitVec.getLsbD_and
@[cells_norm] theorem getLsbD_or1 (x y : BitVec 1) :
    (x ||| y).getLsbD 0 = (x.getLsbD 0 || y.getLsbD 0) := BitVec.getLsbD_or
@[cells_norm] theorem getLsbD_xor1 (x y : BitVec 1) :
    (x ^^^ y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := BitVec.getLsbD_xor
@[cells_norm] theorem ite_getLsbD_one_zero (x : BitVec 1) :
    (if x.getLsbD 0 then 1#1 else 0#1) = x := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
@[cells_norm] theorem ite_getLsbD_zero_one (x : BitVec 1) :
    (if x.getLsbD 0 then 0#1 else 1#1) = ~~~x := by
  rcases bv1_cases x with h | h <;> (subst h; decide)
/- A `Bool` that reaches a 1-bit vector goes back to `BitVec` operations, so a
condition rebuilt from bits (`(x &&& y).getLsbD 0` becomes `x.getLsbD 0 && y.getLsbD 0`
first) still meets `ofBool_getLsbD`. Nothing rewrites `BitVec` back to `ofBool`. -/
@[cells_norm] theorem ite_one_zero (b : Bool) : (if b then 1#1 else 0#1) = BitVec.ofBool b := by
  cases b <;> rfl
@[cells_norm] theorem ite_zero_one (b : Bool) : (if b then 0#1 else 1#1) = ~~~BitVec.ofBool b := by
  cases b <;> decide
@[cells_norm] theorem ofBool_not (b : Bool) : BitVec.ofBool (!b) = ~~~BitVec.ofBool b := by
  cases b <;> decide
@[cells_norm] theorem ofBool_and (a b : Bool) :
    BitVec.ofBool (a && b) = BitVec.ofBool a &&& BitVec.ofBool b := BitVec.ofBool_and_ofBool.symm
@[cells_norm] theorem ofBool_or (a b : Bool) :
    BitVec.ofBool (a || b) = BitVec.ofBool a ||| BitVec.ofBool b := BitVec.ofBool_or_ofBool.symm
@[cells_norm] theorem ofBool_xor (a b : Bool) :
    BitVec.ofBool (a ^^ b) = BitVec.ofBool a ^^^ BitVec.ofBool b := BitVec.ofBool_xor_ofBool.symm
@[cells_norm] theorem ofBool_true : BitVec.ofBool true = 1#1 := rfl
@[cells_norm] theorem ofBool_false : BitVec.ofBool false = 0#1 := rfl

/-! ### `if` / mux / clock gate -/

section
variable {α : Sort _}

@[cells_norm] theorem ite_true (a b : α) : (if true then a else b) = a := rfl
@[cells_norm] theorem ite_false (a b : α) : (if false then a else b) = b := rfl
@[cells_norm] theorem ite_self (c : Bool) (a : α) : (if c then a else a) = a := by cases c <;> rfl
@[cells_norm] theorem ite_not (c : Bool) (a b : α) : (if !c then a else b) = if c then b else a := by
  cases c <;> rfl
@[cells_norm] theorem ite_beq_true (c : Bool) (a b : α) :
    (if (c == true) then a else b) = if c then a else b := by cases c <;> rfl
@[cells_norm] theorem ite_beq_false (c : Bool) (a b : α) :
    (if (c == false) then a else b) = if c then b else a := by cases c <;> rfl
@[cells_norm] theorem ite_ite_same_then (c : Bool) (a b d : α) :
    (if c then (if c then a else b) else d) = if c then a else d := by cases c <;> rfl
@[cells_norm] theorem ite_ite_same_else (c : Bool) (a b d : α) :
    (if c then a else (if c then b else d)) = if c then a else d := by cases c <;> rfl
/-- Nested enables with the same hold value (`b`) merge into one. -/
@[cells_norm] theorem ite_ite_and (c1 c2 : Bool) (a b : α) :
    (if c1 then (if c2 then a else b) else b) = if (c1 && c2) then a else b := by
  cases c1 <;> cases c2 <;> rfl
/-- Two enables loading the same value (a clock gate's enable merge). -/
@[cells_norm] theorem ite_ite_or (c1 c2 : Bool) (a b : α) :
    (if c1 then a else (if c2 then a else b)) = if (c1 || c2) then a else b := by
  cases c1 <;> cases c2 <;> rfl

end

/-! ### `Bool` -/

@[cells_norm] theorem true_and (b : Bool) : (true && b) = b := rfl
@[cells_norm] theorem and_true (b : Bool) : (b && true) = b := by cases b <;> rfl
@[cells_norm] theorem false_and (b : Bool) : (false && b) = false := rfl
@[cells_norm] theorem and_false (b : Bool) : (b && false) = false := by cases b <;> rfl
@[cells_norm] theorem true_or (b : Bool) : (true || b) = true := rfl
@[cells_norm] theorem or_true (b : Bool) : (b || true) = true := by cases b <;> rfl
@[cells_norm] theorem false_or (b : Bool) : (false || b) = b := rfl
@[cells_norm] theorem or_false (b : Bool) : (b || false) = b := by cases b <;> rfl
@[cells_norm] theorem band_self (b : Bool) : (b && b) = b := by cases b <;> rfl
@[cells_norm] theorem bor_self (b : Bool) : (b || b) = b := by cases b <;> rfl
@[cells_norm] theorem band_not_self (b : Bool) : (b && !b) = false := by cases b <;> rfl
@[cells_norm] theorem not_band_self (b : Bool) : (!b && b) = false := by cases b <;> rfl
@[cells_norm] theorem bor_not_self (b : Bool) : (b || !b) = true := by cases b <;> rfl
@[cells_norm] theorem not_bor_self (b : Bool) : (!b || b) = true := by cases b <;> rfl
@[cells_norm] theorem beq_true (b : Bool) : (b == true) = b := by cases b <;> rfl
@[cells_norm] theorem beq_false (b : Bool) : (b == false) = !b := by cases b <;> rfl
@[cells_norm] theorem true_beq (b : Bool) : (true == b) = b := by cases b <;> rfl
@[cells_norm] theorem false_beq (b : Bool) : (false == b) = !b := by cases b <;> rfl
@[cells_norm] theorem bne_false (b : Bool) : (b != false) = b := by cases b <;> rfl
@[cells_norm] theorem bne_true (b : Bool) : (b != true) = !b := by cases b <;> rfl

/-! ### Width, slices, arithmetic -/

@[cells_norm] theorem setWidth_self (x : BitVec w) : BitVec.setWidth w x = x := BitVec.setWidth_eq x
@[cells_norm] theorem extractLsb'_self (x : BitVec w) : BitVec.extractLsb' 0 w x = x :=
  BitVec.extractLsb'_eq_self
@[cells_norm] theorem extractLsb'_and (i len : Nat) (x y : BitVec w) :
    BitVec.extractLsb' i len (x &&& y) = BitVec.extractLsb' i len x &&& BitVec.extractLsb' i len y :=
  BitVec.extractLsb'_and
@[cells_norm] theorem extractLsb'_or (i len : Nat) (x y : BitVec w) :
    BitVec.extractLsb' i len (x ||| y) = BitVec.extractLsb' i len x ||| BitVec.extractLsb' i len y :=
  BitVec.extractLsb'_or
@[cells_norm] theorem extractLsb'_xor (i len : Nat) (x y : BitVec w) :
    BitVec.extractLsb' i len (x ^^^ y) = BitVec.extractLsb' i len x ^^^ BitVec.extractLsb' i len y :=
  BitVec.extractLsb'_xor
@[cells_norm] theorem add_zero (x : BitVec w) : x + 0#w = x := BitVec.add_zero x
@[cells_norm] theorem zero_add (x : BitVec w) : 0#w + x = x := BitVec.zero_add x
@[cells_norm] theorem sub_zero (x : BitVec w) : x - 0#w = x := BitVec.sub_zero x
@[cells_norm] theorem sub_self (x : BitVec w) : x - x = 0#w := BitVec.sub_self x
@[cells_norm] theorem mul_zero (x : BitVec w) : x * 0#w = 0#w := BitVec.mul_zero
@[cells_norm] theorem zero_mul (x : BitVec w) : 0#w * x = 0#w := BitVec.zero_mul
@[cells_norm] theorem mul_one (x : BitVec w) : x * 1#w = x := BitVec.mul_one x
@[cells_norm] theorem one_mul (x : BitVec w) : 1#w * x = x := BitVec.one_mul x
@[cells_norm] theorem neg_neg (x : BitVec w) : -(-x) = x := BitVec.neg_neg

end ASIClib.CellsNorm

/-- Unfold the bit-vector-friendly `Cells` and rewrite the fast primitives to core `BitVec`. -/
macro "cells_simp" : tactic => `(tactic| simp only [cells_bv, Nat.reduceLeDiff])

/-- `cells_simp`, or nothing when there is nothing to rewrite. -/
macro "cells_simp?" : tactic => `(tactic| try simp only [cells_bv, Nat.reduceLeDiff])

/-- Close the goal by `cells_norm` and then `rfl` (reducible), `ac_rfl` or
`decide`; fails (leaving the goal untouched inside `first`) unless the goal is
closed. -/
macro "cone_norm_close" : tactic => `(tactic|
  (simp (config := { maxSteps := 20000, failIfUnchanged := false }) only [cells_norm, Nat.reduceLeDiff]
   all_goals first | with_reducible rfl | ac_rfl | decide))

/-- The closer for one register or output: identical cones by `rfl` (checked
at reducible transparency, so a mismatch fails fast), then `cone_norm_close`,
otherwise `bv_decide` on the `cells_simp` goal. -/
macro "cone_eq" : tactic => `(tactic| first
  | with_reducible rfl
  | ((try cells_simp); first | cone_norm_close | all_goals bv_decide)
  | (simp only [ASIClib.Cells.pmux, Nat.fold_succ, Nat.fold_zero, cells_bv, Nat.reduceLeDiff];
     first | cone_norm_close | all_goals bv_decide))

/-- `cone_eq` for a goal whose context carries (filtered) invariant hypotheses:
`cells_simp` may make no progress on the target alone, and `bv_decide` uses the
hypotheses. -/
macro "cone_eq_inv" : tactic => `(tactic| first
  | with_reducible rfl
  | ((try cells_simp); first | cone_norm_close | bv_decide)
  | (simp only [ASIClib.Cells.pmux, Nat.fold_succ, Nat.fold_zero, cells_bv, Nat.reduceLeDiff];
     first | cone_norm_close | bv_decide))

namespace ASIClib.Equiv

open Lean Meta Elab Tactic

/-- Field `idx` of a constructor application, if `s` is one. -/
def ctorField? (s : Expr) (idx : Nat) : MetaM (Option Expr) := do
  let .const c _ := s.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  if s.getAppNumArgs != ci.numParams + ci.numFields then return none
  return some (s.getArg! (ci.numParams + idx))

/-- Head-reduce `e` through the definitions in `unfold`, `let`, beta and
projections of constructor applications; anything else is left as it is.
Results are memoised in `cache` (one per goal): a chunked model projects
hundreds of fields out of the same chunk application, and unfolding that
chunk's whole `let` telescope once per field is what made large goals slow. -/
partial def headModel (unfold : NameSet) (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) :
    MetaM Expr := do
  if let some r := (← cache.get)[e]? then return r
  let r ← headModel1 unfold cache e
  cache.modify (·.insert e r)
  return r
where
  headModel1 (unfold : NameSet) (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) : MetaM Expr := do
  let headModel := fun (_ : NameSet) (x : Expr) => ASIClib.Equiv.headModel unfold cache x
  match e with
  | .mdata _ b => headModel unfold b
  | .letE .. =>
    -- a whole `let` telescope at once: linear, where one `instantiate1` per `let` is quadratic
    let rec go (e : Expr) (vals : Array Expr) : Expr :=
      match e with
      | .letE _ _ v b _ => go b (vals.push (v.instantiateRev vals))
      | _ => e.instantiateRev vals
    headModel unfold (go e #[])
  | .proj _ idx s =>
    let s' ← headModel unfold s
    match ← ctorField? s' idx with
    | some f => headModel unfold f
    | none => return if s' == s then e else e.updateProj! s'
  | .const n lvls =>
    if unfold.contains n then
      let some info := (← getEnv).find? n | return e
      let some v := info.value? | return e
      return ← headModel unfold (v.instantiateLevelParams info.levelParams lvls)
    return e
  | .app .. =>
    let f := e.getAppFn
    if f.isLambda then return ← headModel unfold e.headBeta
    let .const n lvls := f | return e
    if unfold.contains n then
      let some info := (← getEnv).find? n | return e
      let some v := info.value? | return e
      return ← headModel unfold ((v.instantiateLevelParams info.levelParams lvls).beta e.getAppArgs)
    if let some pinfo ← getProjectionFnInfo? n then
      let args := e.getAppArgs
      if args.size == pinfo.numParams + 1 then
        let s' ← headModel unfold args[pinfo.numParams]!
        if let some fld ← ctorField? s' pinfo.i then
          return ← headModel unfold fld
    return e
  | _ => return e

/-- `reduceModel` with a cache shared across several expressions (a goal and
its cutpoint hypotheses reduce through the same model nodes). -/
def reduceModelWithCache (unfold : NameSet) (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) :
    MetaM Expr := do
  let reduce x := do
    let y ← headModel unfold cache x
    return if y == x then TransformStep.continue else .visit y
  transform e (pre := reduce) (post := reduce)

/-- Reduce projections before visiting their children, so a projected step only
traverses the selected field's cone. Retry after visiting children in case a
reduction exposes a new redex. -/
def reduceModel (unfold : NameSet) (e : Expr) : MetaM Expr := do
  reduceModelWithCache unfold (← IO.mkRef {}) e

/-- `model_reduce [f, g, ...]`: rewrite the goal to its cone through `f, g, ...`. -/
elab "model_reduce" " [" ids:ident,* "]" : tactic => do
  let mut names : NameSet := {}
  for id in ids.getElems do
    names := names.insert (← realizeGlobalConstNoOverloadWithInfo id)
  let g ← getMainGoal
  let t ← reduceModel names (← instantiateMVars (← g.getType))
  replaceMainGoal [← g.replaceTargetDefEq t]

/-! ## Cutpoints

A cutpoint is an internal signal already proved equal on both sides
(`h : gate_x s = rtl_x s`, or `= ~~~rtl_x s` for an inverted one, or a bit of a
word: `= sliceF k 1 (rtl_w s)`). `apply_cutpoints` replaces the gate-level cone
of each cutpoint in the goal by its RTL side and then generalizes the RTL
sides, so `bv_decide` sees a fresh variable instead of the cone behind it. -/

/-- Run `x`, restoring the state if it throws. -/
def attempt {α : Type} (x : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try some <$> x catch _ => s.restore; return none

/-- Number of DAG nodes of `e` (shared subterms cached to stay linear). -/
partial def exprSizeGo (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => pure ((← exprSizeGo f) + (← exprSizeGo a) + 1)
    | .lam _ t b _ | .forallE _ t b _ => pure ((← exprSizeGo t) + (← exprSizeGo b) + 1)
    | .letE _ t v b _ => pure ((← exprSizeGo t) + (← exprSizeGo v) + (← exprSizeGo b) + 1)
    | .mdata _ b => exprSizeGo b
    | .proj _ _ s => pure ((← exprSizeGo s) + 1)
    | _ => pure 1
  modify (·.insert e n)
  return n

/-- Memoized size of `e`. -/
def exprSize (e : Expr) : Nat :=
  (exprSizeGo e).run' {}

/-- The RTL signal behind a cutpoint's right-hand side: `rhs` without an outer
`Cells.notF` or `~~~`. -/
def cutCore (rhs : Expr) : Expr :=
  let rhs := rhs.consumeMData
  if rhs.isAppOfArity ``ASIClib.Cells.notF 2 then rhs.appArg!.consumeMData
  else if rhs.isAppOfArity ``Complement.complement 3 then rhs.appArg!.consumeMData
  else rhs

/-- `lhs = rhs` from a hypothesis type, looking through reducible definitions. -/
def cutEq? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some (_, l, r) := ty.eq? then return some (l, r)
  if let some (_, l, r) := (← whnfR ty).eq? then return some (l, r)
  return none

/-- Whether `e` is a 1-bit vector. -/
def isBit (e : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars (← inferType e))
  if !ty.isAppOfArity ``BitVec 1 then return false
  withReducible <| isDefEq ty.appArg! (mkNatLit 1)

/-- Generalize the occurrences of `e` in the target of `g` only (never in
hypotheses, so invariant facts in context stay as they are). Skips `e` when it
does not occur or generalizing it fails. -/
def generalizeTarget (g : MVarId) (e : Expr) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let abst ← withTransparency .instances <| kabstract tgt e
  unless abst.hasLooseBVars do return g
  let some (_, g') ← attempt (g.generalize #[{ expr := e, xName? := some (← mkFreshUserName `cp) }])
    | return g
  return g'

/-- Rewrite `ty` with each earlier cutpoint `pf : lhs = rhs` that applies, returning the
new type and a proof that turns a proof of `ty` into one of it. -/
def rewriteWithAll (g : MVarId) (eqs : Array Expr) (ty pf : Expr) : MetaM (Expr × Expr) := do
  let mut ty := ty
  let mut pf := pf
  for e in eqs do
    if let some r ← attempt (withReducible <| g.rewrite ty e) then
      if r.mvarIds.isEmpty then
        pf ← mkEqMP r.eqProof pf
        ty := r.eNew
  return (ty, pf)

/-- The cutpoint step of `apply_cutpoints`, on goal `g`; see the tactic. -/
def applyCutpoints (g : MVarId) (unfold : NameSet) (hyps : Array Name)
    (extra : Array Expr) : MetaM MVarId := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let mut g ← g.withContext do
    g.replaceTargetDefEq (← reduceModelWithCache unfold cache (← instantiateMVars (← g.getType)))
  let mut eqs : Array Expr := #[]
  let mut cores : Array Expr := #[]
  let mut fvars : Array FVarId := #[]
  for h in hyps do
    let decl ← g.withContext <| getLocalDeclFromUserName h
    let ty ← g.withContext do reduceModelWithCache unfold cache (← instantiateMVars decl.type)
    g ← g.replaceLocalDeclDefEq decl.fvarId ty
    let (g', pf, core) ← g.withContext do
      -- an earlier cutpoint may sit inside this one's gate-level cone (chained cutpoints)
      let (ty, pf) ← rewriteWithAll g eqs ty (mkFVar decl.fvarId)
      let some (_, rhs) ← cutEq? ty
        | throwError "apply_cutpoints: {h} is not an equation{indentExpr ty}"
      let tgt ← instantiateMVars (← g.getType)
      let g' ← match ← attempt (withReducible <| g.rewrite tgt pf) with
        | some r => if r.mvarIds.isEmpty then g.replaceTargetEq r.eNew r.eqProof else pure g
        | none => pure g
      return (g', pf, cutCore (← instantiateMVars rhs))
    g := g'
    eqs := eqs.push pf
    cores := cores.push core
    fvars := fvars.push decl.fvarId
  -- the cutpoint hypotheses go before generalizing: `bv_decide` must not bit-blast them
  g ← g.tryClearMany fvars
  g.withContext do
    let extra ← extra.mapM fun e => do reduceModelWithCache unfold cache (← instantiateMVars e)
    let occurs (a b : Expr) : Bool := (b.find? (· == a)).isSome
    let mut todo : Array Expr := extra
    for c in cores do
      if extra.isEmpty then
        todo := todo.push c
      else if (← isBit c) && !extra.any (fun e => occurs e c || occurs c e) then
        todo := todo.push c
    let mut uniq : Array Expr := #[]
    for e in todo do
      unless uniq.contains e do uniq := uniq.push e
    -- wider terms first, so a term is generalized before the subterms inside it
    let keyed := uniq.map fun e => (e, exprSize e)
    let sorted := keyed.qsort (fun a b => a.2 > b.2) |>.map (·.1)
    let mut g := g
    for e in sorted do
      g ← generalizeTarget g e
    return g

/-- `apply_cutpoints [defs] [h₁, …] (generalizing [t₁, …])?`: for each cutpoint
hypothesis `hₖ : lhs = rhs` (both sides reduced through `defs`, like
`model_reduce`), rewrite the gate-level `lhs` in the goal to `rhs`, then clear
the `hₖ` and generalize the RTL sides (`rhs` without an outer `~~~`/`notF`).
With `generalizing`, the terms `tⱼ` are generalized instead (a word whose bits
are the cutpoints), together with any 1-bit RTL side that neither contains nor
is contained in one of them. The goal is reduced through `defs` too; other
hypotheses (invariant facts) are left untouched. -/
syntax (name := applyCutpointsStx) "apply_cutpoints" " [" ident,* "]" " [" ident,* "]"
  (" generalizing" " [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| apply_cutpoints [$defs,*] [$hs,*] $[generalizing [$ws,*]]?) => do
    let mut names : NameSet := {}
    for id in defs.getElems do
      names := names.insert (← realizeGlobalConstNoOverloadWithInfo id)
    let extra ← withMainContext do
      match ws with
      | some ws => ws.getElems.mapM fun w => do
          let e ← elabTerm w none
          Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
      | none => pure #[]
    let g ← getMainGoal
    let g' ← applyCutpoints g names (hs.getElems.map (·.getId)) extra
    replaceMainGoal [g']

end ASIClib.Equiv
