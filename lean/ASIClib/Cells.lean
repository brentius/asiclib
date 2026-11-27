/-!
# Yosys word-level cells, as `BitVec` functions

The meaning of every combinational cell the emitter accepts, with Yosys's
width and signedness rules (`kernel/calc.cc`, `techlibs/common/simlib.v`).
A generated model is a `let` chain of these functions; nothing else in the
model carries semantics.

Conventions:

* Every function takes its output width `y` explicitly; operand widths are
  inferred from the arguments.
* `s` is the cell's `A_SIGNED` (the emitter requires `A_SIGNED = B_SIGNED`
  wherever Yosys combines them).
* Where Yosys produces `x`, these functions return a fixed value (named in
  each docstring) and the emitter records the site in the model's manifest.
  These are the model's only choices.

## Fast primitives

The cells and primitives the emitter calls are `@[noinline]`: each is
compiled once, and a model of thousands of nodes stays a flat sequence of
calls (inlining them all makes compile time grow superlinearly).

Compiled Lean computes `2^w` and `Nat` left shifts through a slow path
(about 200 ns each on small values, against 2-3 ns for `*`, `%`, `>>>` and the
bitwise operations). Core `BitVec` arithmetic, truncation, `++` and `<<<`
all go through them. The cells below are therefore built on the primitives
of the first section, which use a table of powers of two and multiplication
instead. Each primitive has a theorem stating that it *is* the core `BitVec`
operation (`addF_eq`, `catF_eq`, ...), so a model can be rewritten to plain
`BitVec` for proofs (they are `@[simp]`).
-/

set_option autoImplicit false

namespace ASIClib.Cells

/-! ## Fast primitives, each equal to a core `BitVec` operation -/

/-- `2^w` for `w < 64`, computed once. -/
def pow2Table : Array Nat := ((List.range 64).map (2 ^ ·)).toArray

/-- `2^w`, without `Nat.pow` for small `w`. -/
@[inline] def pow2 (w : Nat) : Nat := if w < 64 then pow2Table.getD w 0 else 2 ^ w

theorem pow2_eq (w : Nat) : pow2 w = 2 ^ w := by
  unfold pow2
  split
  · simp [pow2Table, Array.getD, *]
  · rfl

theorem lt_pow2 {w x : Nat} (h : x < 2 ^ w) : x < pow2 w := by rw [pow2_eq]; exact h

/-- `BitVec.ofNat`. -/
@[inline] def ofNatF (w x : Nat) : BitVec w :=
  BitVec.ofNatLT (x % pow2 w) (by rw [← pow2_eq]; exact Nat.mod_lt _ (by rw [pow2_eq]; exact Nat.two_pow_pos w))

theorem ofNatF_eq (w x : Nat) : ofNatF w x = BitVec.ofNat w x := by
  apply BitVec.eq_of_toNat_eq; simp [ofNatF, pow2_eq, BitVec.toNat_ofNat]

/-- A constant `v#w`, as the emitter writes it. -/
@[noinline] def lit (w v : Nat) : BitVec w := ofNatF w v

theorem lit_eq (w v : Nat) : lit w v = BitVec.ofNat w v := ofNatF_eq w v

/-- `0#w`, with no arithmetic at all. -/
@[noinline] def zeroF (w : Nat) : BitVec w := BitVec.ofNatLT 0 (Nat.two_pow_pos w)

theorem zeroF_eq (w : Nat) : zeroF w = 0#w := rfl

section
variable {w : Nat}

@[noinline] def addF (a b : BitVec w) : BitVec w := ofNatF w (a.toNat + b.toNat)
@[noinline] def subF (a b : BitVec w) : BitVec w := ofNatF w ((pow2 w - b.toNat) + a.toNat)
@[noinline] def mulF (a b : BitVec w) : BitVec w := ofNatF w (a.toNat * b.toNat)
@[noinline] def negF (a : BitVec w) : BitVec w := ofNatF w (pow2 w - a.toNat)
@[noinline] def notF (a : BitVec w) : BitVec w :=
  BitVec.ofNatLT (pow2 w - 1 - a.toNat) (by rw [pow2_eq]; have := Nat.two_pow_pos w; omega)
@[noinline] def allOnesF (w : Nat) : BitVec w :=
  BitVec.ofNatLT (pow2 w - 1) (by rw [pow2_eq]; have := Nat.two_pow_pos w; omega)

theorem addF_eq (a b : BitVec w) : addF a b = a + b := by
  apply BitVec.eq_of_toNat_eq; simp [addF, ofNatF_eq, BitVec.toNat_ofNat]
theorem subF_eq (a b : BitVec w) : subF a b = a - b := by
  apply BitVec.eq_of_toNat_eq; simp [subF, ofNatF_eq, BitVec.toNat_ofNat, pow2_eq]
theorem mulF_eq (a b : BitVec w) : mulF a b = a * b := by
  apply BitVec.eq_of_toNat_eq; simp [mulF, ofNatF_eq, BitVec.toNat_ofNat]
theorem negF_eq (a : BitVec w) : negF a = -a := by
  apply BitVec.eq_of_toNat_eq; simp [negF, ofNatF_eq, BitVec.toNat_ofNat, BitVec.toNat_neg, pow2_eq]
theorem notF_eq (a : BitVec w) : notF a = ~~~a := by
  apply BitVec.eq_of_toNat_eq; simp [notF, pow2_eq]
theorem allOnesF_eq (w : Nat) : allOnesF w = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq; simp [allOnesF, pow2_eq]

/-- `BitVec.setWidth` (zero extension or truncation). -/
@[noinline] def truncF (v : Nat) (x : BitVec w) : BitVec v :=
  if h : w ≤ v then x.setWidth' h else ofNatF v x.toNat

theorem truncF_eq (v : Nat) (x : BitVec w) : truncF v x = x.setWidth v := by
  unfold truncF BitVec.setWidth; split <;> simp [ofNatF_eq]

/-- `BitVec.extractLsb'`. -/
@[noinline] def sliceF (start len : Nat) (x : BitVec w) : BitVec len := ofNatF len (x.toNat >>> start)

theorem sliceF_eq (start len : Nat) (x : BitVec w) : sliceF start len x = x.extractLsb' start len := by
  apply BitVec.eq_of_toNat_eq; simp [sliceF, ofNatF_eq, BitVec.toNat_ofNat]

theorem cat_toNat {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    hi.toNat * 2 ^ m + lo.toNat = (hi ++ lo).toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt lo.isLt]

/-- `hi ++ lo`. -/
@[noinline] def catF {n m : Nat} (hi : BitVec n) (lo : BitVec m) : BitVec (n + m) :=
  BitVec.ofNatLT (hi.toNat * pow2 m + lo.toNat) (by rw [pow2_eq, cat_toNat]; exact (hi ++ lo).isLt)

theorem catF_eq {n m : Nat} (hi : BitVec n) (lo : BitVec m) : catF hi lo = hi ++ lo := by
  apply BitVec.eq_of_toNat_eq; simp only [catF, BitVec.toNat_ofNatLT, pow2_eq, cat_toNat]

/-- `x <<< k`. -/
@[noinline] def shlF (x : BitVec w) (k : Nat) : BitVec w :=
  if k < w then ofNatF w (x.toNat * pow2 k) else zeroF w

theorem shlF_eq (x : BitVec w) (k : Nat) : shlF x k = x <<< k := by
  unfold shlF; split
  · apply BitVec.eq_of_toNat_eq
    simp [ofNatF_eq, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow2_eq]
  · rw [BitVec.shiftLeft_eq_zero (by omega)]; rfl

/-- `x.signExtend v`. -/
@[noinline] def signExtF (v : Nat) (x : BitVec w) : BitVec v :=
  if h : v ≤ w then truncF v x
  else if hm : x.msb then
    BitVec.ofNatLT (x.toNat + (pow2 v - pow2 w)) (by
      have h1 := x.isLt; have h2 : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow2_eq, pow2_eq]; omega)
  else x.setWidth' (by omega)

theorem signExtF_eq (v : Nat) (x : BitVec w) : signExtF v x = x.signExtend v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  unfold signExtF
  by_cases h : v ≤ w
  · have : 2 ^ v ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) h
    simp [h, truncF_eq, Nat.sub_eq_zero_of_le this]
  · have hw : x.toNat < 2 ^ v :=
      Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    by_cases hm : x.msb
    · simp [h, hm, pow2_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hw]
    · simp [h, hm, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hw]

/-- `x.slt y`, without `toInt`. -/
@[noinline] def sltF (x y : BitVec w) : Bool := (x.msb != y.msb).xor (x.ult y)

theorem sltF_eq (x y : BitVec w) : sltF x y = x.slt y := BitVec.slt_eq_ult.symm

/-- `x.sle y`. -/
@[noinline] def sleF (x y : BitVec w) : Bool := !sltF y x

theorem sleF_eq (x y : BitVec w) : sleF x y = x.sle y := by
  rw [sleF, sltF_eq, BitVec.sle_eq_not_slt]

/-- `x.sshiftRight k`, without `toInt`: shift the complement when negative. -/
@[noinline] def sshrF (x : BitVec w) (k : Nat) : BitVec w :=
  if x.msb then notF (notF x >>> k) else x >>> k

/-- The integer value of `x`: two's complement when `signed`, else unsigned. -/
@[noinline] def toIntF (signed : Bool) (x : BitVec w) : Int :=
  if signed && x.msb then (x.toNat : Int) - (pow2 w : Nat) else (x.toNat : Int)

theorem toIntF_true (x : BitVec w) : toIntF true x = x.toInt := by
  rw [BitVec.toInt_eq_msb_cond]; by_cases h : x.msb <;> simp [toIntF, pow2_eq, h]

theorem toIntF_false (x : BitVec w) : toIntF false x = (x.toNat : Int) := by
  simp [toIntF]

end

/-- `BitVec.ofInt`: the integer modulo `2^y`. -/
@[noinline] def ofIntF (y : Nat) (r : Int) : BitVec y := ofNatF y (r % ((pow2 y : Nat) : Int)).toNat

theorem ofIntF_eq (y : Nat) (r : Int) : ofIntF y r = BitVec.ofInt y r := by
  apply BitVec.eq_of_toNat_eq
  simp only [ofIntF, ofNatF_eq, BitVec.toNat_ofNat, BitVec.toNat_ofInt, pow2_eq]
  have hp := Nat.two_pow_pos y
  have h2 : r % ((2 ^ y : Nat) : Int) < ((2 ^ y : Nat) : Int) := Int.emod_lt_of_pos _ (by omega)
  exact Nat.mod_eq_of_lt (by omega)

/- `simp` rewrites a model's fast primitives to the core `BitVec` operations. -/
attribute [simp] ofNatF_eq lit_eq zeroF_eq addF_eq subF_eq mulF_eq negF_eq notF_eq allOnesF_eq truncF_eq
  sliceF_eq catF_eq shlF_eq signExtF_eq sltF_eq sleF_eq toIntF_true toIntF_false ofIntF_eq

/-! ## Extension -/

/-- Extend or truncate to width `w`, sign-extending when `signed`. -/
@[inline] def ext (signed : Bool) (w : Nat) {n : Nat} (x : BitVec n) : BitVec w :=
  if signed then signExtF w x else truncF w x

/-- A Boolean as a `y`-bit vector (0 or 1). -/
@[noinline] def ofBool (y : Nat) (b : Bool) : BitVec y := truncF y (BitVec.ofBool b)

@[inline] def isZero {n : Nat} (x : BitVec n) : Bool := x.toNat == 0

/-! ## Unary and bitwise -/

@[noinline] def not (s : Bool) (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := notF (ext s y a)
@[noinline] def pos (s : Bool) (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := ext s y a
@[noinline] def neg (s : Bool) (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := negF (ext s y a)

@[noinline] def and (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ext s y a &&& ext s y b
@[noinline] def or (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ext s y a ||| ext s y b
@[noinline] def xor (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ext s y a ^^^ ext s y b
@[noinline] def xnor (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  notF (ext s y a ^^^ ext s y b)

/-! ## Reductions and logic (1-bit results, zero-extended to `y`) -/

/-- Parity of the bits of `a`. -/
def parity {n : Nat} (a : BitVec n) : Bool :=
  Nat.fold n (fun i _ acc => acc ^^ a.getLsbD i) false

@[noinline] def reduceAnd (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := ofBool y (a == allOnesF n)
@[noinline] def reduceOr (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := ofBool y !(isZero a)
@[noinline] def reduceBool (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := ofBool y !(isZero a)
@[noinline] def reduceXor (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := ofBool y (parity a)
@[noinline] def reduceXnor (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := ofBool y !(parity a)

@[noinline] def logicNot (y : Nat) {n : Nat} (a : BitVec n) : BitVec y := ofBool y (isZero a)
@[noinline] def logicAnd (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofBool y (!(isZero a) && !(isZero b))
@[noinline] def logicOr (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofBool y (!(isZero a) || !(isZero b))

/-! ## Arithmetic (modulo `2^y`, so extending first is exact) -/

@[noinline] def add (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  addF (ext s y a) (ext s y b)
@[noinline] def sub (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  subF (ext s y a) (ext s y b)
@[noinline] def mul (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  mulF (ext s y a) (ext s y b)

/-! ## Division, modulo, power

Yosys computes these on the full-precision integer values of `A` and `B`
(two's complement when signed) and truncates the result to `y` bits
(`const_div`, `const_mod`, `const_divfloor`, `const_modfloor`, `const_pow`). -/

/-- `$div`: quotient rounded toward zero. Division by zero is `x` in Yosys;
**x-choice: 0** (`Int.tdiv _ 0 = 0`). -/
@[noinline] def div (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofIntF y (Int.tdiv (toIntF s a) (toIntF s b))

/-- `$mod`: remainder with the sign of `A`. Modulo zero is `x`; **x-choice: `A`**
(`Int.tmod a 0 = a`). -/
@[noinline] def mod (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofIntF y (Int.tmod (toIntF s a) (toIntF s b))

/-- `$divfloor`: quotient rounded toward negative infinity. **x-choice on zero: 0**. -/
@[noinline] def divfloor (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofIntF y (Int.fdiv (toIntF s a) (toIntF s b))

/-- `$modfloor`: remainder with the sign of `B`. **x-choice on zero: `A`**. -/
@[noinline] def modfloor (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofIntF y (Int.fmod (toIntF s a) (toIntF s b))

/-- `b ^ e % m` by square and multiply; `fuel` bounds the bits of `e`. -/
def powMod (m : Nat) : (fuel b e acc : Nat) → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => powMod m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- `$pow`: `A ** B`, signedness per operand (Verilog's exponent is self-determined).
A negative exponent gives 1 for `A = 1`, ±1 for `A = -1`, and 0 otherwise; for
`A = 0` Verilog gives `x`, **x-choice: 0**. -/
@[noinline] def pow (sa sb : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  let x := toIntF sa a
  let e := toIntF sb b
  if e < 0 then
    if x = 1 then ofIntF y 1
    else if x = -1 then ofIntF y (if e % 2 = 0 then 1 else -1)
    else zeroF y
  else
    let md := pow2 y
    ofNatF y (powMod md m (x % (md : Int)).toNat e.toNat (1 % md))

/-! ## Comparisons (operands extended to the wider width) -/

@[noinline] def lt (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  let x := ext s (max n m) a; let z := ext s (max n m) b
  ofBool y (if s then sltF x z else x.ult z)
@[noinline] def le (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  let x := ext s (max n m) a; let z := ext s (max n m) b
  ofBool y (if s then sleF x z else x.ule z)
@[noinline] def gt (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  lt s y b a
@[noinline] def ge (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  le s y b a
@[noinline] def eq (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofBool y (ext s (max n m) a == ext s (max n m) b)
@[noinline] def ne (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  ofBool y (ext s (max n m) a != ext s (max n m) b)

/-! ## Shifts

Shift amounts at or past the operand width shift everything out. -/

/-- Logical right shift by `k`. -/
@[inline] def shrN {w : Nat} (x : BitVec w) (k : Nat) : BitVec w := x >>> k

/-- `$shl`, `$sshl`: `A` extended to `y` (signed if `s`), then shifted left by unsigned `B`. -/
@[noinline] def shl (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  shlF (ext s y a) b.toNat
@[noinline] def sshl (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  shl s y a b

/-- `$shr`: `A` extended to `max y n` (signed if `s`), logical shift, truncate to `y`. -/
@[noinline] def shr (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  truncF y (ext s (max y n) a >>> b.toNat)

/-- `$sshr`: arithmetic when `A` is signed, otherwise `$shr`. -/
@[noinline] def sshr (s : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  if s then truncF y (sshrF (ext true (max y n) a) b.toNat) else shr false y a b

/-- `$shift`: `A` extended to `max y n` (signed if `s`), shifted right by `B`
(signed if `sb`; a negative `B` shifts left); vacated bits are 0. -/
@[noinline] def shift (s sb : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  let x := ext s (max y n) a
  if sb && b.msb then truncF y (shlF x (negF b).toNat) else truncF y (x >>> b.toNat)

/-- `$shiftx`: like `$shift` with no extension of `A`. Bits shifted in from
outside `A` are `x` in Yosys; **x-choice: 0**. -/
@[noinline] def shiftx (sb : Bool) (y : Nat) {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec y :=
  let x := truncF (max y n) a
  if sb && b.msb then truncF y (shlF x (negF b).toNat) else truncF y (x >>> b.toNat)

/-! ## Multiplexers -/

/-- `$mux`: `S = 1` selects `B`. -/
@[noinline] def mux {w : Nat} (a b : BitVec w) (sel : BitVec 1) : BitVec w :=
  if sel.getLsbD 0 then b else a

/-- `$bwmux`: per-bit select. -/
@[noinline] def bwmux {w : Nat} (a b sel : BitVec w) : BitVec w := (a &&& notF sel) ||| (b &&& sel)

/-- `$pmux`: `A` when no select bit is set, otherwise the `B` slice of the set
bit. With more than one bit set Yosys gives `x`; **x-choice: the OR of the
selected slices** (what Yosys's own `pmux` techmap computes). -/
@[noinline] def pmux (w : Nat) {m n : Nat} (a : BitVec w) (b : BitVec m) (sel : BitVec n) : BitVec w :=
  if isZero sel then a
  else Nat.fold n (fun i _ acc => if sel.getLsbD i then acc ||| sliceF (i * w) w b else acc) (zeroF w)

/-- `$bmux`: the `w`-bit slice of `A` selected by `S`. -/
@[noinline] def bmux (w : Nat) {m n : Nat} (a : BitVec m) (sel : BitVec n) : BitVec w :=
  sliceF (sel.toNat * w) w a

/-- `$demux`: `A` placed in slice `S` of a zero `y`-bit vector. -/
@[noinline] def demux (y : Nat) {w n : Nat} (a : BitVec w) (sel : BitVec n) : BitVec y :=
  shlF (truncF y a) (sel.toNat * w)

/-! ## Lookup tables and sums of products (from technology mapping) -/

/-- `$lut`: bit `A` of the `LUT` parameter. -/
@[noinline] def lut (y : Nat) (table : Nat) {n : Nat} (a : BitVec n) : BitVec y :=
  ofBool y (table.testBit a.toNat)

/-- `$sop`: OR over `depth` product terms. In term `i`, bit `2*width*i + 2*j` of
`TABLE` asks for `A[j] = 0` and bit `2*width*i + 2*j + 1` for `A[j] = 1`. -/
@[noinline] def sop (y : Nat) (width depth table : Nat) {n : Nat} (a : BitVec n) : BitVec y :=
  ofBool y (Nat.fold depth (fun i _ acc => acc ||
    Nat.fold width (fun j _ ok => ok &&
      !(table.testBit (2 * width * i + 2 * j) && a.getLsbD j) &&
      !(table.testBit (2 * width * i + 2 * j + 1) && !a.getLsbD j)) true) false)

/-! ## Registers -/

/-- An asynchronous reset at cycle level: `rv` while `rst` is at polarity `pol`, else `x`.
Used both for a `$adff`'s visible value (`x` = the stored value) and for its
next value (`x` = `D`). -/
@[noinline] def arst {w : Nat} (pol : Bool) (rst : BitVec 1) (rv x : BitVec w) : BitVec w :=
  if rst.getLsbD 0 == pol then rv else x

/-! ## Memories (`$mem_v2`)

A memory is an `Array` of words, indexed from the cell's `OFFSET`. -/

/-- Read the word at `addr`. Out of range is `x` in Yosys; **x-choice: 0**. -/
@[noinline] def memRead {w k : Nat} (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k) :
    BitVec w :=
  if offset ≤ addr.toNat then mem.getD (addr.toNat - offset) (zeroF w) else zeroF w

/-- Write `data` at `addr` under the per-bit enable `en`. Out of range is a no-op. -/
@[noinline] def memWrite {w k : Nat} (mem : Array (BitVec w)) (offset : Nat) (addr : BitVec k)
    (data en : BitVec w) : Array (BitVec w) :=
  if isZero en || addr.toNat < offset then mem
  else mem.modify (addr.toNat - offset) (fun old => (old &&& notF en) ||| (data &&& en))

/-! ## Spot checks -/

example : add false 4 (15#4) (1#4) = 0#4 := by decide
example : add true 8 (0xF#4) (1#4) = 0#8 := by decide          -- -1 + 1, sign-extended
example : lt true 1 (0xF#4) (0#4) = 1#1 := by decide           -- -1 < 0
example : lt false 1 (0xF#4) (0#4) = 0#1 := by decide
example : sshr true 4 (0x8#4) (2#2) = 0xE#4 := by decide
example : shr true 4 (0x8#4) (2#2) = 0x2#4 := by decide
example : shift false true 4 (0x1#4) (0xF#4) = 0x2#4 := by decide  -- B = -1 shifts left
example : shiftx false 2 (0b1011#4) (3#2) = 0b01#2 := by decide
example : shl false 4 (1#4) (0xFFFF#16) = 0#4 := by decide
example : pmux 2 (3#2) (0b0110#4) (0b00#2) = 3#2 := by decide
example : pmux 2 (3#2) (0b0110#4) (0b10#2) = 1#2 := by decide
example : bmux 2 (0b11100100#8) (2#2) = 0b10#2 := by decide
example : reduceXor 1 (0b0111#4) = 1#1 := by decide
example : not true 8 (0x5#4) = 0xFA#8 := by decide               -- ~(sign-extended 0101)
example : neg false 4 (1#4) = 0xF#4 := by decide
example : div true 4 (0x9#4) (2#4) = 0xD#4 := by decide              -- -7 / 2 = -3
example : mod true 4 (0x9#4) (2#4) = 0xF#4 := by decide              -- -7 % 2 = -1
example : divfloor true 4 (0x9#4) (2#4) = 0xC#4 := by decide         -- floor(-7 / 2) = -4
example : modfloor true 4 (0x9#4) (2#4) = 0x1#4 := by decide         -- -7 mod 2 = 1
example : div false 4 (0x9#4) (0#4) = 0#4 := by decide
example : mod false 4 (0x9#4) (0#4) = 0x9#4 := by decide
example : pow false false 8 (3#4) (4#3) = 81#8 := by decide
example : pow true true 4 (0xF#4) (0x5#3) = 0xF#4 := by decide        -- (-1) ** (-3) = -1
example : pow false true 4 (2#4) (0x7#3) = 0#4 := by decide           -- 2 ** (-1) = 0
example : pow false false 4 (0#4) (0#3) = 1#4 := by decide
-- An unsigned all-ones base is 3, not -1: a negative power is 0 (IEEE 1800
-- Table 11-4, Yosys `simlib.v`). iverilog gives -1 here, and Yosys `eval`
-- treats the exponent as unsigned; the model follows the standard.
example : pow false true 2 (3#2) (3#2) = 0#2 := by decide
example : lut 1 0b0110 (0b01#2) = 1#1 := by decide
example : sop 1 2 1 0b0110 (0b01#2) = 1#1 := by decide                -- a0 & !a1
example : sop 1 2 1 0b0110 (0b11#2) = 0#1 := by decide

end ASIClib.Cells
