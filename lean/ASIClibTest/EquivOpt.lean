import ASIClib.Cells
import ASIClib.Equiv
import ASIClib.Invariant

/-!
# `cells_norm`, `cone_norm_close` and `apply_cutpoints`

Small goals of the shapes generated equivalence and invariant proofs meet:
`cone_norm_close` must close them without `bv_decide`, and `apply_cutpoints`
must replace a gate-level cone by its RTL cutpoint and generalize it, keeping
invariant hypotheses usable.
-/

set_option autoImplicit false

namespace ASIClibTest.EquivOpt

open ASIClib ASIClib.Cells

/-! ## `cone_norm_close` -/

section Norm
variable {w : Nat}

-- complements
example (x : BitVec w) : ~~~(~~~x) = x := by cone_norm_close
example (b : Bool) : (!(!b)) = b := by cone_norm_close
example (x y : BitVec w) : (~~~x == ~~~y) = (x == y) := by cone_norm_close
example : ~~~(0#1) = 1#1 := by cone_norm_close
example : ~~~(0#w) = BitVec.allOnes w := by cone_norm_close
example : ~~~(~~~(BitVec.allOnes w)) = ~~~(~~~(~~~(0#w))) := by cone_norm_close

-- bitwise identities
example (x : BitVec w) : (x &&& x) ||| 0#w = x ^^^ (x ^^^ x) := by cone_norm_close
example (x : BitVec w) : x &&& BitVec.allOnes w = BitVec.allOnes w &&& (x ||| x) := by cone_norm_close
example (x : BitVec w) : (x &&& ~~~x) ||| (~~~x ||| x) = BitVec.allOnes w := by cone_norm_close
example (x : BitVec w) : x ^^^ BitVec.allOnes w = ~~~x := by cone_norm_close
example (x y : BitVec w) : (x ||| BitVec.allOnes w) &&& y = y := by cone_norm_close
example (x : BitVec 1) : x ||| BitVec.allOnes 1 = 1#1 := by cone_norm_close
example (x : BitVec 1) : (x ^^^ BitVec.allOnes 1) &&& BitVec.allOnes 1 = ~~~x := by cone_norm_close
example (x y : BitVec w) : ~~~x ^^^ ~~~y = x ^^^ y := by cone_norm_close

-- arithmetic and widths
example (x y : BitVec w) : (x + 0#w) * 1#w - (y - y) = -(-x) := by cone_norm_close
example (x : BitVec 8) : (x.setWidth 8).extractLsb' 0 8 = 0#8 + x := by cone_norm_close
example (x y : BitVec 8) :
    (x &&& y).extractLsb' 2 3 = x.extractLsb' 2 3 &&& y.extractLsb' 2 3 := by cone_norm_close

-- AC normalisation
example (a b c : BitVec w) : (a &&& b) ||| c = c ||| (b &&& a) := by cone_norm_close
example (a b c : BitVec w) : a ^^^ (b ^^^ c) = (c ^^^ a) ^^^ b := by cone_norm_close
example (a b c : BitVec w) : a + b * c = c * b + a := by cone_norm_close

-- 1-bit `BitVec` / `Bool` bridges
example (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by cone_norm_close
example (x : BitVec 1) : BitVec.ofBool (x.getLsbD 0) = x := by cone_norm_close
example (x : BitVec 1) : (x == 1#1) = !(x == 0#1) := by cone_norm_close
example (x : BitVec 1) : (x != 0#1) = !(x != 1#1) := by cone_norm_close
example (x y : BitVec 1) : (if (x &&& y).getLsbD 0 then 1#1 else 0#1) = y &&& x := by
  cone_norm_close
example (x y : BitVec 1) : (if (x ^^^ ~~~y).getLsbD 0 then 0#1 else 1#1) = x ^^^ y := by
  cone_norm_close
example (x y : BitVec 1) :
    ((x ||| y).getLsbD 0 == true) = (x.getLsbD 0 || y.getLsbD 0) := by cone_norm_close

-- `if` / mux / clock gate
example (c : Bool) (a b : BitVec w) : (if !c then a else b) = if c then b else a := by cone_norm_close
example (c : Bool) (a b : BitVec w) : (if (c == false) then a else b) = if !c then a else b := by
  cone_norm_close
example (c : Bool) (a b d : BitVec w) :
    (if c then (if c then a else b) else (if c then d else b)) = if c then a else b := by
  cone_norm_close
example (e1 e2 : Bool) (d q : BitVec w) :
    (if e1 then d else (if e2 then d else q)) = if (e1 || e2) then d else q := by cone_norm_close
example (g e : Bool) (d q : BitVec w) :
    (if g then (if e then d else q) else q) = if (g && e) then d else q := by cone_norm_close
example (b : Bool) : (true && b || false) = (b && b && true) := by cone_norm_close

-- `Cells`-level goals: `cells_simp` first
example (a b : BitVec 4) : and false 4 a b = and false 4 b a := by cells_simp; cone_norm_close
example (a : BitVec 4) : notF (notF a) = a := by cells_simp; cone_norm_close
example (x : BitVec 1) (d q : BitVec 4) :
    mux q d (notF (notF x)) = (if x.getLsbD 0 then d else q) := by cells_simp; cone_norm_close
example (en1 en2 : BitVec 1) (d q : BitVec 4) :
    mux (mux q d en2) d en1 = mux q d (or false 1 en1 en2) := by cells_simp; cone_norm_close
example (a : BitVec 4) : xor false 4 a (zeroF 4) = add false 4 (zeroF 4) a := by
  cells_simp; cone_norm_close

-- `cone_norm_close` fails (and `first` backtracks) on what it cannot close
example (a b : BitVec 4) : (a ||| b) &&& a = a := by
  fail_if_success cone_norm_close
  bv_decide
example (a b : BitVec 4) : (a + b) - b = a := by
  fail_if_success cone_norm_close
  bv_decide

-- `cone_eq` handles core bit-vector goals where `cells_simp` makes no progress
example (a b : BitVec 4) : a &&& b = b &&& a := by cone_eq
example (a b : BitVec 4) : (a ||| (a &&& b)) = a := by cone_eq

-- `cells_norm` complement identities on 1-bit `getLsbD`
example (x : BitVec 1) : (x &&& ~~~x).getLsbD 0 = false := by cone_norm_close
example (x : BitVec 1) : (x ||| ~~~x).getLsbD 0 = true := by cone_norm_close

-- `cone_eq` still falls through to `bv_decide`
example (a b : BitVec 4) : add false 4 a b - b = a := by cone_eq

end Norm

/-! ## `inv_decide` and invariant conjuncts -/

-- `inv_init`-style ground goals
example : ((0#2 == 0#2) && !(BitVec.ofBool false).getLsbD 0) = true := by inv_decide
example : (isZero (lit 4 0) && (lit 4 3 == 3#4)) = true := by inv_decide
example : (eq false 1 (zeroF 2) (lit 2 0) == 1#1) = true := by inv_decide

example (c0 c1 c2 c3 : Bool) (h : (c0 && c1 && c2 && c3) = true) :
    c0 = true ∧ c1 = true ∧ c2 = true ∧ c3 = true :=
  ⟨bool_and_left (bool_and_left (bool_and_left h)), bool_and_right (bool_and_left (bool_and_left h)),
    bool_and_right (bool_and_left h), bool_and_right h⟩

/-! ## `apply_cutpoints` -/

structure S where
  a : BitVec 1
  b : BitVec 1
  c : BitVec 1
  x : BitVec 2
  d : BitVec 4
  q : BitVec 4

structure I where
  u : BitVec 4
  v : BitVec 4

/-- RTL cutpoints: kept folded (atoms) on the RTL side. -/
def rtlX (s : S) : BitVec 1 := s.a &&& s.b
def rtlY (s : S) : BitVec 1 := rtlX s ||| s.c
def rtlWord (_s : S) (i : I) : BitVec 4 := i.u + i.v

/-- The gate-level cones of the same signals. -/
def gateX (s : S) : BitVec 1 := notF (or false 1 (notF s.a) (notF s.b))
def gateNX (s : S) : BitVec 1 := or false 1 (notF s.a) (notF s.b)
def gateY (s : S) : BitVec 1 := notF (and false 1 (notF (gateX s)) (notF s.c))

/-- (a) 1-bit cutpoint. -/
def gateOutA (s : S) : BitVec 1 := xor false 1 (gateX s) s.c
def rtlOutA (s : S) : BitVec 1 := rtlX s ^^^ s.c

example (s : S) (h : gateX s = rtlX s) : gateOutA s = rtlOutA s := by
  apply_cutpoints [gateOutA, rtlOutA, gateX] [h]
  fail_if_success have := h
  cone_eq

/-- (b) inverted cutpoint, as `notF` and as `~~~`. -/
def gateOutB (s : S) : BitVec 1 := and false 1 (gateNX s) s.c
def rtlOutB (s : S) : BitVec 1 := ~~~(rtlX s) &&& s.c

example (s : S) (h : gateNX s = notF (rtlX s)) : gateOutB s = rtlOutB s := by
  apply_cutpoints [gateOutB, rtlOutB, gateNX] [h]
  cone_eq

example (s : S) (h : gateNX s = ~~~(rtlX s)) : gateOutB s = rtlOutB s := by
  apply_cutpoints [gateOutB, rtlOutB, gateNX] [h]
  cone_eq

/-- (c) chained cutpoints: `gateY`'s cone contains `gateX`'s. -/
def gateOutC (s : S) : BitVec 1 := or false 1 (gateY s) (and false 1 (gateX s) s.a)
def rtlOutC (s : S) : BitVec 1 := rtlY s ||| (rtlX s &&& s.a)

example (s : S) (hx : gateX s = rtlX s) (hy : gateY s = rtlY s) : gateOutC s = rtlOutC s := by
  apply_cutpoints [gateOutC, rtlOutC, gateX, gateY] [hx, hy]
  cone_eq

-- either order
example (s : S) (hx : gateX s = rtlX s) (hy : gateY s = rtlY s) : gateOutC s = rtlOutC s := by
  apply_cutpoints [gateOutC, rtlOutC, gateX, gateY] [hy, hx]
  cone_eq

/-- (d) a word cutpoint: the bits of a ripple-carry adder against `rtlWord`. -/
def fa (a b c : BitVec 1) : BitVec 1 × BitVec 1 :=
  (xor false 1 (xor false 1 a b) c, or false 1 (and false 1 a b) (and false 1 c (xor false 1 a b)))
def gateSum (i : I) : BitVec 4 :=
  let r0 := fa (sliceF 0 1 i.u) (sliceF 0 1 i.v) 0#1
  let r1 := fa (sliceF 1 1 i.u) (sliceF 1 1 i.v) r0.2
  let r2 := fa (sliceF 2 1 i.u) (sliceF 2 1 i.v) r1.2
  let r3 := fa (sliceF 3 1 i.u) (sliceF 3 1 i.v) r2.2
  catF (catF (catF r3.1 r2.1) r1.1) r0.1
def gateBit (k : Nat) (i : I) : BitVec 1 := sliceF k 1 (gateSum i)
def gateOutD (s : S) (i : I) : BitVec 4 :=
  catF (catF (catF (gateBit 3 i) (gateBit 2 i)) (gateBit 1 i)) (gateBit 0 i) ^^^ s.d
def rtlOutD (s : S) (i : I) : BitVec 4 := rtlWord s i ^^^ s.d

example (s : S) (i : I)
    (h0 : gateBit 0 i = sliceF 0 1 (rtlWord s i)) (h1 : gateBit 1 i = sliceF 1 1 (rtlWord s i))
    (h2 : gateBit 2 i = sliceF 2 1 (rtlWord s i)) (h3 : gateBit 3 i = sliceF 3 1 (rtlWord s i)) :
    gateOutD s i = rtlOutD s i := by
  apply_cutpoints [gateOutD, rtlOutD, gateBit] [h0, h1, h2, h3] generalizing [rtlWord s i]
  fail_if_success have := h0
  cone_eq

/-- (e) a cutpoint next to a filtered invariant hypothesis: the gate-level
register loads under `en && x = 0`, which the invariant makes `en`. -/
def gateNext (s : S) : BitVec 4 := mux s.q s.d (and false 1 (gateX s) (logicNot 1 s.x))
def rtlNext (s : S) : BitVec 4 := if (rtlX s).getLsbD 0 then s.d else s.q

example (s : S) (hc : (s.x == 0#2) = true) (h : gateX s = rtlX s) : gateNext s = rtlNext s := by
  apply_cutpoints [gateNext, rtlNext, gateX] [h]
  cone_eq_inv

-- the same with the invariant as one conjunct of a larger one
example (s : S) (hinv : ((s.x == 0#2) && (s.q != 0#4)) = true) (h : gateX s = rtlX s) :
    gateNext s = rtlNext s := by
  have hc := bool_and_left hinv
  clear hinv
  apply_cutpoints [gateNext, rtlNext, gateX] [h]
  cone_eq_inv

end ASIClibTest.EquivOpt
