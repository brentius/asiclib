/-!
# The scenario kit: reusable stimulus pieces and output predicates

`Stim` builds input-waveform pieces as lists of `Nat` levels or words (place
them into the design's input type with a `map`). `Expect` builds the Bool
predicates (`okL`) on output samples, generic over the output type through
selector functions `sel : O → Nat` that pick one pin or bus out of a sample.

Nothing here is trusted: a wrong predicate makes the check return `false`, and
the statement of an instance theorem shows the predicate it proves. Functions
walk the sample list once where they can, since checks evaluate them under
`native_decide` for every parameter.

Adapted from Metronome's `E2E/Kit.lean` with the pin-specific parts removed.
-/

set_option autoImplicit false

namespace ASIClib

namespace Stim

/-- A symmetric clock on bit `clkBit` with data on bit `dataBit`, one bit per
period, data changing while the clock is low (SPI mode 0/1, PS/2-style device
clock, ...): `half` cycles low then `half` high per bit; `idleHigh` inverts
the clock. -/
def clocked (clkBit dataBit half : Nat) (bits : List Nat) (idleHigh : Bool := false) : List Nat :=
  let ck (lvl : Nat) : Nat := if idleHigh then 1 - lvl else lvl
  bits.flatMap fun b =>
    List.replicate half ((ck 0 <<< clkBit) ||| (b <<< dataBit)) ++
      List.replicate half ((ck 1 <<< clkBit) ||| (b <<< dataBit))

/-- A UART frame on one bit at a fixed number of cycles per bit (idle high):
start, `n` data bits LSB first, `stop` stop bits. Values are bit levels. -/
def uartBits (n cyclesPerBit b : Nat) (stop : Nat := 1) : List Nat :=
  ((0 :: (List.range n).map (fun i => (b >>> i) &&& 1)) ++ List.replicate stop 1).flatMap
    (List.replicate cyclesPerBit)

/-- `n` copies of the same input. -/
def hold {I : Type} (n : Nat) (i : I) : List I := List.replicate n i

end Stim

namespace Expect

variable {O : Type}

/-- Bit `i` of a word. -/
def bit (i : Nat) (w : Nat) : Nat := (w >>> i) &&& 1

/-! ## Level runs -/

/-- `segs sel runs rest samples`: the selected value holds each `(level,
length)` run in turn, then `rest` to the end. -/
def segs (sel : O → Nat) : List (Nat × Nat) → Nat → List O → Bool
  | [], rest, ps => ps.all (fun p => sel p == rest)
  | (lvl, len) :: rs, rest, ps =>
      (ps.take len).all (fun p => sel p == lvl) && segs sel rs rest (ps.drop len)

/-- The offset of the first sample (within `fuel`) whose selected value
differs from `lvl`. -/
def firstChange (sel : O → Nat) (lvl : Nat) : Nat → List O → Nat → Option Nat
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | k + 1, p :: ps, j => if sel p != lvl then some j else firstChange sel lvl k ps (j + 1)

/-- The length-`k` windows of a periodic timing pattern, one per rotation
(e.g. the beat lengths of a fractional baud generator). -/
def rotations (pat : List Nat) (k : Nat) : List (List Nat) :=
  (List.range pat.length).map fun r => (List.range k).map fun i => pat.getD ((r + i) % pat.length) 0

/-- **An asynchronous frame.** The selected value holds `idleLvl` from cycle
`settle` until it changes, within `wait` cycles; from that cycle it carries
`levels` with the run lengths of one of the allowed `timings`, the frame fits
inside the trace, and the value then holds `idleLvl` to the end. -/
def asyncFrame (sel : O → Nat) (idleLvl settle wait : Nat) (levels : List Nat)
    (timings : List (List Nat)) (samples : List O) : Bool :=
  match firstChange sel idleLvl wait (samples.drop settle) 0 with
  | none => false
  | some j =>
    let t0 := settle + j
    let rest := samples.drop t0
    timings.any fun ds =>
      decide (ds.length = levels.length) && decide (t0 + ds.sum ≤ samples.length) &&
        segs sel (levels.zip ds) idleLvl rest

/-- The levels of a UART frame, `n` data bits LSB first: start bit low, data,
`stop` stop bits high. -/
def uartLevels (n b : Nat) (stop : Nat := 1) : List Nat :=
  0 :: (List.range n).map (fun i => (b >>> i) &&& 1) ++ List.replicate stop 1

/-! ## Sampling and packing -/

/-- **Synchronous sampling.** The selected value at each of the given cycles
(`0` past the end of the trace). -/
def sampleAt (sel : O → Nat) (cycles : List Nat) (samples : List O) : List Nat :=
  cycles.map fun c => (samples[c]?.map sel).getD 0

/-- The bits of `bs`, each byte MSB first. -/
def bitsMsb (bs : List Nat) : List Nat :=
  bs.flatMap fun b => (List.range 8).map fun i => (b >>> (7 - i)) &&& 1

/-- The bits of `bs`, each byte LSB first. -/
def bitsLsb (bs : List Nat) : List Nat :=
  bs.flatMap fun b => (List.range 8).map fun i => (b >>> i) &&& 1

/-- Pack bits into bytes, MSB first (a trailing partial byte is dropped). -/
def packMsb (bs : List Nat) : List Nat :=
  (List.range (bs.length / 8)).map fun j => ((bs.drop (8 * j)).take 8).foldl (fun acc b => acc * 2 + b) 0

/-- Pack bits into bytes, LSB first (a trailing partial byte is dropped). -/
def packLsb (bs : List Nat) : List Nat :=
  (List.range (bs.length / 8)).map fun j => ((bs.drop (8 * j)).take 8).foldr (fun b acc => acc * 2 + b) 0

/-! ## Reference waveforms and receivers -/

/-- **Golden waveform.** The selected value equals `ref n` at every cycle `n`
in `[lo, hi)` (and the trace reaches `hi`). -/
def wave (sel : O → Nat) (ref : Nat → Nat) (lo hi : Nat) (samples : List O) : Bool :=
  let rec go (n : Nat) : List O → Bool
    | [] => decide (hi ≤ n)
    | p :: ps => if n < hi then (decide (n < lo) || sel p == ref n) && go (n + 1) ps else true
  go 0 samples

/-- The Manchester reference: before `cell0` the level `pre`; then cells of
`2 * half` cycles, cell `c` carrying bit `bits[c]` (`lead` extra leading cells
of bit 0 first, `after` past the end) as the bit in the first half and its
complement in the second (`invert` swaps the halves, for the IEEE 802.3 vs
G.E. Thomas conventions). -/
def manchester (cell0 half lead : Nat) (bits : List Nat) (pre : Nat := 0) (after : Nat := 0)
    (invert : Bool := false) (n : Nat) : Nat :=
  if n < cell0 then pre
  else
    let j := (n - cell0) / half
    let cell := j / 2
    let bit := if cell < lead then 0 else bits.getD (cell - lead) after
    let v := bit ^^^ (j % 2)
    if invert then 1 - v else v

/-- The cycles at which the selected value changes from `fromLvl` to another
level (`fromLvl = 0` on a 1-bit signal: rising edges). -/
def edges (sel : O → Nat) (fromLvl : Nat) (samples : List O) : List Nat :=
  let rec go (n : Nat) (prev : Nat) : List O → List Nat
    | [] => []
    | p :: ps =>
        let v := sel p
        (if prev == fromLvl && v != fromLvl then [n] else []) ++ go (n + 1) v ps
  match samples with
  | [] => []
  | p :: ps => go 1 (sel p) ps

/-- **A receiver for a design-driven clock** (SPI controller, I2C, PS/2 host,
...): the data value at each edge of the clock, offset by `delay` cycles. -/
def sampleOnEdges (clk data : O → Nat) (fromLvl : Nat) (samples : List O) (delay : Nat := 0) :
    List Nat :=
  sampleAt data ((edges clk fromLvl samples).map (· + delay)) samples

/-- The level of an open-drain line: `0` when the design drives it low (`oe`
set, `out` clear), `1` otherwise (pulled up). -/
def openDrain (outSel oeSel : O → Nat) (p : O) : Nat :=
  if oeSel p == 1 && outSel p == 0 then 0 else 1

end Expect

end ASIClib
