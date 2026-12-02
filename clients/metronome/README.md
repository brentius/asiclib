# Metronome as an ASIClib client (M7)

Metronome is the beat-synchronous protocol engine (`github.com/brentius/metronome`).
`Adapter.lean` is the earlier sketch relating its hand-written Lean proofs to
ASIClib's `System`/`BoundedRefines`.

| File | What |
|---|---|
| `metronome.toml` | v4.0 (branch `metronome-v4.0`, the checkout in `projects/jane street comp`): simulation view, behavioural SRAMs, behavioural latch and clock-gate cells |
| `metronome_v2_gl.toml` | v2 (`tt-gds/v2-stock-20261115`, commit 5b628ee) RTL against the LibreLane netlist of that Tiny Tapeout GDS run, on IHP `sg13cmos5l` cells. The RTL is exported from git into `../../.work/met2/src` (one `git show` per file in `src/`) |

## Results (2026-11-28)

| Step | Result |
|---|---|
| `asiclib inventory metronome.toml` | ready: 2,112 `$adlatch` on 284 `cfg_lgcp_beh` clock gates (registers on gated clocks, M6), 251 flops, 3 memories (512 × 32, 2 × 256 × 64), 3,513 state bits |
| `asiclib difftest metronome.toml --cycles 400 --reset-cycles 4` | **AGREE** with iverilog on all outputs (24 x bits before reset) |
| `metronome_v2_gl.toml`: both models build | RTL 2,084 latches + 229 flops; netlist 3,157 state bits (`dlhrq` latches from the Liberty `latch` group, `lgcp` declared as a clock gate, SRAM macros as blackboxes on both sides) |
| state matching | 3,112 of 3,157 netlist flops match an RTL bit by name; **45 do not**: LibreLane moved registers through ROM lookups (`grp[k] = DG_MAP[c_dst[k]]` is a wire in the RTL and a flop in the netlist), so they are functions of RTL state, not RTL bits |
| state matching with RTL expressions | all 3,157 matched: 3,127 RTL register bits and 30 RTL expressions (the ROM-retimed flops) |
| `rtl_eq_netlist` | **FAILED** in Lean (63 min, stopped at 100 errors). Diagnosis below |

**Why the November 28 proof failed.** `bv_decide` reported potentially
spurious counterexamples. The failures exposed two issues:

1. Tactic: the ROM lookups are `$shiftx` on a 320-bit constant, which `cells_simp` turned
   into `setWidth (max 5 320)`, a width `bv_decide` cannot bit-blast. Separately, a `$pmux` on the RTL
   side faced plain gates on the netlist side. Both are fixed: `Cells.shiftx_free`, and `cone_eq`
   now falls back to unrolling `$pmux`.
2. The statement: the step lemmas quantify over *all* RTL states, but synthesis made the netlist
   equal to the RTL only on *reachable* states. It merged two identical reset synchronisers
   (top `rst_m`/`rst_q` and `u_cfg.rst_m`/`rst_s`), and it re-encoded the host FSM `u_host.st` as
   one-hot while keeping the RTL bit names (`FSM_RECODE` in the LibreLane log). The fix,
   register-correspondence invariants and decoder state maps, is implemented.

## Rerun the v2 proof

From the repository root, export the v2 RTL and point the design file at the
matching LibreLane netlist and Liberty library. Generate the directed trace,
then run the netlist check.

```text
python clients/metronome/v2_spi_stimulus.py .work/met2/spi_stimulus.txt
asiclib netlist clients/metronome/metronome_v2_gl.toml --workdir .work/met2-proof
```

The trace sends valid SPI reads and writes and an invalid command so matching
sees the host FSM and several configuration registers change. The generated
Lean theorem still quantifies over every input stream. An earlier random trace
left several candidate flop correspondences indistinguishable.

## November 30 proof diagnosis

The directed run proposed a complete map for 3,157 netlist flops and Lean
checked four candidate invariant clauses. One step witness satisfied those
clauses and made RTL set `fl[12]` while the mapped netlist held it clear.
Both cores' thread indices are below six in a second witness. Lean proved
these bounds inductive, and replaying that witness reproduced the disagreement.

The map had assigned the 30 retimed `grp` bits to unrelated register bits
with the same sampled values. Replacing those assignments with their named
RTL lookup expressions makes both next-state values of `fl[12]` equal to one
on the replay. With that change to the state map, Lean proves the `fl[12]`
step under the original four invariant clauses. The matcher now gives a
trace-confirmed named wire priority over a register found only by its trace.
Lean also checked all 33 output equalities, including the SRAM interfaces,
using that state map and the four clauses. A separate batch of eight
next-state equalities timed out after three minutes. The full next-state
proof remains open.
