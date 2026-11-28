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

Random stimulus exercises the latch bank only lightly (writes go through the
SPI host). A difftest driven by Metronome's cocotb host sequences, and
re-proving its scenarios on the generated model, are the next steps. The
RTL ≡ netlist proof needs the state map extended from RTL bits to RTL
expressions ([docs/PLAN.md](../../docs/PLAN.md), "Netlists whose state is not
RTL bits").
