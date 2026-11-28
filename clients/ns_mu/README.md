# ns_mu as an ASIClib client (M7)

ns_mu is the PINN accelerator in the `ns-accel` checkout (remote `brentius/ns-mu`, branch
`v4-chain`). The target here is its v3 core at II = 10, `nsv3_top_ii10`. The
design files point at the sibling checkout `../../../ns-accel`.

| File | View |
|---|---|
| `nsv3_ii10.toml` | synthesis view (`SYNTHESIS` defined): 166 ASAP7 `ICGx1_ASAP7_75t_R` clock gates, declared in `[clock_gates]` |
| `nsv3_ii10_sim.toml` | simulation view (`synthesis = false`): plain enable flops, no gates |

At the time of the run, `code/rtl/v3` in that checkout was **untracked** (work in
progress). Each generated manifest records the sources' sha256, and that hash identifies
what was verified.

## Results (2026-11-28, Lean 4.35, Yosys 0.70+190, Windows, 12 cores)

| Step | Result |
|---|---|
| `asiclib inventory nsv3_ii10.toml` | ready: 10,309 `$dff` cells, 1,809 `$add`, 1,492 `$mul`, 16 ROMs (4096 × 27/36), 166 clock gates, one clock domain |
| `asiclib gen` | 10,325 registers, 16 memories, 29,924 nodes, 93k lines (16 s) |
| Lean elaboration of the model | 3 min 56 s, about 3.5 GB, no errors |
| `asiclib difftest --cycles 300 --reset-cycles 8` (model: synthesis view; iverilog: simulation view) | **AGREE** on all 7 outputs |
| `asiclib equiv nsv3_ii10.toml nsv3_ii10_sim.toml` (synthesis ≡ simulation) | **PROVED** `a_eq_b`: equal outputs under every stimulus, from power-on. 10,341 registers and memories, 162 groups, 16 min 16 s in one Lean process, no errors |

The difftest is meaningful on the control outputs (`busy`, `s_rdy`,
`cfg_rdata`), which are defined from cycle 3–5. The datapath debug buses stay
`x` under random stimulus, because the datapath has no reset by the project's
coding rules. A strong datapath difftest needs ns_mu's own configuration image
and point stream (`sim/numerics/vectors.py`), which is the next step.

**Synthesis ≡ simulation.** This proves the clock-gating rewrite: the
`ifdef SYNTHESIS` branch (ICG-gated `w_mem`/`b_mem` chains,
`if (CG != 0 || w_shift)`) against the simulation branch (enable flops). It
uses the generic revision equivalence, with register lemmas in groups of 64
sharing one `model_reduce`. Groups take about 0.24 s per register; most cones close by `rfl`, and the
clock-gated ones by `bv_decide`.

To reproduce: `asiclib equiv clients/ns_mu/nsv3_ii10.toml clients/ns_mu/nsv3_ii10_sim.toml`.

## What it took (changes to ASIClib driven by this design)

- Clock gates (M6): a gated flop is modelled on the root clock with an enable.
- `-I` without quotes (Yosys keeps them); `keep_hierarchy` from the RTL
  (`bcast_reg`) cleared unless declared a cut.
- Undriven nets as x-choices: `memory_dff` leaves half-merged flops behind the
  ROMs.
- IR name lookups indexed: building the model went from 282 s to 11 s.
- Chunk carries stored once: the model went from 445k lines to 93k.
- Grouped equivalence lemmas: about 20 s per register down to about 0.24 s.
