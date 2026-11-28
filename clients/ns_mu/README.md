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

The random difftest is meaningful on the control outputs (`busy`, `s_rdy`,
`cfg_rdata`) only: the datapath has no reset, so under random stimulus its
debug buses stay `x`.

## Datapath difftest on real data: a silent Yosys front-end bug in the RTL

`datapath.py stim` replays ns-accel's cocotb grid test cycle by cycle, using
the real configuration image (`vectors.config_image`: every chain and
register, 3,600+ writes), a 3 × 3 grid from the on-chip point generator, and
the status reads: 4,508 cycles. `asiclib difftest --stimulus` drives the
Lean model and iverilog with it, and `datapath.py check` compares a trace with
the bit-exact reference (`vectors.reference`, NUMERICS_SPEC 1.0): every head
beat, residual, residual spacing and status register.

| Run (2026-11-28) | Result |
|---|---|
| iverilog, RTL as written | matches the reference |
| Lean model, RTL as written | **disagrees** from the first head beat: every point gives the same output |
| iverilog on Yosys's elaboration, zero-initialised (`--zero-init`) | equals the Lean model on every defined bit, 4,508 cycles |
| iverilog, RTL as written, all 4,715 named registers zeroed at time 0 | matches the reference (so not a power-on effect) |
| Lean model, `sin_layer.sv` with the workaround below (a copy) | **AGREE** with iverilog, and **matches the bit-exact reference** (9 points, 21 status registers), 8 min |

**Cause.** `sin_layer.sv:151`
`bcast_reg #(.W(2 * X_W)) u_xy (.clk(clk), .d({xr, yr}), .q({x1[n], y1[n]}));`
connects an output port to a concatenation of **unpacked-array** elements
(`x1`, `y1` are `logic signed [X_W-1:0] x1[U]`). Yosys's `read_verilog -sv`
(0.70 here; ORFS's 0.68 uses the same front end) silently drops that
connection: `x1`/`y1` are never written, so layer 0 multiplies the weights by
0, and no warning is printed. iverilog drives them, which is why the cocotb
tests pass. **A chip synthesised by Yosys from this RTL (the ORFS flow, and v4,
which hardens `nsv3_top_ii10`) would compute layer 0 with constant
coordinates.** The other `.q({...})` connections in v3 use packed vectors and
are fine.

**Workaround** (verified end to end above; not applied to the ns-accel checkout):

```systemverilog
logic [2*X_W-1:0] xy1;
bcast_reg #(.W(2 * X_W)) u_xy (.clk(clk), .d({xr, yr}), .q(xy1));
assign {x1[n], y1[n]} = xy1;
```

ASIClib now fails closed on this pattern: `elaborate` rejects a design with a
memory that is never written and never initialised (Yosys's
`removing const-x lane`), naming `sin_layer.x1` and `sin_layer.y1` here. Until
the RTL is fixed, `asiclib gen` on `nsv3_ii10*.toml` stops with that error.
The synthesis ≡ simulation proof above is unaffected: both views go through
the same front end.

To reproduce: `python datapath.py stim --grid 3 --out DIR`, then
`asiclib difftest nsv3_ii10_sim.toml --stimulus DIR/stim.txt --trace DIR/trace.txt --timeout 7200`
(on the fixed RTL), then `python datapath.py check --out DIR`.

## RTL ≡ ASAP7 netlist (open)

`sin_lane_blk.toml` points at the ORFS run in
`ns-accel/data/raw/v3/hier_ii40_macros_1000ps_TC_20261105-221247` (Yosys
netlist `1_2_yosys.v`) and the ASAP7 RVT TT Liberty (`python fetch_asap7.py`,
BSD-3, not committed). Both models build: 1,307 netlist flops. 881 match an
RTL bit by net name. The other 426 have anonymous nets and carry their register's
name on the instance (`u_lane.idxa[0]$_DFF_P_`), with polarity left to a value
trace (ASAP7 flops are QN-only). The first of them checked, `u_lane.idxa[0]`,
tracks neither that RTL bit nor its complement. The likely cause is drift: the run is from Nov 5 22:12, and
`sin_lane.sv` in the checkout is from Nov 6 09:00. A netlist from the current
RTL would settle it.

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
