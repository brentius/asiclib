# Plan

## Goal

Point ASIClib at any RTL and get theorems the Lean kernel has checked. These
should not need a formal spec. Where a spec, assertion or test already exists,
ASIClib uses it. Metronome is the first client and the first proof that the
approach works on a real chip.

## Architecture

```text
RTL ──Yosys (fixed recipe, hashed)──▶ netlist JSON ──emitter──▶ Lean model  (Gen.step / Gen.out)
                                                                    │
            untrusted engines: SAT, PDR/IC3, compiled checkers ─────┤ certificates
                                                                    ▼
                                   Lean kernel checks ──▶ theorems about the model
```

- **The model** is generated from the netlist and is exact. It is a definition,
  not a theorem.
- **Proofs are certificate checks.** Engines search and Lean checks:
  - `bv_decide` for per-cone and per-step equivalence;
  - inductive invariants found by PDR/IC3, which Lean then re-proves;
  - `native_decide` for compiled bounded checks such as `Scenario` and `Loop`.
- **The trusted base:**
  - `ASIClib.Cells`, the cell semantics, differentially tested against iverilog;
  - the emitter, also covered by differential testing of whole designs;
  - the Lean kernel and the Lean compiler for compiled checks, including
    `bv_decide` certificate validation and `native_decide` scenario checks.

## Property tiers

| Tier | Source | Mechanism |
|---|---|---|
| 0 | none | **Equivalence**: RTL ≡ gate netlist (Liberty `function` → Lean cells), revision ≡ revision. Registers are matched, then each cone is proved equal, so the proofs stay local and run in parallel. **Generic safety**: reset determinism, no X on outputs, memory indices in range, `$pmux` one-hot, FSM deadlock. |
| 1 | in the workflow | **Embedded `assert`/`assume`** (Yosys `-formal` cells), with PDR invariants as certificates. **Interfaces**: valid/ready, APB, SPI, UART, I2C, written once in the library. **Tests → theorems**: `Scenario`/`Loop` over all of a test's data (done in M0). |
| 2 | optional | A reference model, or a hand-written spec with `Simulation` refinement. |

## Milestones

| | Scope | State |
|---|---|---|
| **M0** | Skeleton, plus the generic Lean layer lifted from Metronome (Machine, Protocol, Scenario, Loop, Refine, Expect), the inventory, a UART example, tests | **done** |
| **M1** | Emitter for the flat model: bit-level IR (arbitrary slices and concatenations), `Gen.Input`/`State`/`Output`/`init`/`step`/`out`, fail-closed rejections; first generated model is `examples/uart_tx` | **done** |
| **M2** | `ASIClib.Cells`: every word-level cell with Yosys's signedness and width rules, `$mem_v2`, and differential tests against iverilog (per cell and per design) | **done** |
| **M3** | Cuts (`keep_hierarchy`), generated wiring, and a proof that `composed_eq_flat` | **done** |
| **M4** | Invariant certificates (PDR → Lean), plus contracts between cuts | **done** |
| **M5** | Tier-0 equivalence: gate-level netlists with Liberty-derived cells, RTL ≡ netlist | **done** |
| **M6** | Tier-1 assertions and interface protocols, latches and multiple clocks | Clock gates, level-sensitive latches, independent and related clock domains, set/reset flops and latches (`$dffsr`, `$aldff`, `$dlatchsr`, `$sr`), `valid_ready`, `req_ack`, APB, AXI-Lite, AXI4-Stream, Wishbone, Gray-pointer CDC and SPI. Registers on both edges of one clock remain out of scope. |
| **M7** | Validation: an unrelated small design end to end; Metronome as a client (its RTL ≡ LibreLane netlist, its scenarios re-proved on the generated model) | in progress: ns_mu v3 core: synthesis ≡ simulation proved; real-data difftest found a silent Yosys front-end bug in its RTL, and with a one-line workaround the model matches the bit-exact reference ([clients/ns_mu](../clients/ns_mu/README.md)); Metronome v4.0 modelled (latches) and difftested; RTL ≡ netlist open for both ([clients/metronome](../clients/metronome/README.md)) |

## Cuts (M3)

A design lists cut modules in `[cuts] modules`. `asiclib gen` then writes three
files: the flat model `M.lean` (the reference, as without cuts), the composed
model `MCut.lean` and the proof `MCutEq.lean`.

- **Two elaborations, one recipe.** The flat netlist ignores the cuts; the
  composed one keeps them (`keep_hierarchy`, also on `$paramod` copies). The
  recipe runs `memory -nomap` *before* `flatten`: otherwise a flat memory can
  absorb an address register from another module, and the two netlists no
  longer have the same registers.
- **The composed model.** Each cut module is its own model in a sub-namespace
  (`Gen.M.Cut.Acc`). The parent's `State` holds one sub-state per instance; its
  step builds each instance's `Input`, calls `Acc.out` (or `Acc.obs` for a
  Moore cut, which breaks any loop through the instance) and `Acc.next`. The
  top reuses the flat model's `Input` and `Output` types.
- **The proof.** `abs : Cut.State → State` places every composed register at
  its flat field. Registers are matched by their netlist cell, which flattening
  only prefixes with the instance path. Composed registers with no flat
  counterpart are dead logic that `opt_clean` removed from the flat netlist
  (an unconnected cut output), and `abs` drops them. One lemma per register
  and per output states that `abs` commutes with the step:
  - `model_reduce` (a small meta tactic in `ASIClib.Equiv`) rewrites the goal
    to the register's cone by unfolding the model's definitions lazily;
  - `cone_eq` closes it by `rfl` when the cones are identical, and otherwise by
    `cells_simp` (a prebuilt simp set back to core `BitVec`) and `bv_decide`.
    That covers optimisation across a boundary, such as a constant folded
    through a port.

  `BoundedRefines.ofFns` assembles these into `composed_eq_flat` and
  `flat_eq_composed`, which have the trivial premise. The axioms are
  `propext`, `Classical.choice` and `Quot.sound`. A check run on either model
  is then a theorem about the other (`ASIClibTest/AccPairCut.lean`).
- **Cost.** Each lemma touches only its cone, so the proof is linear in the
  design: 225 registers prove in 18 s. `asiclib cuts design.toml` checks the
  proof from a self-contained bundle. `asiclib difftest --cut` compares the
  composed model with iverilog.
- **Fail-closed limits.** A blackbox inside a cut is rejected (its free
  outputs would have to come from the parent). So is a clock pin used as data,
  or a cut on another clock or edge. A cut name that matches no instance is an
  error.

## Invariant certificates (M4)

`asiclib prove design.toml` proves a design's embedded assertions on every
cycle, under every stimulus:

1. The IR collects `$check` cells (immediate or clocked `assert`/`assume`). The
   model gets `prop s i` (the assertions) and `assm s i` (the top's
   assumptions). A flattened submodule's `assume` constrains its environment,
   the rest of the design, so it is an *obligation* (part of `prop`), never a
   premise.
2. `asiclib.btor` writes the flat model as BTOR2 from the same IR, with the
   state named by the Lean fields. The assertions read the cycle's inputs, so
   they are delayed into one extra register `asiclib__ok`, and `bad = !ok`.
   Assumptions become `constraint`s.
3. pono (`mbic3`, then `ic3bits`) finds an inductive invariant `J(s, ok)` and
   prints it as SMT-LIB. `asiclib.invariant` translates it to `inv s := J(s, 1)`.
4. The certificate (`MInv.lean`) proves `inv_init`, `inv_step` and `inv_prop`:
   `model_reduce`, then `cells_simp`, then `bv_decide`. Then
   `Machine.always_of_inv(_under)` gives `always`.

Nothing in steps 2 and 3 is trusted: a wrong invariant or a translation slip
fails the Lean proof. A counterexample is reported from a BMC run.
`examples/rr_arbiter` needs a real strengthening: one-hot grants hold because
the rotating pointer stays one-hot, and the starvation bound needs the pointer
position relative to every waiter.

**Contracts between cuts.** `asiclib prove --cuts` proves each cut module's
own assertions once, under its own assumptions. That is the cut's certificate
in its sub-namespace. The tool then emits one guarantee per instance through
`Machine.contract`: the cut's assertions hold inside the parent on every cycle
where the parent meets the cut's assumptions. The step lemma
`(next s i).u = Sub.next s.u (u_input s i)` is generated and holds by `rfl`.
The parent's obligation is a property of the parent. In
`examples/guarded_acc` it follows from the wiring alone, so one `bv_decide`
discharges it (`ASIClibTest/GuardedAcc.lean`). In general it is an assertion
of the flat model, where the cut's `assume` is already an obligation.

**Trust.** `bv_decide` checks its SAT certificate (LRAT) by compiled
evaluation, so a theorem it closes depends on one `…bv_decide.ax` axiom per
call. This is the same trust as `native_decide`: the Lean compiler. Cones
closed by `rfl` add nothing.

**Limits (fail closed).** Memories over 1024 bits, `$pow`, signed `$divfloor`
and cut instances are not translated to BTOR2 (prove on the flat model).
Division, modulo and signed shift amounts are translated as the `BitVec`
operations that `Equiv.lean`'s `cells_bv` rewrites produce (`div_u_ge`, `div_s`,
...), so the Lean re-proof bit-blasts the same terms. Liveness is not handled.

## RTL ≡ gate-level netlist (M5)

A design's `[netlist]` section names a gate-level netlist and its Liberty
files. `asiclib netlist design.toml` proves `rtl_eq_netlist`. `gen` also
writes `MNetlist.lean` and `MNetlistEq.lean`.

- **Cell meaning from Liberty.** The netlist recipe reads each Liberty file
  with `read_liberty` without `-lib`, so every `function` and `ff` group
  becomes Yosys gates and flip-flops. It then reads the netlist, flattens it
  and applies no optimisation. `netlist.coarsen` rewrites the fine-grained
  cells as the 1-bit word-level cells the emitter already models: `$_AOI3_`
  and friends become a few cells, and `$_DFF_PN0_` becomes an `$adff`. A gate
  netlist is then an ordinary generated model `Gen.M.Netlist`, sharing the
  RTL's `Input`/`Output`. The trusted parts are Yosys's Liberty reader and the
  library's `function`s, which are the library's own definition of its cells.
- **Matching flops to RTL bits.**
  - *By name* first: the names on the flop's output net, or on nets reached
    through inverters and buffers, against the RTL nets that carry register
    bits. An odd number of inverters means the bit is stored inverted.
  - *By values* otherwise: synthesis may store a bit inverted, say a flop that
    only clears holding a register that resets to 1, and drop the inverter,
    leaving the true value nameless. Both models then run on the same random
    stimulus with resets, and the flop takes the RTL bit, or its complement,
    with the same values.
  - *An RTL expression* when synthesis moved a register through combinational
    logic: the flop holds an input-free RTL net, a function of RTL state. The
    state map reads that net, rendered as a Lean `def` of `State` (see
    "Netlists whose state is not RTL bits").

  Matching only proposes the state map; the proof checks it. A flop with no
  counterpart is an error.
- **The proof** is M3's, generalised (`cuts.emit_map_equiv`): one lemma per
  flop and per output, `model_reduce`, then `cone_eq` (`rfl` or `bv_decide`).
  `rtl_eq_netlist_from c0` holds from every RTL start state and its image (or,
  when synthesis merged or re-encoded registers, from every state satisfying
  the register-correspondence invariant; see "Synthesis only preserves
  reachable states"). When the power-on states correspond, `rtl_eq_netlist`
  holds from the two `init`s. With an inverted flop they do not, and that is
  physical: a flop's power-on value is undefined.
  `ASIClibTest/UartNetlist.lean` re-proves the UART all-bytes scenario on the
  netlist this way.
- `examples/lib/demo.lib` is a small library for tests: ASAP7-like names, a
  QN-only flop, a clear-only flop. `examples/uart_tx/gl/` is its synthesised
  UART.

Still open for real flows: scan flops, clock gates, multi-bit and set/reset
flops, and macros, which must be blackboxes on both sides. Reset determinism
(that every start state reaches one state after reset) would turn the `_from`
form into a statement from the netlist's own power-on state.

## Clock gates and design views (M6, part 1)

- **Clock gates.** `[clock_gates]` declares integrated clock-gate cells by
  their pins (`clock`, `enable`, `gated`): the ASAP7 `ICGx1_ASAP7_75t_R`, or a
  behavioural model such as Metronome's `cfg_lgcp_beh`, which is then
  blackboxed. A flip-flop on a gated clock is modelled on the root clock with
  `next = en ? D : Q`. A latch-based gate passes an edge exactly when its
  enable was high in the cycle before it. The model is fail-closed: a gated
  clock used as data or as an output, a gate of a gated clock, or a
  falling-edge flop on a gated clock is rejected. The model is difftested
  against iverilog running a latch-based gate.
- **Views.** `[design] synthesis = false` reads the RTL without the implicit
  `SYNTHESIS` define, giving the simulation view. ns_mu uses `ifdef SYNTHESIS`
  to choose between ICG clock gating and plain enable flops.
- **Revision ≡ revision** (`asiclib equiv a.toml b.toml`, `asiclib.revision`)
  is the Tier-0 equivalence of two builds with the same ports: two commits, or
  two views of one RTL. Registers match by name, with Yosys auto-numbering
  normalised away; memories match by name, shape and contents. The proof is
  the generic M3/M5 one (`a_eq_b`).

## Latches on gated clocks (M6, part 2)

A latch (`$dlatch`, `$adlatch`, or a Liberty `latch` group such as IHP's
`sg13cmos5l_dlhrq_1`) whose enable is a declared clock gate's output is
transparent only in the high phase after a rising edge on which the gate's
enable was high, and closes on the falling edge. At cycle level it is a
register: `next = en ? D' : q`, where `D'` is `D` just after the edge. `D`, and
an async clear, must come straight from flip-flops (through inverters and
buffers at most), so `D'` is their next value; the clear acts on the value read
in the cycle, like an `$adff`'s. Anything else is rejected: a latch on an
ordinary signal, a latch fed by logic or by an input, a latch transparent while
its gate is low. This is Metronome's configuration bank (`examples/latch_bank`,
difftested against iverilog running the behavioural latch and gate), and it
makes all of Metronome v4.0 modelable: 2,112 latches on 284 gates, 3,513 state
bits, difftest AGREE.

## Interface protocols and `asiclib check` (M6, part 3)

`[interfaces]` tables name ports and a role; `asiclib.protocols` writes a
monitor module around the design (instance `asiclib_dut`) with history
registers and each rule as an `assert` (owned by the design) or an `assume`
(owned by its environment). The monitored design goes through the M4 flow
unchanged, so protocol theorems are the same `always` theorems as embedded
assertions. Checks one level inside `asiclib_dut` keep their top-level
meaning (`Design.wrapped`), so the design's own input `assume`s stay premises.

Two engine findings from the first example (`examples/skid_buffer`): pono's
`mbic3` stalls on data-path equalities that `ic3bits` closes in under a second,
so each engine now gets a short budget before the full one; and the
invariants nest thousands of `let`s, so they are translated iteratively on a
deep stack. `inv_decide` unrolls `$pmux`, because an invariant relates values
through the logic, while equivalence proofs keep it an atom.

The monitor checks APB setup and access, stability through wait states, and
AXI-Lite stall safety on each of the five channels. SPI checks chip select,
idle polarity, and data stability across the sampled edge for the configured
clock mode. Pin-direction checks enforce each declared role. In multiple-clock
models each interface monitor samples only on its own clock's edge.

`asiclib check` runs every applicable step and writes `report.md` and
`report.json`; [SPEC.md](SPEC.md) is the user-facing contract.

## The Yosys front end is in the trusted base (found in M7)

ns_mu's datapath difftest on real data found that Yosys's `read_verilog -sv`
**silently drops** writes to unpacked-array elements made through an output
port connected to a concatenation of them (`.q({x1[n], y1[n]})`). iverilog
drives them, Yosys leaves the arrays unwritten (no warning), so the model, and
any chip synthesised through that front end, differs from simulation.
`elaborate` now fails closed on the trace it leaves (`opt_mem`'s "removing
const-x lane": a memory never written and never initialised). `difftest
--zero-init` simulates Yosys's elaboration, zero-initialised, in iverilog,
which separates power-on `x` effects from such front-end differences.

## Multiple clock domains (M6, part 4)

`[clock] ports = ["clk_a", "clk_b"]` declares independent clocks (`[clock] port`
still works for one, and a single clock is inferred as before). Every flip-flop
and memory port must resolve, directly or through a declared clock gate or its
latch, to a declared clock; the builder fails closed naming the offending cell
otherwise.

- **One step, any subset.** A model step is one instant at which any subset of
  the clocks rises. Each clock adds a free `Input` field `tick_<clk>`: a register
  of that domain takes its next value when its tick is true and holds
  otherwise. Combinational logic reads the pre-step state, and an asynchronous
  reset still dominates the tick. Proofs therefore cover arbitrary
  interleavings and frequency ratios, which is sound for safety. A single-clock
  design emits exactly the old model (no tick input), so all existing generated
  files are unchanged; `examples/rr_arbiter` and `examples/uart_tx` are byte
  identical.
- **No ratio assumption (the default).** A property that only holds under a
  clock ratio is REFUTED on the free ticks; the design (or a formal wrapper) can
  assume the ratio on the tick inputs.
- **Declared ratios.** `[clock] related = [{ fast, slow, ratio }]` requires a
  slow tick on every `ratio`-th fast tick. `ratio = 1` ties the two tick inputs.
  A phase counter and an `assume` express this in the model. Differential tests
  generate matching ticks, including for acyclic chains of ratios. The 1:1
  and 2:1 proof regressions check properties that fail with independent clocks.
  `netlist`, `equiv` and `cuts` reject declared ratios.
- **Downstream.** `prove`/IC3 sees the ticks as ordinary BTOR2 inputs.
  `difftest` raises the selected clocks together and then lowers them each
  step. `reset` keeps ticks free (so an asynchronous reset still proves its
  registers constant, while a clock-only reset may not). Interfaces take an
  optional `clock = "clk_b"` and put their history and live flag in that
  domain. Netlist matching only pairs a netlist flop with an RTL bit of the same
  domain; cuts carry the parent's ticks into each cut instance.
- **Example and test.** `examples/two_clocks` is a counter pair with an
  assertion in one domain; `asiclib check` passes inventory, model, difftest and
  prove. `frontend/tests/test_multiclock.py` also proves a correct cross-domain
  synchroniser invariant, refutes one that needs a fixed ratio, and rejects a
  flop on an undeclared clock.

Still open for latches in M6 are set/reset latches (`$dlatchsr`/`$sr`) and
set/reset flops (`$dffsr`, `$dffsre`, `$aldff`).

## General level-sensitive latches (M6, part 5)

A general level-sensitive latch has an ordinary data signal as its enable.
Yosys can produce one from an incomplete `always @*` or from a Liberty
`latch` group.

- **Output reads `en ? D : q`** — a transparent latch passes its input through
  in the same cycle, which is what iverilog samples at the model's sampling
  point.
- **Next value.** After the edge the latch network settles with updated
  flip-flop and memory values and the same inputs. A latch that closes at the
  edge holds its settled pre-edge value.
- **Both enable polarities** are supported (`EN_POLARITY = 0` inverts the
  enable); an `$adlatch`'s asynchronous clear dominates both output and next.
- **Rejected, fail-closed:** a general latch in a multi-clock design (its
  enable waveform is not known at the event level), and a latch whose
  transparent value feeds itself through combinational logic (a combinational
  loop, caught by the topological order check). Set/reset latches stay
  unsupported.

`frontend/tests/test_latches.py` difftests general latches (transparent-high,
transparent-low, async clear, and one fed by logic) against iverilog, and
rejects the loop and multi-clock cases.

## Netlists whose state is not RTL bits

`asiclib netlist` maps each netlist flop to an RTL register bit (by net name,
by instance name, or by value trace). Real flows also move registers through
combinational logic: LibreLane (Metronome v2) retimed registers across ROM
lookups, so a flop equals a *function* of RTL state (`grp[k] = DG_MAP[c_dst[k]]`
is a wire in the RTL and a flop in the netlist; 45 of 3,157 flops). The state
map is now from RTL *expressions*, not only bits.

- **Finding the expression.** When no register bit matches, the names on the
  flop's output net and its inverter/buffer chain (and its instance name, e.g.
  `grp[3]$_DFF_P_`) are looked up against every named RTL net bit. The IR keeps
  `Model.bit_refs` (netlist bit → state/input/wire bit) so a name reaches the
  model value. A candidate is rejected unless its cone is input-free: `abs` is
  a function of the RTL state, so an input in the cone would not be a state
  map.
- **The value trace decides.** The RTL net is printed from the same 400-cycle
  random run as the register matching (`difftest.state_probe_trace` puts the
  probe in the state-trace Lean file), and the flop takes it, or its
  complement, when the bits agree after the reset. This only proposes the map.
- **The proof.** `emit_lean.probe_def` renders the net's cone as a `def …
  (s : State) : BitVec 1`, exactly as `next`/`out` render theirs;
  `emit_map_equiv` emits it in the proof's namespace, `abs` reads it, and the
  definition (and its chunks) join `model_reduce`'s unfold set. The step lemma
  then needs `(net (RTL.next s i)) = (netlist.next (abs s) i).field`, closed by
  `cone_eq` (`rfl`, or `cells_simp` and `bv_decide`) like any register cone.
  Init: the probe's value on the RTL `init` is compared with the flop's, and
  the emitted `init_eq` still checks it with `rfl`.
- **Fail closed.** A matching name alone is not enough; the Lean step is the
  authority. `frontend/tests/test_netlist_expr.py` proves a retimed ROM-lookup
  flop end to end, shows a wrong function is rejected during matching, and
  shows a match corrupted after the value trace is rejected by Lean.

Still open: expressions that depend on inputs (a genuinely Mealy state map
would need `abs s i`), clock edges other than rising edges, and macros, which
must remain blackboxes on both sides. The RTL recipe's
`memory_dff` can still merge address registers into ROM read ports (off for
netlist comparison with `memory -nordff`).

## Synthesis only preserves reachable states (M5, Metronome v2)

Proving every step lemma with `abs` on *all* RTL states does not survive real
synthesis. Two things LibreLane did to Metronome v2 break it, and both are true
only on reachable states, so no fixed state map commutes with the step
everywhere:

- **Merged duplicate registers.** The RTL has two identical reset
  synchronisers (top `rst_m` → `rst_q`, and `u_cfg.rst_m` → `u_cfg.rst_s`);
  synthesis merged each pair into one flop. `abs` maps the merged flop to one
  copy, but the netlist logic it drives belongs to the other copy, so the step
  lemma holds only when the copies are equal.
- **FSM re-encoding.** LibreLane's `FSM_RECODE` turned `u_host.st` (3-bit
  binary, five values) into five one-hot flops that kept the RTL bit names
  `u_host.st[0]` ...: they are decoders `st == k`, not bits of `st`. A
  400-cycle value trace did not catch a name match, because it was never
  checked.

The state map stays fixed; what changes is the hypothesis.

- **Register-correspondence invariant.** `netlist_eq.invariant_candidates`
  proposes equalities (or a bit and its complement) between a register bit
  outside `abs`'s image and a bit inside it, for pairs that agree on every
  cycle of the same random run (`difftest.state_trace`). The candidates are not
  trusted: greedy Houdini uses Lean as the oracle. It assumes the conjunction,
  proves each candidate's step (`inv s = true → c (next s i)`) and its value
  at `init` separately (`model_reduce` + `inv_decide`), drops what Lean
  rejects, and repeats. The survivors are emitted as `def inv` and re-proved
  as `inv_init`/`inv_step`; every register and output lemma is stated under
  `inv s = true`; `BoundedRefines.ofInv` (new in `ASIClib.Invariant`) then
  gives `rtl_eq_netlist` from the two `init`s, and `rtl_eq_netlist_from c0
  (h : inv c0 = true)` from any invariant state. With no candidates the old
  all-states proof is emitted unchanged, so other designs' files do not move.
- **Value-set invariants: unreachable register *values*, not just unequal
  copies.** A real netlist's step lemma can also fail on a state where a
  register holds a value its RTL logic never reaches, because synthesis
  simplified the next logic using that don't-care (`u_host.st = 7` against a
  five-state one-hot recode; a walking-zero `u_h_d`, `u_dr`, `u_ph`). The same
  framework now proposes `R ∈ V`, a disjunction of BitVec equalities, where
  `V` is the register's traced reachable values (`_rich_values`: several long
  seeded runs, not just the matching run) when it is a proper subset of the
  width's values and small enough to spell out (`VALUE_SET_MAX_WIDTH` 8,
  `VALUE_SET_MAX_CARD` 24, both env-overridable). The structural shapes are
  proposed too: the values a register's netlist decoders cover (an FSM recode),
  their union with the traced values (a one-hot recode can implement a state
  implicitly, so each observation alone can miss a reachable value),
  at-most-one/one-hot sets for wider rings, and one constant-bit subcube per
  wide register (unused high bits). They join the copy equalities in the same
  Houdini loop, so a wrong value set is dropped, never trusted.
- **Counterexample-guided search.** The search compiles the two models and
  their state map once. It runs a small Lean file per group that imports the
  shared model and checks batches of step and output obligations under
  `inv s = true`. It retains every distinct value assigned to each RTL
  register, including assignments from completed batches in timed-out runs.
  `bv_decide` assignments such as `s.part1.u_host_st = 7#3` can help locate
  a register whose trace suggests a value-set candidate. Such assignments may
  be spurious when the solver abstracts unsupported expressions. Lean checks
  every candidate again through Houdini and checks the complete equivalence
  theorem in the final bundle. The search stops when it has no new candidate
  or reaches `ASICLIB_INVARIANT_ROUNDS` (default 3). All groups are probed by
  default. `ASICLIB_MAX_PROBE_GROUPS` can limit the number of step groups in
  the search. The final bundle checks every obligation.
- **Decoder state maps.** When a name-matched flop fails the value trace, it
  is matched to `R == k` for the register `R` its name points at
  (`u_host.st[3]` → `u_host.st == 3`), with `k` taken from the values the
  register shows in the trace; `abs` reads an emitted `def` of the decoder.
  That is the expression-valued state map of the previous section, extended.
  An unnamed decoder flop is found by the same test over every wide register
  (`mine` is 1 only where `R` takes one value).
- **Fail closed, before Lean.** Every proposed match, name matches included,
  is compared with the flop cycle by cycle on the trace (`check_matches`).
  When every match agrees, `abs` maps each traced RTL state to the traced
  netlist state, and the comparison is exactly the netlist flop's next against
  the RTL's next on that state. A mismatch fails the run. A name match that is
  wrong in a way the trace cannot see (a mutation on an unvisited path) is
  still caught by the Lean proof.
- **Tests.** `frontend/tests/test_netlist_reachable.py` proves a merged
  reset-synchroniser pair end to end (the bundle contains `def inv` and
  `BoundedRefines.ofInv`), proves a binary FSM against its one-hot recode by
  decoder maps (including an inverted power-on flop), and shows a really
  different netlist is FAILED. For value sets it proves a one-hot FSM whose
  unreachable codes make the all-states lemma false (the invariant contains
  `st ∈ {0,1,2,3,4}`), a walking-zero register against a netlist that
  simplifies its shift with a reachable-only identity (the invariant contains
  `h ∈ {0,0x80,...,0xFF}`), shows the same walking-zero netlist made really
  different is FAILED, and exercises the counterexample-guided path by
  suppressing the proactive value sets: the probe of the step lemmas reads
  `s.st = 7#3`, adds the value set, and the run proves. A 16-bit walking-one
  register, whose 17-value set is not proposed up front, proves the same way
  (the `u_ph`/`u_core_ir` shape). A second walking-one example discovers the
  invariant from an output equality alone. Unit tests cover repeated
  assignments within a log and across probe runs.

## Speed budget (to measure in M1)

`native_decide` checks run compiled code only with `precompileModules = true`.
Without it they fall back to the IR interpreter, which was 10–30× slower in
Metronome. The generated `Gen.step` must therefore be:

- `let`-shared;
- built on `BitVec` operations that compile to native code;
- free of `Nat`-indexed list access inside the step.

The M1 acceptance test is the UART TX example: a theorem over all 256 bytes on
the generated model, timed against the hand-written toy in `ASIClibTest`.

## Known gaps, from the Metronome inventory

Metronome is one clock domain with 1,401 register bits, three `$mem_v2` memories
and about 6,500 combinational cells. All of that is inside the M1/M2 subset.

The configuration latch bank was not: 2,112 `$adlatch` cells behind 284
behavioural clock gates. Since M6 part 2 they are registers on gated clocks
(`clients/metronome/metronome.toml`: inventory ready, difftest AGREE).
