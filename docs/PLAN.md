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
  - the Lean kernel, plus the Lean compiler wherever `native_decide` is used.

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
| **M3** | Cuts (`keep_hierarchy`), generated wiring, and a proof that `composed_eq_flat` | next |
| **M4** | Invariant certificates (PDR → Lean), plus contracts between cuts | |
| **M5** | Tier-0 equivalence: gate-level netlists with Liberty-derived cells, RTL ≡ netlist | |
| **M6** | Tier-1 assertions and interface protocols; latches and multiple clocks (an event-level model) | |
| **M7** | Validation: an unrelated small design end to end; Metronome as a client (its RTL ≡ LibreLane netlist, its scenarios re-proved on the generated model) | |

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

The configuration latch bank is not: 2,112 `$adlatch` and 284 `$dlatch` cells,
from the behavioural models of a latch and an integrated clock gate. M1 must
either model latches or treat those two cells as blackboxes with a declared
contract. The inventory already reports this when they are blackboxed:

```text
asiclib inventory metronome.toml        # with [blackboxes] modules = ["cfg_dlhrq_beh", "cfg_lgcp_beh"]
```
