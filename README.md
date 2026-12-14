# ASIClib

ASIClib converts supported Yosys-elaborated Verilog and SystemVerilog into a
step-by-step Lean model of the hardware's state, inputs, outputs, and clock
edges. SAT solvers and IC3 model checkers search for proofs about that model.
Lean checks the resulting obligations, using compiled evaluation for SAT
certificate validation. See the [support scope](docs/SPEC.md#v1-support-scope)
and [trusted base](docs/SPEC.md#5-the-trusted-base) for the release limits.

Most hardware workflows don't have a formal specification - instead, they have RTL, a few assertions, testbenches, standard interfaces, and maybe a golden model. ASIClib meets you where you are, proving properties that require no statement of intent and harvesting intent from artifacts already in your repo:

| Tier | Property Source | Examples | 
| ----- | ----- | ----- | 
| **0** | None | RTL ≡ gate-level netlist, revision A ≡ revision B, reset convergence |
| **1** | Already in the workflow | Embedded `assert`/`assume`; standard port interfaces (e.g., valid/ready); directed tests proved over all data | 
| **2** | Optional | Reference models; hand-written specifications with refinement proofs | 

## Prerequisites & Installation

If you're developing ASIClib from a Git checkout, start with the
[development setup](docs/DEVELOPMENT.md).

**Requirements:**

* **Python ≥ 3.11**

* **Yosys** (via [OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build); `prove` also uses its `pono` solver, and `difftest` uses `iverilog`)

* **Lean** (via `elan`)

Install the Python frontend and CLI (`asiclib` / `python -m asiclib`):

```
pip install .            # or: pip install -e . from a checkout

```

*(Alternatively, run directly from a checkout without installing using `PYTHONPATH=frontend python -m asiclib …`.)*

Check your environment to see which tools are available on `PATH` (or in OSS CAD Suite):

```
asiclib doctor

```

## Quick Start

Start with the [UART verification tutorial](docs/TUTORIAL.md) to run a check
and inspect the proof and report. The [specification](docs/SPEC.md) covers
`design.toml` and the [CI contract](docs/SPEC.md#ci-command-and-exit-codes).
See the [changelog](CHANGELOG.md) for release history.

### 1. Scaffold a project from existing RTL

`init` reads only module headers and ports (no Yosys required) and will not overwrite an existing `design.toml` unless `--force` is passed:

```
asiclib init rtl_project                                # infer top, clock, and reset
asiclib init rtl_project --top my_top --sources "rtl/*.v"

```

### 2. Run verification workflows

```
# Run every applicable check and generate report.md + report.json
asiclib check rtl_project/design.toml
asiclib check examples/skid_buffer/design.toml          # prove valid/ready interfaces

# Inspect design cells, registers, memories, clocks, and blackboxes
asiclib inventory examples/uart_tx/design.toml
asiclib inventory --top my_top -I rtl rtl/*.v           # without a design.toml

# Emit a Lean model and check compositional cuts
asiclib gen examples/acc_pair/design.toml -o lean/ASIClibTest/Gen/AccPair.lean
asiclib cuts examples/acc_pair/design.toml              # composed_eq_flat, checked by Lean

# Prove embedded assertions (pono IC3 / ABC PDR find an invariant, Lean re-proves it).
# On a refutation, open the reported cex.vcd in GTKWave/Surfer or run cex_tb.v under Icarus;
# --vcd PATH picks the waveform location (difftest mismatches get mismatch.vcd the same way).
asiclib prove examples/rr_arbiter/design.toml

# Search embedded covers; raw witnesses and VCDs land in .asiclib/covers (--json for structured output)
asiclib cover examples/rr_arbiter/design.toml --bound 40

# Generic safety obligations nobody wrote: memory addresses in range, unique-case
# one-hot selects, FSM unreachable states and deadlocks ([safety] in design.toml)
asiclib safety examples/rr_arbiter/design.toml

# Re-runs of `check` reuse cached PASS results for byte-identical inputs (--no-cache to bypass);
# --sarif writes findings for GitHub Code Scanning
asiclib check examples/rr_arbiter/design.toml --sarif out/asiclib.sarif

# Optional: keep a warm Lean worker between CLI runs (falls back silently when absent)
asiclib worker start; asiclib worker status; asiclib worker stop

# Prove RTL equivalent to its gate-level netlist, or to the exported Lean model
asiclib netlist examples/uart_tx/design.toml
asiclib rtl-equiv examples/uart_tx/design.toml

# Check and audit a Tier-2 Lean specification against the current RTL
asiclib check examples/counter_spec/design.toml
asiclib spec examples/counter_spec/design.toml

```

### 3. Build & test ASIClib itself

Run from the repository root (where `lakefile.toml` and `lean-toolchain` live):

```
lake build                 # build the Lean library and smoke tests
python -m pytest           # run frontend tests

```

## Example: Turning a Directed Test into a Theorem

From `lean/ASIClibTest/UartToy.lean`, a directed test (`Scenario`) becomes a kernel-checked theorem over every possible 8-bit input value:

```
def sc : Scenario (Fin 256) In Bool where
  params := List.finRange 256
  pre := Stim.hold 2 idle
  body b := [⟨true, BitVec.ofNat 8 b.val⟩]
  idle := idle
  N := 50
  okL b := Expect.asyncFrame (fun l => if l then 1 else 0) 1 0 8 (Expect.uartLevels 8 b.val)
    [List.replicate 10 4]

theorem tx_frames : ∀ b ∈ sc.params, sc.okL b (sc.trace tx.toMachine init b) = true :=
  sc.holds tx.toMachine init (by native_decide)

```

## Architecture

### Lean Library (`lean/ASIClib/`)

Built and kernel-checked; generic theorems depend only on `propext` and `Quot.sound`.

* **`Machine`** — Synchronous design model with one step per instant (supporting multiple clocks via `tick_<clk>` inputs) and trace lemmas.

* **`Cells`** — Semantics for Yosys word-level cells built on fast compiled primitives, each proved equal to core `BitVec`.

* **`Equiv`** — Tactics for equivalence proofs between generated models (`model_reduce`, `cells_simp`, `cone_eq`, with `bv_decide`).

* **`Invariant`** — Invariant certificates (`Machine.always_of_inv`, `_under` assumptions) and contracts between cuts (`Machine.contract`).

* **`Protocol` / `Scenario` / `Loop`** — Sound bounded protocol checker, directed-test-to-theorem lifting, and closed-loop verification with reactive peers (e.g., I2C ACKs, handshakes).

* **`Refine`** — Optional refinement (`BoundedRefines` and step `Simulation`) allowing a fast reference model to stand in for a slower one.

* **`Audit` / `Export`** — Kernel-level theorem statement & axiom auditing (`#asiclib_audit*`) and DAG-preserving Lean-to-Verilog extraction (`#asiclib_export_rtl`) for `Lean ↔ RTL` equivalence.

* **`Expect` / `Stim`** — Output predicates and stimulus builders (UART frames, Manchester encoding, clocked buses, open-drain lines, golden waveforms).

*(Most of the Lean layer was generalized from the Metronome chip's verification; see `docs/HARVEST.md` for details.)*

### Python Frontend (`frontend/asiclib/`)

* **`doctor` / `elaborate` / `inventory`** — Environment checks and a fixed, normalizing Yosys recipe that reports cells, registers, memories, clock domains, blackboxes, and formal cells against the emitter's supported subset.

* **`gen` / `difftest`** — Emits the Lean model and differentially tests it against `iverilog` on random stimulus.

* **`cuts`** — With `[cuts]` configured, emits a composed model and a Lean-checked proof that it equals the flat model.

* **`prove`** — Proves embedded `assert`s using `pono` (IC3) to discover inductive invariants that Lean then re-proves. Supports `--cuts` to prove each cut once and emit contracts.

* **`netlist`** — Proves RTL equivalent to its gate-level netlist using Liberty `function`/`ff` cell definitions, matching flops to RTL register bits by name or simulated values.

* **`rtl-equiv` / `spec`** — Proves the kernel-checked Lean model equivalent to an independently elaborated RTL circuit (`rtl_equiv`), audits Lean theorem statements, axioms, and assertion non-vacuity (`audit`), and enforces Tier-2 `[spec]` theorems against the freshly built RTL model (`spec`).

## Using ASIClib in Another Lean Project

The Lean package is named `asiclib` in `lakefile.toml` and exposes the `ASIClib` (proved library) and `ASIClibTest` (smoke tests) targets. Add it to your `lakefile.toml`:

```
[[require]]
name = "asiclib"
git = "https://github.com/brentius/asiclib.git"
rev = "main"      # pin a tag or commit for reproducibility

```

Run `lake update`, then import `ASIClib.Machine`, `ASIClib.Invariant`, `ASIClib.Equiv`, etc.

Because the Python frontend invokes `lake env lean` inside a Lean project, if you install `asiclib` outside this checkout you must point `ASICLIB_LEAN_ROOT` to this repository or to your own Lake project directory:

```
export ASICLIB_LEAN_ROOT=/path/to/asiclib

```

## Project Status

See `docs/PLAN.md` for the full roadmap.

* **M0–M2 (Done):** Project skeleton, Lean emitter, Yosys cell semantics, and differential testing.

* **M3 (Done):** Compositional cuts with a Lean-checked proof that the composed model equals the flat model.

* **M4 (Done):** Invariant certificates for embedded assertions and contracts between cuts.

* **M5 (Done):** RTL ≡ gate-level netlist equivalence on Liberty cells.

* **M6:** Clock gates, latches on gated clocks, general level-sensitive latches,
  set/reset flops and latches, declared clock ratios, design views, and multiple
  clock domains. Registers on both edges of one clock remain out of scope; see the
  [roadmap](docs/PLAN.md#milestones).

* **M7 (In Progress):**

  * `clients/ns_mu`: The `ns_mu` accelerator core (10k registers) has its synthesis view proved equal to its simulation view; real-data differential testing also uncovered a silent Yosys front-end bug in its RTL.

  * [Metronome](clients/metronome/README.md): Metronome v4.0 and its 2,112-latch
    configuration bank are modeled and differentially tested. Full
    RTL-to-netlist equivalence for Metronome v2 remains open.

## Repository Layout

```
lean/ASIClib/        Core Lean library (generic theorems; no native_decide)
lean/ASIClibTest/    Smoke tests and examples (instances use native_decide)
frontend/asiclib/    Python CLI, config, Yosys driver, netlist IR, and inventory
frontend/tests/      Frontend pytest suite
examples/            Example designs with design.toml
clients/metronome/   Metronome adapter and configs (built against a Metronome checkout)
clients/ns_mu/       ns_mu accelerator configs (ASAP7 Liberty fetched by fetch_asap7.py)
scripts/             Developer setup (setup-dev.ps1)
docs/                Spec, tutorial, development setup, roadmap (PLAN.md), harvest log

```

## License

Apache-2.0. See `LICENSE` and `NOTICE` for details.
