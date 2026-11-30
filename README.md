# ASIClib

Certified verification for **any** RTL design, with no formal spec required.

ASIClib turns a Yosys-elaborated netlist into an exact Lean model of the design
(state, inputs, outputs, one step at a time — one clock edge, or any subset of
several clock edges). It then proves things about that model
in Lean, where the Lean kernel checks every result. Untrusted engines (SAT
solvers, model checkers, compiled checkers) do the searching. Lean only checks
what they produce, so the trusted base stays small: the cell semantics, the
frontend and the Lean kernel.

Most design flows have no formal spec. They have RTL, a few assertions,
testbenches, standard interfaces and maybe a golden model. So ASIClib does not
ask for a spec. It proves properties that need no statement of intent, and it
takes intent from wherever that intent already lives:

| Tier | Property source | Example |
|---|---|---|
| 0 | none | RTL ≡ gate-level netlist; revision A ≡ revision B; reset reaches a defined state; memory indices stay in range |
| 1 | already in the workflow | embedded `assert`/`assume`; standard interfaces on the ports; **a directed test, proved over all its data** |
| 2 | optional | a reference model; a hand-written spec with refinement |

## Status

**M0 (skeleton), M1 (emitter), M2 (cell semantics + differential tests) M3 (cuts, with a proof that the composed model equals the flat one) M4 (invariant certificates for embedded assertions, contracts between cuts) and M5 (RTL ≡ gate-level netlist on Liberty cells) are done. M6 has clock gates, latches on gated clocks, general level-sensitive latches, declared clock ratios, design views and multiple clock domains. In M7, the ns_mu accelerator core (10k registers) has its synthesis view proved equal to its simulation view, and a real-data difftest found a silent Yosys front-end bug in its RTL ([clients/ns_mu](clients/ns_mu/README.md)); Metronome v4.0, with its 2,112-latch configuration bank, is modelled and difftested ([clients/metronome](clients/metronome/README.md)).** For the full plan, see [docs/PLAN.md](docs/PLAN.md).

- **Lean library** (`lean/ASIClib/`). Built and kernel-checked. The generic
  theorems use only `propext` and `Quot.sound`.
  - `Machine`: any synchronous design, with one model step per instant (several
    clocks via their `tick_<clk>` inputs), plus trace lemmas.
  - `Protocol`: a sound bounded protocol checker.
  - `Scenario`: a directed test becomes a theorem over every value of its data,
    about the model the check ran on.
  - `Loop`: the same for closed loops with a reactive peer, such as I2C ACKs or
    handshakes.
  - `Refine`: optional refinement. `BoundedRefines`, plus a step `Simulation`
    that produces one, lets a fast reference model stand in for a slow one.
  - `Cells`: the meaning of every Yosys word-level cell, on fast compiled
    primitives that are each proved equal to core `BitVec`.
  - `Equiv`: tactics for equivalence proofs between generated models
    (`model_reduce`, `cells_simp`, `cone_eq`, with `bv_decide`).
  - `Invariant`: invariant certificates (`Machine.always_of_inv`, `_under`
    assumptions) and contracts between cuts (`Machine.contract`).
  - `Expect`/`Stim`: output predicates and stimulus builders (UART frames,
    Manchester, clocked buses, open-drain lines, golden waveforms).
- **Frontend** (`frontend/asiclib/`):
  - `asiclib doctor`, `asiclib elaborate`, `asiclib inventory`.
  - The inventory runs the fixed normalising Yosys recipe. It reports what the
    design is built from (cells, registers, memories, clock domains, blackboxes,
    formal cells) against the subset the M1/M2 emitter will support.
  - `asiclib gen` emits the Lean model; `asiclib difftest` compares it with
    iverilog on random stimulus.
  - With `[cuts]`, `gen` also emits the composed model and a proof that it equals
    the flat model; `asiclib cuts` checks that proof (see
    [docs/PLAN.md](docs/PLAN.md#cuts-m3)).
  - `asiclib prove` proves the design's embedded `assert`s. pono (IC3) finds
    an inductive invariant, and Lean re-proves it. `--cuts` proves each cut
    once and emits the contracts
    ([docs/PLAN.md](docs/PLAN.md#invariant-certificates-m4)).
  - `asiclib netlist` proves the RTL equal to its gate-level netlist. The cells
    take their meaning from the Liberty `function`/`ff` groups, and flops are
    matched to RTL register bits by name, or by simulated values
    ([docs/PLAN.md](docs/PLAN.md#rtl--gate-level-netlist-m5)).

Most of the Lean layer is lifted from the Metronome chip's verification and made
generic. [docs/HARVEST.md](docs/HARVEST.md) records what came from where, and
how Metronome becomes a client.

## Install

```text
pip install .            # or: pip install -e . from a checkout
```

The install provides the `asiclib` console script (and `python -m asiclib`). The
commands that use Yosys, iverilog or Lean still need those tools on `PATH` (or
in the OSS CAD Suite); `asiclib doctor` lists what it finds.

To start from an existing RTL project, scaffold a commented `design.toml`:

```text
asiclib init rtl_project                       # infer top, clock and reset
asiclib init rtl_project --top my_top --sources "rtl/*.v"
```

`init` reads only module headers and ports (no Yosys) and refuses to overwrite
an existing `design.toml` unless given `--force`.

## Quick start

Start with the [UART verification tutorial](docs/TUTORIAL.md) to run a check
and read the proof and report. The [specification](docs/SPEC.md) covers the
full `design.toml` format and what each PASS claims. See the
[changelog](CHANGELOG.md) for release history.

Needs Python ≥ 3.11, Yosys (the OSS CAD Suite; `prove` also uses its `pono`) and Lean via elan.

```text
asiclib init rtl_project                         # scaffold a design.toml from the RTL
asiclib check rtl_project/design.toml            # every step that applies; report.md + report.json
asiclib check examples/skid_buffer/design.toml   # valid/ready interfaces, proved
asiclib doctor                                   # or: python -m asiclib doctor
asiclib inventory examples/uart_tx/design.toml
asiclib inventory --top my_top -I rtl rtl/*.v    # without a design.toml
asiclib gen examples/acc_pair/design.toml -o lean/ASIClibTest/Gen/AccPair.lean
asiclib cuts examples/acc_pair/design.toml       # composed_eq_flat, checked by Lean
asiclib prove examples/rr_arbiter/design.toml    # assertions: IC3 invariant, re-proved by Lean
asiclib netlist examples/uart_tx/design.toml     # RTL ≡ its gate-level netlist
lake build                                       # the Lean library and smoke tests
python -m pytest                                 # frontend tests
```

Run `lake build` from the repository root, where `lakefile.toml` and
`lean-toolchain` live.

Run from a checkout without installing: `PYTHONPATH=frontend python -m asiclib …`,
or install with `pip install .` / `pip install -e .`.

### Use ASIClib from another Lean project

The Lean package is named `asiclib` in [lakefile.toml](lakefile.toml); it
provides the `ASIClib` (proved) and `ASIClibTest` (smoke test) libraries. Add it
as a Lake requirement:

```toml
[[require]]
name = "asiclib"
git = "https://github.com/brentius/asiclib.git"
rev = "main"      # pin a tag or commit for reproducibility
```

Then run `lake update` and `import ASIClib.Machine` (or `ASIClib.Invariant`,
`ASIClib.Equiv`, …).

The Python frontend runs `lake env lean` inside a Lean project. Installed
outside this checkout there are no Lean sources next to the package, so set
`ASICLIB_LEAN_ROOT` to this repository, or to your own project (the directory
containing `lakefile.toml`) that requires ASIClib:

```text
export ASICLIB_LEAN_ROOT=/path/to/asiclib
```

Without it, commands that check Lean output fail with an explanation of how to
set it.

### What a test-turned-theorem looks like

From [lean/ASIClibTest/UartToy.lean](lean/ASIClibTest/UartToy.lean). The model is
hand-written there until M1 generates one from RTL:

```lean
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

## Layout

```text
lean/ASIClib/        the library (generic theorems; no native_decide)
lean/ASIClibTest/    smoke tests and examples (instances use native_decide)
frontend/asiclib/    Python: config, Yosys driver, netlist IR, inventory, CLI
frontend/tests/      pytest
examples/            designs with a design.toml
clients/metronome/   the Metronome adapter (built against a Metronome checkout)
docs/                plan, harvest log
```

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
