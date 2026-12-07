# Changelog

## Unreleased

- Add `ASIClib.Audit` (`#asiclib_audit*`) and `asiclib.audit` to check theorem statements/namespaces, reject `sorryAx` and unapproved axioms, record theorem axioms in `report.json`/`report.md`, and verify assertion non-vacuity (`pono` trace satisfiability and reachable assertion enables) across `prove`, `interfaces`, `reset`, `cuts`, `netlist`, `equiv`, and `spec`.
- Add `ASIClib.Export` (`#asiclib_export_rtl`) and `asiclib rtl-equiv` (`rtl_equiv` step in `asiclib check`) to export kernel-elaborated Lean definitions back to structural Verilog with `ASIClib.Cells` unfolded and prove formal equivalence against an independently elaborated RTL circuit.
- Add `[spec]` configuration, `asiclib spec`, and the `spec` check step for first-class Tier-2 formal specifications against freshly compiled RTL models, plus the pure-kernel `examples/counter_spec/` example.

## 0.1.0

First public preview.

- Generate Lean models from Yosys-elaborated RTL, with Icarus Verilog
  differential tests and an inventory of supported constructs.
- Prove cut composition, embedded assertions, reset convergence, revision
  equivalence and RTL-to-Liberty-netlist equivalence in Lean.
- Check valid/ready and request/acknowledge handshakes, APB transfers,
  per-channel AXI-Lite stalls, and sampled SPI framing and data stability.
- Model declared clock gates, latches driven by gated clocks, and multiple
  independent clock domains. General level-sensitive latches are supported
  in single-clock or clockless designs with acyclic latch networks. Declared
  integer clock ratios constrain assertions and generated simulation stimulus.
- Match netlist state using directed traces. Use counterexamples from step
  and output obligations to discover reachable-state invariants.
- Generate Markdown and JSON reports with `asiclib check`. Invalid
  configuration exits with status 2, and proof timeouts retain captured
  diagnostics in the reports.
- Follow the [UART tutorial](docs/TUTORIAL.md) to install the tools and check
  a bundled design.

See the [support scope and CI contract](docs/SPEC.md) for supported designs,
proof assumptions, and automation details. Full Metronome v2 gate-level
equivalence remains open.
