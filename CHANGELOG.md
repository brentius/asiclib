# Changelog

## Unreleased

- Netlist proofs can infer and prove value-set invariants for RTL registers
  whose reachable values synthesis relies on. Counterexamples guide further
  candidate selection.
- Netlist state matching can use a directed input trace. Metronome v2 includes
  a generator for SPI traffic that exercises its host FSM.
- Added APB transfer checks, per-channel AXI-Lite stall checks, and sampled
  SPI framing and data-stability checks.
- Model feed-forward level-sensitive latches in single-clock designs. Declared
  integer clock ratios constrain proofs and generated differential-test stimuli.
- Check the latest OSS CAD Suite nightly weekly and on demand. Push and pull
  request CI continue to use the pinned build.
- Added a tutorial for verifying the UART example and inspecting its Lean proof.

## 0.1.0

- Generate Lean models from Yosys-elaborated RTL, with Icarus Verilog
  differential tests and an inventory of supported constructs.
- Prove cut composition, embedded assertions, reset convergence, revision
  equivalence and RTL-to-Liberty-netlist equivalence in Lean.
- Check valid/ready and request/acknowledge interfaces and generate Markdown and
  JSON reports with the `asiclib check` command.
- Model declared clock gates, latches driven by gated clocks, and multiple
  independent clock domains.
