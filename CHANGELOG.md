# Changelog

## Unreleased

- Prove designs with division and modulo (`$div`, `$mod`, `$divfloor`, `$modfloor`; signed and unsigned) and signed shift amounts (`$shift`/`$shiftx` with a signed `B`, e.g. `r[k +: 4]` with a signed `k`): the BTOR2 emitter encodes them, and new `cells_bv` rewrites in `ASIClib.Equiv` let `bv_decide` bit-blast them in the Lean re-proof. Signed `$divfloor` and `$pow` remain unsupported by the model checker.
- Fix LEAN FAILED on correct designs with mixed-width comparisons or right shifts (`$lt`/`$le`/`$gt`/`$ge`/`$eq`/`$ne` with operands of different widths, `$shr`/`$sshr` whose output and input widths differ): their `max` widths are now resolved before `bv_decide`, which used to abstract them as opaque atoms.
- Model `$dffsr`/`$dffsre` (per-bit asynchronous set/clear), `$aldff`/`$aldffe` (asynchronous load) and `$dlatchsr`/`$sr` set/reset latches across every backend, by lowering them onto existing nodes; registers on both clock edges are rejected with an error that names one of each.
- Support memories in `prove`, `interfaces`, `covers`, non-vacuity and `safety`: memories of up to 1024 bits in total are expanded into one model-checker state per word, and the invariant is re-proved in Lean through new `ASIClib.MemInvariant` lemmas. `safety` only abstracts memories above that limit.
- Let the Lean re-proof see through `^vec`/`~^vec` (`$reduce_xor`/`$reduce_xnor`), `$bmux`, `$demux` and `$lut`, which `bv_decide` used to treat as opaque (LEAN FAILED on correct designs).
- Add the `safety` step and `asiclib safety`: Lean-re-proved memory address-range and unique-case one-hot obligations, FSM state reachability (warnings) and definite deadlock detection, configured by `[safety]`.
- Add an incremental result cache for `asiclib check` (PASS results keyed on every input, tool and Lean library version; `--no-cache`, `--cache-dir`, `asiclib cache info|clear`).
- Add an opt-in persistent Lean worker daemon (`asiclib worker start|stop|status`) and SARIF 2.1.0 output (`asiclib check --sarif`).
- Add the `covers` step and `asiclib cover`: bounded witnesses for embedded `cover`s (btormc, falling back to pono), with VCD waveforms.
- Add ABC PDR as an invariant engine alongside pono IC3 (its invariant is re-proved in Lean like pono's) and btormc for counterexample search; lift pono IC3's default 10-frame cap.
- Write a VCD waveform and a runnable Icarus replay testbench for every `prove`/`interfaces` counterexample and `difftest` mismatch (`--vcd PATH`); `report.json` names them and the failing assertions with their source locations.
- Deepen protocol checks: AXI-Lite response ordering with bounded outstanding requests, `axi_stream`, classic `wishbone`, and `cdc_gray`; label every rule `<interface>__<rule>`; clear multi-clock monitor history on reset.
- Check non-vacuity per assertion and name dead assertions; hash every result input (`inputs_sha256`: includes, design file, Liberty, netlists, stimulus, spec).
- Let `asiclib check` run on designs with declared `[blackboxes]`, and warn about registers that rely on power-on `init = 0`.
- CI: drop the `~/.elan` cache, use `--dist worksteal`, move the distribution build to its own job, and lint with ruff.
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
