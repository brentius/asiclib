# What came from Metronome

Metronome's verification lives in a separate repository at `lean/`. Its generic
parts were lifted into ASIClib with every Metronome type removed:

- `Machine.State` and `PinIn`/`Pins` were replaced by the type parameters
  `S I O`;
- `Machine.step`/`pinsOut` were replaced by a `Machine` or `System`.

Nothing in the Metronome repository was changed.

## Taken

| ASIClib | From Metronome | Change |
|---|---|---|
| `Machine.lean` | `Transition.lean`; trace lemmas of `E2E/Protocol.lean`, `E2E/Fast.lean` (`machineStateAt_shift/_congr/_add`, `runTo`) | Generic `Machine S I O` with Mealy outputs. `stimFrom` is a plain closure, since no checker evaluates it. |
| `Protocol.lean` | `E2E/Protocol.lean` | Generic. `protocol_sound` drops `Classical.choice`. |
| `Scenario.lean` | `E2E/Scenario.lean`, `E2E/Fast.lean` | Generic. The `pass2`/`pass2S`/`checkFactored` middle layer is replaced by one lemma, `passL_spec`, which ties the list pass to the trace directly. `sound` and `holds` apply to the machine the check ran, with no refinement needed. `refined` transfers a result through `BoundedRefines`. |
| `Loop.lean` | `E2E/Reactive.lean` | Generic over a Moore `System`, because closed loops need registered outputs. `sound` and `holds` apply to the system itself. `refined` is the generic `Loop.chip_of`. |
| `Refine.lean` | the shape of `E2E/Lift.lean`'s `chip_pins_upto` and `E2E/Chip.lean` | `BoundedRefines` is the generic `chip_pins_upto`. `Simulation` produces one from a step relation. |
| `Expect.lean` | `E2E/Kit.lean` (`Stim`, `Expect`, `Peer.openDrain`) | Generic over the output type through `sel : O → Nat`. `Peer.openDrain` moved to `Loop.lean`. The SPI host-link loader, `Expect.hostRead` and the pin selectors stay in Metronome. |
| `frontend/asiclib/yosys.py`, `tools.py` | `rtlil.py`, `verify.py` (`run`, the Yosys recipe) | Recipe generalised: it flattens, keeps memories word-level and unmaps flip-flop enables. Hard-coded `clk`/`rst_s` names are gone. |

## Still to take

- **`rtlil.py` → the M1 emitter.** The `Cone` and `DffCone` classes are the seed.
  Their limits are exactly the M1 work list:
  - the 13-cell subset;
  - no partial bus slices;
  - fixed `clk`/`rst_s` names;
  - one translator subclass per cut (`BankVariant` and others).
- **The mutation harnesses** in the `*_check.py` extractors (RTL is mutated on
  temporary copies and the proof must fail). These become a generic
  `asiclib mutate` once models are generated.
- **`E2E/Load.lean` and `Stim.boot`/`write`/`hostRead`.** These are
  Metronome-specific and stay there, as client code.
- **`Scenario.diagnose`-style debugging** is ported. Metronome's
  `e2e/check_*.py` cross-checks against the Python model become the M2
  differential tests.

## Metronome as a client

[`clients/metronome/Adapter.lean`](../clients/metronome/Adapter.lean) does three
things:

- states the cut model and the machine spec as ASIClib `System`s;
- proves Metronome's capstone as an `ASIClib.BoundedRefines` (`refines`, from
  `chip_pins_upto`);
- recovers `Scenario.chip_of` as an instance of `ASIClib.Scenario.refined`
  (`scenario_chip_of`).

It also proves that the generic checker *is* the Metronome checker
(`check_same`), so the existing `native_decide` certificates carry over
unchanged.

The adapter compiles against a scratch copy of Metronome's `lean/` with ASIClib
added as a library. It is not wired into the Metronome repository; that waits
for its owner's approval. To try it:

1. Copy `lean/ASIClib*` and `clients/metronome/Adapter.lean` into a Metronome
   `lean/` checkout.
2. Add `[[lean_lib]] name = "ASIClib"` and `[[lean_lib]] name = "Adapter"` to
   its `lakefile.toml`.
3. Run `lake build Adapter`.

The same pattern covers `Loop.chip_of` through `ASIClib.Loop.refined`, with
`cut` and `spec` as the systems.
