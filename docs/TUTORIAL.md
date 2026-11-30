# Verify a UART against its gate-level netlist

This walkthrough uses the UART example in this repository. It checks that the
RTL and the gate-level netlist produce the same outputs for every input stream
from corresponding starting states.

## Set up the tools

Install Python 3.11 or later, [elan](https://github.com/leanprover/elan), and
the [OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build). Put the
tool binaries on `PATH`, or set `ASICLIB_OSS_CAD` to the suite directory.
Run the following commands from the ASIClib repository root.

```text
python -m pip install -e .
asiclib doctor
lake build
```

`doctor` reports the Yosys, Icarus Verilog and Lake executables ASIClib found.
Lake reads the Lean version from the repository's `lean-toolchain` file.

## Run the equivalence check

Open [the UART design file](../examples/uart_tx/design.toml). It names the RTL
top and sources, the clock and reset ports, and the gate-level sources and
Liberty cell library. ASIClib gets the gate and flop semantics from that library.

```text
asiclib check examples/uart_tx/design.toml --only netlist --workdir .work/tutorial-uart
```

The command elaborates the RTL and lists the modelled cell kinds before it
runs the proof. Look for `PASS` on the `netlist` row in
`.work/tutorial-uart/report/report.md`. The `SKIP` rows are checks outside the
selected `netlist` step. The adjacent `report.json` records the result, source
hash and tool versions for automation.

Open `.work/tutorial-uart/netlist/GlCheck.lean` and search for
`theorem rtl_eq_netlist_from`. The generated bundle contains the two models,
the flop correspondence and the theorem about their output traces. The UART
netlist stores its transmit bit inverted, so this theorem starts each model
in the corresponding state supplied to the proof. Designs whose modelled
power-on states correspond also get `rtl_eq_netlist`. Recheck the bundle
directly from the same repository root.

```text
lake env lean .work/tutorial-uart/netlist/GlCheck.lean
```

## Check your own design

```text
asiclib init path/to/design --top my_top --sources "rtl/*.v"
asiclib inventory path/to/design/design.toml
asiclib check path/to/design/design.toml
```

Edit the scaffolded file to match your clock and reset, then add a `[netlist]`
section when you have the gate-level sources and Liberty files. `inventory`
identifies constructs the frontend cannot model. `check` runs the applicable
steps, including differential simulation and reset checks. Use the step log in
the report if a check fails. The [specification](SPEC.md) explains the assumptions
and scope of each result.
