# ASIClib specification: the workflow, `design.toml`, and what each result means

This is the user-facing contract. [PLAN.md](PLAN.md) is the design rationale and
milestone log; this file says what you write, what you run, and what a PASS
claims.

## 1. The workflow

```text
asiclib init rtl/                 # 1. scaffold design.toml from the RTL (top, clock, reset inferred)
$EDITOR rtl/design.toml           # 2. add what you already have: netlist, interfaces, other revisions
asiclib check rtl/design.toml     # 3. run every step that applies; report.md + report.json
```

`check` is the entry point. The individual commands (`inventory`, `gen`,
`difftest`, `prove`, `cuts`, `netlist`, `equiv`) run one step each, with more
options, and are what `check` calls. The `reset` step runs only inside `check`
(`--only reset` selects it).

In CI, run `asiclib check design.toml --report out/`. The exit status is 0 only
when every step is PASS or SKIP; publish `out/report.md`.

### The steps

| # | Step | Runs when | PASS means | Tier |
|---|---|---|---|---|
| 1 | `inventory` | always | every cell kind in the elaborated design is modelled | – |
| 2 | `model` | inventory passed | the Lean model `Gen.<Name>` builds (`State`, `Input`, `Output`, `init`, `next`, `out`) | – |
| 3 | `difftest` | always | the model and iverilog agree on every output bit, every cycle, on random stimulus (an RTL `x` bit is a wildcard) | sanity |
| 4 | `reset` | `[reset]` is declared | with the reset held active in every cycle, every register bit whose next value does not depend on an input or on a non-reset register reaches its constant within `[check] reset_cycles` cycles. One theorem per constant register field, kernel-checked. Registers still free after reset (ordinary datapath) are reported, not failed | 0 |
| 5 | `prove` | the design has embedded `assert`s | every assertion holds on every cycle from `init`, under every stimulus that meets the top module's `assume`s. Theorem `always`, kernel-checked | 1 |
| 6 | `interfaces` | `[interfaces]` is declared | every protocol rule the design owns holds on every cycle after reset, assuming the rules its environment owns. Theorem `always` on the monitored design | 1 |
| 7 | `cuts` | `[cuts]` is declared | the composed model (cut modules as separate Lean models) equals the flat model. Theorem `composed_eq_flat` | 0 |
| 8 | `netlist` | `[netlist]` is declared | the RTL and gate-level netlist produce the same outputs under every stimulus from corresponding states (`rtl_eq_netlist_from`), or from both modelled power-on states if those correspond (`rtl_eq_netlist`) | 0 |
| 9 | `equiv` | `[check] equiv` lists designs | each listed revision or view has the same outputs as this one, under every stimulus. Theorem `a_eq_b` | 0 |

Statuses:

- **PASS**: a theorem checked by the Lean kernel, or (for difftest) agreement
  with the simulator.
- **FAIL**: a counterexample (the model checker's witness is in the report), a
  disagreement (the first differing cycle and signal), or a proof that did not
  check.
- **SKIP**: the step does not apply, or `[check] skip` lists it.
- **ERROR**: the step could not run (a tool is missing, an unsupported
  construct, or a timeout without an answer). Never counted as a pass.

`inventory` and `model` gate the rest: if either fails, nothing else runs.

## 2. `design.toml`

Paths are relative to the file. Every section except `[design]` is optional.
Unknown sections and keys are errors, so a typo cannot silently drop a check.

`[netlist] stimulus` can supply directed inputs to distinguish state bits that
look the same on random traffic. The file has a header of RTL input port names
and one row of integer values per cycle. Omitted inputs are held at zero.
Include reset cycles and traffic that activates the logic being matched. ASIClib
compares the two traces starting on the fourth cycle. Lean still checks the
equivalence theorem for every input stream.

```toml
[design]
name = "counter"                # Lean model name (default: top)
top = "counter"
sources = ["rtl/*.v"]           # globs
include_dirs = ["rtl"]
defines = { WIDTH = "8" }
synthesis = true                # define SYNTHESIS (default); false = the simulation view

[clock]
port = "clk"                    # one clock: optional, inferred when there is exactly one
# ports = ["clk_a", "clk_b"]    # several independent clock domains
# related = [{ fast = "clk_a", slow = "clk_b", ratio = 4 }]   # clk_a = 4 x clk_b, phase-aligned

[reset]
port = "rst_n"
active_low = true

[cuts]
modules = ["fifo"]              # kept as separate Lean models (local proofs)

[blackboxes]
modules = ["sram_512x32"]       # modelled only by their ports

[clock_gates]                   # integrated clock gates: gated flops become enable flops
ICGx1_ASAP7_75t_R = { clock = "CLK", enable = ["ENA", "SE"], gated = "GCLK" }

[netlist]                       # gate-level netlist of the same design
sources = ["gl/counter.v"]
liberty = ["lib/cells.lib"]     # cell meaning from `function`, `ff` and `latch` groups
top = "counter"                 # default [design] top
stimulus = "netlist_stimulus.txt" # optional input vectors for matching state

[interfaces.m_axis]             # one table per interface; see section 3
protocol = "valid_ready"
role = "source"
clock = "clk_b"                 # optional; default: the only/first [clock] port
valid = "m_valid"
ready = "m_ready"
data = ["m_data", "m_last"]

[check]                         # options for `asiclib check`
cycles = 500                    # random difftest length
reset_cycles = 2                # cycles the reset is held at the start of the difftest,
                                # and the bound for the `reset` step
seed = 1
timeout = 600                   # seconds per model-checker engine
skip = []                       # any of: difftest, reset, prove, interfaces, cuts, netlist, equiv
equiv = ["../rev_a/design.toml"]   # revisions or views to prove equal to this one
```

## 3. Interface protocols

An interface names ports of the top module and a `role`, which says who drives
the handshake. Each protocol rule is owned by the side that drives its signal:

- rules about signals the design drives become **assertions** (obligations);
- rules about signals the environment drives become **assumptions** (premises).

All rules compare a cycle with the one before it. They apply only after the
reset has been asserted once, and only while it is released. `asiclib`
checks that each named port exists and points in the direction the role
implies, so a swapped role is an error, not a vacuous proof.

| Protocol | Signals | Rules |
|---|---|---|
| `valid_ready` | `valid`, `ready` (1 bit), `data` (list) | after a stall (`valid && !ready`), `valid` stays high and `data` is unchanged. Owned by the valid side: `role = "source"` means the design drives `valid`/`data`; `"sink"` means it drives `ready` |
| `req_ack` | `req`, `ack` (1 bit) | four-phase, `(req, ack)`: 00 → 10 → 11 → 01 → 00. `req` holds from 10 and stays low from 01 (owned by the req side); `ack` stays low from 00 and holds from 11 (owned by the ack side). `role = "source"` means the design drives `req` |
| `apb` | `psel`, `penable`, `pwrite`, `pready` (1 bit) and `paddr`, `pwdata`, `prdata` (buses) | Each selected access follows one setup cycle and holds select, address, direction and write data until ready. `penable` can be high for other peripherals while this select is low. `role = "master"` drives select, enable, direction, address and write data. `"slave"` drives ready and read data and takes the master rules as assumptions. |
| `axi_lite` | Five `*valid`, `*ready` pairs (1 bit) with payloads `awaddr`, `wdata`, `wstrb`, `bresp`, `araddr`, `rdata`, `rresp` | Each channel independently uses the `valid_ready` stall rule, owned by its source. `role = "manager"` drives AW/W/AR valid and payload plus B/R ready. `"subordinate"` drives the remaining pins. The rules cover per-channel stall safety. |
| `spi` | `sclk`, `cs_n`, `mosi`, `miso` (1 bit) and `cpol`, `cpha` (0/1) | The controller holds SCLK at `cpol` when deselected and when asserting active-low CS. Each driver keeps its data pin stable across the selected sampling edge for the mode. `role = "controller"` drives SCLK, CS and MOSI. `"peripheral"` drives MISO. |

The SPI monitor describes one chip-select and observes SCLK from the configured
interface clock. Use a monitor clock that observes each SCLK transition. The
checks cover sampled levels and data stability across samples. Physical
setup and hold timing still belongs to timing analysis.

Protocol references are the [Arm APB specification](https://documentation-service.arm.com/static/64257f64314e245d086bc8b7),
the [Arm AXI and ACE specification](https://documentation-service.arm.com/static/5f915b62f86e16515cdc3b1c),
and [Analog Devices' SPI timing guide](https://www.analog.com/en/resources/app-notes/an-1248.html).

Mechanism: `check` generates a monitor module, `asiclib_if_<top>`. It has the
design's ports, the design as instance `asiclib_dut`, history registers, and
the rules as `assert`/`assume`. That module goes through the same flow as
embedded assertions. The design's own top-level `assume`s stay premises; the
assertions of its submodules stay obligations.

An interface samples on one clock. `clock = "clk_b"` names it; when omitted the
design's only clock is used, or the first of `[clock] ports`. The interface's
history registers and its reset-armed "live" flag live in that domain, so an
interface on another clock is monitored by its own edges.

Liveness ("ready eventually rises") is not a safety property and is not
checked.

## 4. The model and its semantics

- **Clock domains.** A design with one clock (the default, inferred when exactly
  one net clocks every register and memory port) has one model step per active
  edge. Several independent clocks are declared with
  `[clock] ports = ["clk_a", "clk_b"]`; `[clock] port = "clk"` keeps working for
  one, and is inferred when there is exactly one. Every flip-flop and every
  memory port must be clocked, directly or through a declared clock gate or
  clock-gate latch, by a declared clock. Anything else is rejected with an
  error that names the flip-flop and the undeclared clock net.
- **One step, any subset of the clocks.** With several clocks, one model step is
  one instant at which any subset of the clocks has a rising edge. Each clock
  gets one free 1-bit input `tick_<clk>` in `Input`, so every theorem quantifies
  over it. A register of domain k takes its next value when `tick_k` is true and
  holds it otherwise; combinational logic reads the state before the edges.
  Arbitrary interleavings and frequency ratios are therefore covered, which is
  sound for safety. A single-clock design keeps exactly the old model: no tick
  input, one edge per step, so existing generated files do not change.
- **Independent clocks by default.** Proofs cover every interleaving of the
  tick inputs. A design can constrain interleavings with a formal `assume` or
  with `[clock] related`.
- **Clock ratios** (`[clock] related`). An entry `{ fast, slow, ratio }`
  declares that `fast` has `ratio` rising edges per `slow` edge, phase-aligned
  (`slow` ticks on every `ratio`-th `fast` tick; `ratio = 1` means they tick
  together). The free `tick_<clk>` inputs are kept, and the declaration adds an
  auxiliary phase counter to the model plus an `assume` tying `tick_slow` to
  `tick_fast && counter == ratio - 1`. The counter starts at zero and keeps
  counting through design reset. `prove` uses the assumption and `difftest`
  generates ticks that satisfy it. Explicit stimulus files supply their own
  ticks. Ratio chains must be acyclic, and each clock may be `slow` in at most
  one ratio. With a declared ratio, `netlist`, `equiv` and `cuts` return an
  unsupported-configuration error.
  For synchronous reset, set `[check] reset_cycles` long enough to include an
  edge in each domain that needs reset. A 2:1 ratio followed by 3:1 needs six
  initial reset cycles for the slowest domain to tick.
- **Clock gates** stay per domain: a gated clock is its declared root clock with
  an enable, so a flip-flop on it takes D on a tick of the root clock exactly
  when the gate's enable was high. A latch on a gated clock is a register in the
  gate's root domain for the same reason.
- **Level-sensitive latches.** For a general `$dlatch` or `$adlatch`, the
  output reads `en ? D : q` before the edge. Flip-flops and memories update
  on the edge, and the latch network settles again with the current inputs
  still applied. A latch that closes at the edge retains its pre-edge value.
  Both enable polarities are supported, and an `$adlatch`'s asynchronous clear
  dominates in both phases. General latches require a single-clock or clockless
  design and an acyclic transparent network. Use a flat model if a cut output
  feeds a general latch that needs to settle after an edge.
- **Initial state**: `init` gives each register its Verilog initial value, or
  zero when it has none. Proofs from `init` therefore speak about this power-on
  state. Properties meant to hold "after reset" must say so; interface rules
  do.
- **x**: undriven nets and `x` constants are *x-choices*, free inputs of the
  model. A theorem quantified over all inputs is quantified over them too.
  An x-choice that comes from an undefined case (for example several `$pmux`
  selects at once) is fixed to what Yosys's own techmap computes.
- **Asynchronous reset** is sampled with the inputs, per flip-flop. While it is
  asserted, a register reads as its reset value; the next step keeps that value,
  because an asserted asynchronous reset dominates the tick. (A synchronous
  reset needs its clock's tick, as in the RTL.)
- **The reset step** fixes the declared reset input to its active value in each
  of `[check] reset_cycles` cycles and proves which register bits end at a
  constant; `asiclib` reports the others. Ticks are free inputs, exactly as in
  the model: an asynchronously reset register still reaches its reset value,
  while a register that only resets on its clock may not be proved constant
  within the bound. Other inputs and registers stay free.
- **Difftest** drives every clock according to the tick inputs: per model step
  it raises exactly the chosen clocks together, then lowers them, so iverilog
  sees the same sequence of instants as the model, and compares outputs as
  usual.

## 5. The trusted base

A PASS is only as good as:

1. **The Yosys front end** (`read_verilog -sv`), because both the model and any
   Yosys-synthesised chip come from it. ASIClib rejects the front-end failure
   modes it knows about: memories never written (dropped array writes), and a
   general level-sensitive latch in a multi-clock design (a latch on a declared
   clock gate is modelled, and a general latch in one clock domain is
   difftested). The difftest against iverilog checks the rest on the stimulus
   it runs.
2. **`ASIClib.Cells`**, the meaning of each Yosys cell, differentially tested
   against iverilog.
3. **The emitter**, covered by the difftest.
4. **The Lean kernel**, plus the Lean compiler where `native_decide` is used
   (compiled scenario checks only; no `check` step uses it).

The model checker (pono), the SAT solver behind `bv_decide`, the flop
matching and the value traces are *untrusted*. They propose, and Lean checks.
A wrong proposal makes a step FAIL; it cannot make one PASS.

## 6. The report

`report.json`:

```json
{
  "asiclib": "0.1.0", "design": "...", "top": "...", "source_sha256": "...",
  "started": "2026-11-28T16:00:00", "ok": true,
  "tools": {"yosys": "...", "iverilog": "...", "lake": "...", "pono": "..."},
  "steps": [{"name": "prove", "status": "PASS", "summary": "...", "seconds": 10.6, "log": "..."}]
}
```

`report.md` holds the same content as a table, with the log of each FAIL or
ERROR step. `source_sha256` names exactly the sources that were checked.
