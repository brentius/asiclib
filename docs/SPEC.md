# ASIClib specification: the workflow, `design.toml`, and what each result means

This is the user-facing contract. [PLAN.md](PLAN.md) is the design rationale and
milestone log; this file says what you write, what you run, and what a PASS
claims.

## v1 support scope

ASIClib verifies synthesizable Verilog and SystemVerilog in the subset accepted
by its Yosys elaboration recipe and Lean model emitter. Run `inventory` for an
initial cell and clock check and `asiclib check` for the checks applicable to a
specific design. Passing the inventory step establishes that the initial
screen passed. Model construction and individual proof steps apply additional
restrictions.

| Area | Supported scope and limits |
|---|---|
| RTL models | Supported Yosys word-level combinational logic, flip-flops and `$mem_v2` memories with supported read ports and synchronous writes. Flops with asynchronous reset, per-bit asynchronous set/clear (`$dffsr`, `$dffsre`) or asynchronous load (`$aldff`, `$aldffe`), and set/reset latches (`$dlatchsr`, `$sr`) are modelled. Multiple drivers, tri-state or inout ports, combinational cycles, and registers on both edges of one clock are outside the model. |
| Clocks and latches | Single-clock stepping, declared rising-edge clock domains, and supported declared clock gates. General level-sensitive latches require an acyclic transparent network in a single-clock or clockless design. Declared clock ratios apply to assertions and generated simulation stimulus. Cuts, revision equivalence and netlist equivalence reject those ratios. |
| Assertions and interfaces | Safety proofs for supported embedded assertions and the listed valid/ready, request/acknowledge, APB, AXI-Lite (including bounded response ordering), AXI4-Stream, classic Wishbone, Gray-pointer CDC and sampled SPI rules. The model checker requires a flat design and has a narrower cell subset (no `$pow` or signed `$divfloor`); it expands memories of up to 1024 bits in total into one state per word, and rejects larger ones. Liveness, coverage, full protocol compliance and physical timing are outside this scope. |
| Equivalence | Supported hierarchy cuts, revisions or views with compatible ports and state, and Liberty-based gate netlists with supported cells and a provable state correspondence. Gate-level state uses one-bit elements. Memory macros in gate netlists use declared blackbox boundaries with matching interfaces. Proofs at those boundaries concern port behavior under the modelled inputs. |

The model describes sampled digital behavior. It uses the initial-state and
undefined-value conventions in [section 4](#4-the-model-and-its-semantics).
`asiclib check` supports modules declared in `[blackboxes]`: their outputs
are free inputs of the model and their inputs are observed as outputs. It
stops at `inventory` only on an *undeclared* blackbox. With declared
blackboxes, `difftest` and `rtl_equiv` are skipped (they need the blackbox's
behavior), while `reset`, `prove`, `interfaces`, `cuts`, `netlist` and
`spec` run as usual; their results hold for every behavior of the blackbox
outputs.
Differential simulation covers the exercised inputs. A proof can exhaust
its time budget on a design the emitter can model. Full RTL-to-netlist
equivalence for [Metronome v2](../clients/metronome/README.md) remains open.
See [ns_mu](../clients/ns_mu/README.md) for the synthesis-view comparison
and datapath validation.

## 1. The workflow

```text
asiclib init rtl/                 # 1. scaffold design.toml from the RTL (top, clock, reset inferred)
$EDITOR rtl/design.toml           # 2. add what you already have: netlist, interfaces, other revisions
asiclib check rtl/design.toml     # 3. run every step that applies; report.md + report.json
```

`check` is the entry point. The individual commands (`inventory`, `gen`,
`difftest`, `rtl-equiv`, `prove`, `cover`, `safety`, `cuts`, `netlist`, `equiv`, `spec`)
run one step each, with more options, and are what `check` calls. The `reset`
step runs only inside `check` (`--only reset` selects it).

`asiclib cover design.toml --bound 40 [--json]` searches each embedded `cover`
and saves raw witnesses and VCD waveforms under `.asiclib/covers`. When
`prove` refutes an assertion or `difftest` finds a mismatch, the result names a
VCD waveform (open it in GTKWave or Surfer) and a Verilog replay testbench
whose header gives the Icarus commands; `--vcd PATH` picks the waveform
location for a flat proof or difftest.

### CI command and exit codes

```text
asiclib check design.toml --report out/ --json
asiclib check design.toml --only reset --only netlist --report out/ --json
```

The stable v1 CI entry point is `asiclib check`. It accepts these flags.

| Flag | Behavior |
|---|---|
| `--workdir DIR` | Keeps tool files in DIR. The default is `.asiclib` beside the design file. |
| `--report DIR` | Writes `report.json` and `report.md` into DIR. The default is `report/` under the work directory. |
| `--json` | Sends the same JSON object as `report.json` to stdout, with no progress lines. Both report files are still written. |
| `--only STEP` | Repeat to select any of `difftest`, `rtl_equiv`, `reset`, `prove`, `covers`, `safety`, `interfaces`, `cuts`, `netlist`, `equiv`, or `spec`. Inventory and model still gate the run. Unselected steps and selected steps excluded by `[check] skip` or missing a prerequisite are marked SKIP when the gates pass. |
| `--no-cache` | Neither reads nor writes the result cache (also `[check] cache = false`). |
| `--cache-dir DIR` | Keeps the result cache in DIR. The default is `cache/` under the work directory. |
| `--sarif PATH` | Also writes SARIF 2.1.0 for GitHub Code Scanning (see [the report](#6-the-report)). Never changes the exit code. |

**Result cache.** `inventory` and `model` always run. Every later step's PASS
(and a SKIP that follows from configuration alone, such as "no [netlist]
declared") is stored under a key covering every input it depends on:
`inputs_sha256` (RTL sources, include files, effective design settings and the
design file, Liberty and netlist files, stimulus and `[spec]` files), the
elaborated design, the `[check]` options, the asiclib version and frontend
code, every tool's version and binary, the Lean toolchain and library
sources, and comparison revisions for `equiv`. A later run with byte-identical
inputs reuses the entry: a cached PASS is a PASS that Lean (or the simulator,
for `difftest`) checked on the same inputs. FAIL, ERROR, UNKNOWN and VACUOUS
results are never cached. A hit is marked `"cached": true` with its
`cache_key` and original `cached_seconds`. The cache directory is trusted
local state; `asiclib cache info` and `asiclib cache clear` manage it.

**Worker daemon (optional).** `asiclib worker start [--workers N]
[--idle-timeout SEC]`, `stop` and `status` manage a background Lean worker that
keeps the ASIClib library loaded between CLI runs (a small `prove`: about 7 s
→ 2.5 s). It runs the same worker on the same jobs, listens on 127.0.0.1
only and requires a per-start random token kept in a user-only state file
(`~/.asiclib`, or `ASICLIB_STATE_DIR`). It is never required: with no daemon, a
dead one, a bad token or a rebuilt Lean library, `asiclib` uses its in-process
workers unchanged. `ASICLIB_NO_DAEMON=1` disables it.

| Exit | Meaning |
|---|---|
| `0` | Both report files were written and every reported step is PASS or SKIP. |
| `1` | Both report files were written and at least one step is FAIL or ERROR. |
| `2` | Invalid command arguments, invalid top-level design configuration, or an error preparing the work or writing the reports. Read stderr. The report files may be absent, incomplete, or left over from an earlier run. |

CI can archive both report files for exits 0 and 1. If a job requires a
particular proof, also check that the named step's status is PASS. For
example, selecting `--only netlist` for a design without a netlist yields
SKIP for that step.

### The steps

| # | Step | Runs when | PASS means | Tier |
|---|---|---|---|---|
| 1 | `inventory` | always | every cell kind in the elaborated design is modelled | – |
| 2 | `model` | inventory passed | the model representation for the Lean emitter was constructed | – |
| 3 | `difftest` | selected and enabled | the model and iverilog agree on every output bit, every cycle, on random stimulus (an RTL `x` bit is a wildcard) | sanity |
| 4 | `rtl_equiv` | always (unless outside step-miter scope) | the kernel-elaborated Lean definitions (`next`, `out`, `init`, `prop`, `assm`) are formally equivalent by SAT miter to an independently elaborated RTL model without `ir.py` or `emit_lean.py` | 0 |
| 5 | `reset` | `[reset]` is declared | with the reset held active in every cycle, every register bit whose next value does not depend on an input or on a non-reset register reaches its constant within `[check] reset_cycles` cycles. One theorem per constant register field, kernel-checked and audited. Registers still free after reset (ordinary datapath) are reported, not failed | 0 |
| 6 | `prove` | the design has embedded `assert`s | every assertion holds on every cycle from `init`, under every stimulus that meets the top module's `assume`s, with non-vacuity verified (satisfiable assumptions and reachable enable) and theorem `always` audited | 1 |
| 7 | `covers` | the design has embedded `cover`s | every cover search completed through `[check] cover_bound` cycles (default 40) from `init` under the top module's `assume`s. Reached covers carry an untrusted witness and VCD; a cover not reached within the bound is a warning (reachability beyond the bound is unknown), not a failure. ERROR when a search could not run | – |
| 8 | `safety` | the design has a memory that does not fill its address space, a `unique`/`unique0`/`parallel_case` case statement, or an FSM (detected or listed in `[safety] fsm`) | every generated obligation is proved: memory addresses in range on every enabled access, at most one item matching in unique case statements (at least one for case statements listed in `[safety] pmux_full`), and no reachable FSM state that no input can leave. Proofs are invariants re-proved in Lean, as in `prove`, for a derived model (see [the trusted base](#5-the-trusted-base)). FSM states not reached within `[safety] bound` cycles, and unreachable deadlocks, are warnings | 1 |
| 9 | `interfaces` | `[interfaces]` is declared | every protocol rule the design owns holds on every cycle after reset, assuming the rules its environment owns, non-vacuously and audited | 1 |
| 10 | `cuts` | `[cuts]` is declared | the composed model (cut modules as separate Lean models) equals the flat model. Theorems `composed_eq_flat` / `flat_eq_composed` audited | 0 |
| 11 | `netlist` | gate sources and Liberty files are declared | the RTL and gate-level netlist produce the same outputs under every stimulus from corresponding states, subject to any initial RTL state invariant in `rtl_eq_netlist_from`, audited | 0 |
| 12 | `equiv` | `[check] equiv` lists designs | each listed revision or view has the same outputs as this one, under every stimulus. Theorem `a_eq_b` audited | 0 |
| 13 | `spec` | `[spec]` is declared | the user's Lean theorem compiles against the freshly generated RTL model, matches its declared `BoundedRefines`/statement/namespace target, and passes `ASIClib.Audit` (with `allow_compiled = false` rejecting `bv_decide`/`native_decide`) | 2 |

**PASS** means the named check met the condition above. **FAIL** means the
inventory rejected a construct, a comparison found a disagreement, or a
proof obligation failed. **SKIP** means a step was unselected, explicitly
skipped, or inapplicable. **ERROR** means execution did not establish a result,
for example because of a missing tool, a model-construction error, a tool
timeout, or an inconclusive proof search. Logs include diagnostics and any
partial tool output available for a timed-out subprocess.

Steps appear in the table order. If inventory or model is FAIL or ERROR,
the report ends at that gate. After both pass, a failed step does not stop
later steps from running.

**Warnings** never change a status or `ok`. After `model`, `check` warns
about registers that rely on the model's power-on `init = 0` (see
[section 4](#4-the-model-and-its-semantics)): with `[reset]` declared, those
the reset analysis does not pin to a constant and that have no Verilog
`initial` value; without `[reset]`, every register with no `initial` value.
Hardware powers such registers up to an arbitrary value, so a result proved
from `init` may not describe the chip until they are written. The `reset`
step's summary repeats the count. The `covers` step adds a warning for each
cover not reached within its bound.

## 2. `design.toml`

Paths are relative to the file. Every section except `[design]` is optional.
The documented sections, keys, types and defaults below are the v1
configuration contract. Unknown sections and keys are configuration errors.
A populated `[reset]` requires a port and a populated `[netlist]` requires
both source and Liberty lists.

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

[spec]                          # Tier-2 formal specification in Lean
file = "spec/CounterSpec.lean"
theorem = "CounterSpec.rtl_eq_spec"
ref_machine = "CounterSpec.specMachine"
ref_init = "CounterSpec.specInit"
premise = "ASIClib.noPrem"       # optional (only with ref_machine/ref_init)
allow_compiled = false           # optional (default true; false forbids bv_decide/native_decide)

[check]                         # options for `asiclib check`
cycles = 500                    # positive integer random difftest length
reset_cycles = 2                # non-negative integer, initial forced reset cycles
                                # and proof bound (the reset proof uses at least one cycle)
seed = 1                        # integer seed for difftest
timeout = 600                   # finite positive seconds per model-checker engine
cover_bound = 40                # non-negative integer, cycles searched by the covers step
cache = true                    # false: never read or write the result cache
skip = []                       # any of: difftest, rtl_equiv, reset, prove, covers, safety, interfaces, cuts, netlist, equiv, spec
equiv = ["../rev_a/design.toml"]   # revisions or views to prove equal to this one

[safety]                        # options for the `safety` step and `asiclib safety` (all optional)
memory = true                   # memory address-range obligations
pmux = true                     # unique/unique0/parallel_case: at most one case item matches
pmux_full = ["rtl/dec.v:42"]    # case statements (file:line) where at least one item must match
pmux_unique = []                # case statements to check as "at most one" without the attribute
pmux_skip = []                  # case statements to leave out (e.g. a unique case inside an if)
fsm_detect = true               # detect FSM state registers
fsm = ["state_q"]               # registers to check as FSMs even if not detected
fsm_terminal = { state_q = [3] }   # states that may legitimately never be left
bound = 20                      # cycles for FSM state reachability
timeout = 300                   # seconds per proof
cover_timeout = 60              # seconds per reachability search
```

The `safety` step reads `$pmux` `parallel_case` attributes, which Yosys keeps
for `unique`, `unique0` and `(* parallel_case *)`. Yosys marks every mux it
builds `full_case`, so "at least one item matches" is opt-in per case statement
via `pmux_full`. A case statement's obligation holds on every cycle, so a
`unique case` nested in an `if` is also checked when its branch is not taken;
list it in `pmux_skip` if that raises false alarms. FSMs are registers of two or
more bits whose next value is a mux tree of constants and themselves; their
states are those constants, the initial value, and constants the register is
compared against. A deadlock is a state from which no input (with the declared
`[reset]` held inactive) changes the register. It is reported only when
definite, so deadlocks that need particular state contexts can be missed;
without `[reset]`, a reset input counts as an exit.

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
| `axi_lite` | Five `*valid`, `*ready` pairs (1 bit) with payloads `awaddr`, `wdata`, `wstrb`, `bresp`, `araddr`, `rdata`, `rresp`; optional `max_outstanding` (1–255, default 4) | Each channel uses the `valid_ready` stall rule, owned by its source. Ordering, owned by the subordinate: `BVALID` only while an AW and a W handshake from earlier cycles are unanswered; `RVALID` only while an earlier AR is unanswered. The monitor counts outstanding requests, and the environment is assumed to keep at most `max_outstanding` of each kind in flight. That assumption sits on the environment's own pin (the manager's VALID, or the subordinate's READY), so it never constrains the design and cannot make the proof vacuous; raise the bound to cover deeper environments. `role = "manager"` drives AW/W/AR valid and payload plus B/R ready. `"subordinate"` drives the rest. |
| `axi_stream` | `tvalid`, `tready` (1 bit), `tdata`; optional `tlast` (1 bit), `tkeep`, `tstrb`, `tuser`, `tid`, `tdest`; optional `tkeep_nonzero` (0/1, default 0) | After a stall, TVALID stays high, and while it does every mapped payload signal is unchanged. With `tkeep_nonzero = 1`, a presented beat has nonzero TKEEP. `role = "source"` drives TVALID and the payload; `"sink"` drives TREADY. |
| `wishbone` | `cyc`, `stb`, `we`, `ack` (1 bit), `adr`; optional `dat_w`, `sel`, `dat_r`, `err`, `rty` (1 bit) | Classic (non-pipelined) cycles. Master: STB only inside CYC; after CYC && STB without ACK/ERR/RTY, CYC and STB stay high and ADR, WE, SEL (and DAT_W on a write) are unchanged. Slave: a termination only while CYC && STB, and at most one of ACK/ERR/RTY. Aborting by dropping CYC early is outside this profile. `role = "master"` or `"slave"`. |
| `cdc_gray` | `ptr` (one port) | Between consecutive samples on the interface clock, both out of reset, the pointer changes in at most one bit. Set `clock` to the pointer's own clock. `role = "source"`: the design drives it (assertion); `"sink"`: the environment does (assumption), which models a source no faster than the interface clock. |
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

Each rule is labelled `<interface>__<rule>` (for example `m__b_order`); the
label is the check's name in the netlist and in reports. Rules of the form
"trigger implies obligation" are emitted as `if (trigger) assert (obligation)`,
so the non-vacuity audit requires each trigger to be reachable under the
assumptions. In a design with several clocks and a reset, the monitor's
liveness and history registers clear asynchronously with the reset, so a reset
pulse between two edges of an interface's clock leaves no stale history.
Synchronizer structure (a 2-FF synchronizer feeding a destination register) is
a netlist property, not a trace property, and is not checked by monitors.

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
  output reads `en ? D : q` before the edge. A set/reset latch (`$dlatchsr`,
  or `$sr`, which has no enable) reads `((en ? D : q) | set) & ~clr` per bit;
  `$dlatchsr` is a general latch only, never a clock-gate latch. Flip-flops and memories update
  on the edge, and the latch network settles again with the current inputs
  still applied. A latch that closes at the edge retains its pre-edge value.
  Both enable polarities are supported, and an `$adlatch`'s asynchronous clear
  dominates in both phases. General latches require a single-clock or clockless
  design and an acyclic transparent network. Use a flat model if a cut output
  feeds a general latch that needs to settle after an edge.
- **Initial state**: `init` gives each register its Verilog initial value, or
  zero when it has none. Proofs from `init` therefore speak about this power-on
  state. Properties meant to hold "after reset" must say so; interface rules
  do. `asiclib check` warns about registers that depend on this zero default
  (no reset and no `initial` value).
- **x**: undriven nets and `x` constants are *x-choices*, free inputs of the
  model. A theorem quantified over all inputs is quantified over them too.
  An x-choice that comes from an undefined case (for example several `$pmux`
  selects at once) is fixed to what Yosys's own techmap computes.
- **Asynchronous reset** is sampled with the inputs, per flip-flop. While it is
  asserted, a register reads as its reset value; the next step keeps that value,
  because an asserted asynchronous reset dominates the tick. (A synchronous
  reset needs its clock's tick, as in the RTL.)
- **Asynchronous set/clear and load** follow the same rule. A `$dffsr` or
  `$dffsre` bit reads as 0 while its clear is asserted, else as 1 while its set
  is asserted (clear wins, as in Yosys's `simlib`), and the next step keeps
  that value. Each bit has its own set and clear, with their cell polarities. An
  `$aldff` or `$aldffe` reads `AD` while `ALOAD` is asserted, and keeps it at the
  next step. A clock enable (`$dffsre`, `$aldffe`) only gates the tick. These
  cells are lowered onto ordinary `and`/`or`/`not`/`mux` nodes, so every backend
  and the Lean model share one definition.
- **Clock edges.** All flip-flops and memory ports are clocked on the same
  edge. A design with both rising- and falling-edge registers is rejected, and
  the error names one of each.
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
   Yosys-synthesised chip come from it. ASIClib rejects the unwritten memory
   lanes that dropped array writes can leave behind. Differential simulation
   compares the elaborated model with iverilog on the stimulus it runs.
2. **`ASIClib.Cells` and the emitter**, covered by the difftest — and for designs
   within the `rtl_equiv` step-miter scope, formally eliminated by exporting the
   kernel-elaborated Lean definitions (`ASIClib.Export`) with `ASIClib.Cells`
   unfolded via proved lemmas and proving equivalence against an independent
   raw-RTL Yosys elaboration.
3. **The Lean kernel and, for compiled checks, the Lean compiler.**
   `bv_decide` checks SAT certificates by compiled evaluation and can add
   generated axioms to the resulting theorem. `native_decide` uses compiled
   evaluation for scenario checks. Every Lean proof step is checked by
   `ASIClib.Audit` (confirming the exact statement, rejecting `sorryAx` and
   unapproved axioms, and reporting all axioms in `report.json`), and `[spec]`
   supports `allow_compiled = false` to restrict proofs to kernel-only axioms.
4. **The gate-level inputs**, including Yosys's interpretation of the supplied
   Liberty cell models and the configured clock-gate and blackbox boundaries.
   These inputs determine the model a netlist proof checks.
5. **For the `safety` step on designs whose memories exceed the expansion
   limit, the memory abstraction** (`asiclib.safety`). Memories of up to 1024
   bits in total are expanded word by word and re-proved in Lean against the
   real memory model. Above that limit, the derived model replaces each
   memory's read data with a free input. That only adds
   behaviours, so an invariant for the derived model holds for the design, but
   Lean checks the derived model, not this transformation. A counterexample
   that depends on the free read data is reported as UNKNOWN, never as FAIL.

The result cache (`<workdir>/cache`) and the optional worker daemon's state
file are trusted local state: a cached PASS is reused without re-running
Lean. Clear the cache (`asiclib cache clear`) if the directory may have been
tampered with.

The model checkers (`pono` IC3, ABC PDR via `yosys-abc`, and `btormc`/`pono`
BMC for counterexamples and covers), the SAT solver behind `bv_decide`, the
flop matching and the value traces are *untrusted* parts of proof search. An
assertion PASS requires Lean to re-prove the invariant obligations, whichever
engine produced the candidate; the ABC engine declines a design whose AIGER
latches it cannot map back to the model's state bits. `prove`/`interfaces`
additionally run `pono` non-vacuity checks: assumptions must admit a trace and
every assertion enable must be reachable (dead assertions are named).

Counterexample and cover witnesses, VCD waveforms and replay testbenches are
untrusted diagnostics. Errors while writing them are reported as warnings and
never change a verdict.

## 6. The report

`report.json` is the stable machine-readable output for v1. Consumers can
rely on the field names, types, step order, statuses, and exit semantics
documented here. Consumers should tolerate additional fields and use the
structured fields for decisions. Human-readable summaries, tool versions,
and logs are diagnostic text.

`report.json`:

```json
{
  "asiclib": "0.1.0", "design": "...", "top": "...", "source_sha256": "...",
  "inputs_sha256": "...", "started": "2026-11-28T16:00:00", "ok": true,
  "tools": {"yosys": "...", "iverilog": "...", "lake": "...", "pono": "..."},
  "warnings": ["..."],
  "steps": [{"name": "prove", "status": "PASS", "summary": "...", "seconds": 10.6, "log": "..."}]
}
```

`asiclib`, `design`, `top`, `source_sha256`, `inputs_sha256`, and `started` are strings.
`design` is the path passed to `check` and `started` is a local ISO 8601
timestamp. `source_sha256` is a lowercase SHA-256 digest of the ordered
expanded RTL source basenames and contents, or the empty string when
elaboration did not produce a digest. `inputs_sha256` is a lowercase
SHA-256 digest of every input the result depends on beyond the RTL sources
(the design configuration, include files, Liberty files, gate netlists,
`[spec]` files and the like), or the empty string when it was not computed;
compare it, not `source_sha256`, to decide whether a stored report still
applies. `warnings` is a list of strings (possibly empty) that never affects
`ok`; it lists the power-on `init` warnings and unreached covers described
under [the steps](#the-steps).

`ok` is a boolean matching exit 0 versus 1. `tools` has the keys `yosys`,
`iverilog`, `lake`, and `pono`. A version is a string or `null` when
unavailable. Each element of the `steps` array has string fields `name`,
`status`, `summary`, and `log`, and a non-negative number `seconds`. Audited
Lean proof steps also include an `axioms` list of strings recording every
kernel/compiled axiom depended on by the checked theorem(s). A FAIL from
`prove`, `interfaces` or `difftest` may include `vcd_path` and
`testbench_path` strings and an `artifact_warnings` list. The `covers` step
includes a `covers` list with one object per cover (`name`, `origin`,
`status` of `reached`/`unreached`/`error`, `bound`, `engine`, `cycle`,
`witness`, `vcd`, `initial_state`, `inputs`, `error`). The JSON
log retains up to the last 20,000 characters. `report.md` is a human-readable
table with the inputs digest, a Warnings section when there are warnings,
proof axioms, and excerpts from FAIL and ERROR logs.

More optional step fields:

- `prove`/`interfaces`: `failing_assertions` (a list of `{"name", "origin"}`,
  the assertions violated at `fail_cycle` in the counterexample, with the Yosys
  `src` location in `origin`), `fail_cycle`, `dead_assertions` and
  `unwitnessed_assertions` (lists of assertion labels from the per-assertion
  non-vacuity audit), and `vacuity` (its summary).
- `safety`: a `safety` object with `status`, `summary`, lists `memory`,
  `pmux`, `fsm_reach` and `fsm_deadlock` of obligations (`kind`, `name`,
  `origin`, `status`, `detail`, `engine`, `cycle`, `vcd`, `abstract`,
  `register`, `state`, `reachable`, `warning`), `fsms`, `abstracted_memories`
  and `notes`. Obligations with `"warning": true` also appear in `warnings`.
- cache hits: `cached`, `cache_key`, `cached_seconds`; the report has a
  top-level `cache_enabled` boolean.

`--sarif PATH` writes SARIF 2.1.0 for GitHub Code Scanning: FAIL/ERROR steps
are errors (`asiclib/<step>`), located at the failing assertion, inventory
issue or step input where known; dead assertions, unreached covers, unreset
registers and safety warnings are warnings or notes. Locations are relative
to the repository root (`%SRCROOT%`); debug artifact paths go in
`properties` only. Upload it with `github/codeql-action/upload-sarif`.
