"""Differential testing: the generated Lean model against iverilog on the RTL.

The same seeded random stimulus drives both:

* the Lean model, reading one input per line and emitting the output before
  stepping the state, through the Lean worker or the standalone interpreter;
* the original Verilog sources under iverilog, in a generated testbench:
  inputs change at 10n+1, outputs are sampled at 10n+5, the active clock edge
  is at 10(n+1).

Outputs are compared bit by bit. An `x` or `z` bit on the iverilog side is a
wildcard (the model's power-on state is 0 where the RTL has none; the
manifest's x-choices are the other source), and is counted. Any other
difference is a failure: the cycle, the output, and both values are reported.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
import json
import os
from pathlib import Path
import random
import shlex
import shutil
import tempfile

from asiclib import emit_lean, lean_worker, sim, tools, vcd
from asiclib.config import Design
from asiclib.errors import ASIClibError
from asiclib.ir import Model, Ref

REPO = Path(__file__).resolve().parents[2]  # the source checkout; tools.lean_root() at run time


@dataclass
class Result:
    cycles: int
    outputs: list[str]
    wildcards: int = 0
    wild_outputs: set[str] = field(default_factory=set)
    mismatches: list[str] = field(default_factory=list)
    vcd_path: str | None = None
    testbench_path: str | None = None
    artifact_warnings: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)  # hints shown after the mismatches

    @property
    def ok(self) -> bool:
        return not self.mismatches

    def render(self) -> str:
        head = (f"{self.cycles} cycles, {len(self.outputs)} outputs: "
                f"{'AGREE' if self.ok else 'DISAGREE'}"
                f" ({self.wildcards} x/z bits on the RTL side treated as wildcards"
                + (f", in {', '.join(sorted(self.wild_outputs))})" if self.wild_outputs else ")"))
        return "\n".join([head] + [f"  {m}" for m in self.mismatches[:20]]
                         + [f"  note: {n}" for n in self.notes]
                         + vcd.artifact_lines(self.vcd_path, self.testbench_path, self.artifact_warnings))


class _AsyncGuard:
    """Keeps random stimulus clear of a known event-driven simulation divergence.

    The model's asynchronous set/clear and load (`$dffsr`, `$aldff`) are level-
    sensitive (Yosys's `async2sync`; the hardware). iverilog runs the RTL's
    `always @(posedge clk or posedge set ...)` blocks only on edges, so a bit
    whose override stays active from one cycle to the next while its visible
    value moves away from the stored one (a clear released under a still-
    asserted set; AD changing during a load) keeps its old value there until
    the next edge. A row that would do so is redrawn, which the model (through
    `sim.Stepper`) can tell before it is applied. A newly asserted override is
    always fine: it is an edge of an asynchronous control in the RTL too."""

    ATTEMPTS = 20

    def __init__(self, model: Model):
        self.stepper = None
        self.active = None
        if not model.async_watch or not sim.can_simulate(model):
            return
        probes: dict[str, tuple] = {}

        def bits(bus) -> list[tuple[bool, int]]:
            out = []
            for piece in bus:
                for k in range(piece.length):
                    if piece.ref is None:
                        out.append((False, (piece.value >> k) & 1))
                    else:
                        out.append((True, len(probes)))
                        probes[f"p{len(probes)}"] = (piece.ref, piece.lo + k)
            return out

        index = {v.name: k for k, v in enumerate(model.states)}
        self.layout = [(index[state], bits(visible), [(bits(b), level) for b, level in controls], per_bit)
                       for state, visible, controls, per_bit in model.async_watch if state in index]
        try:
            self.stepper = sim.Stepper(model, probes)
        except (ASIClibError, KeyError):  # a transformed model whose watched nodes are gone: no guard
            self.stepper = None

    def _peek(self, row: list[int]) -> tuple[list[list[bool]], bool]:
        S, P = self.stepper.peek(row)
        value = lambda spec: P[spec[1]] if spec[0] else spec[1]
        actives, ok = [], True
        for k, (st, visible, controls, per_bit) in enumerate(self.layout):
            act = [any(value(b[i] if per_bit else b[0]) == level for b, level in controls)
                   for i in range(len(visible))]
            actives.append(act)
            if self.active is not None:
                prev = self.active[k]
                ok = ok and not any(act[i] and prev[i] and value(visible[i]) != (S[st] >> i) & 1
                                    for i in range(len(visible)))
        return actives, ok

    def choose(self, draw, previous: list[int] | None) -> list[int]:
        """The first of up to `ATTEMPTS` drawn rows (then the previous row) that
        keeps clear of the race; the last drawn one if none does."""
        if self.stepper is None:
            return draw()
        candidates = (draw() for _ in range(self.ATTEMPTS))
        last = None
        for row in [*candidates, *([previous] if previous is not None else [])]:
            actives, ok = self._peek(row)
            if ok:
                break
            if last is None:
                last = row
        else:
            row = last
            actives, _ = self._peek(row)
        self.stepper.commit()
        self.active = actives
        return row


def stimulus(model: Model, cycles: int, seed: int, reset: str | None = None,
             reset_active_low: bool = True, reset_cycles: int = 2) -> list[list[int]]:
    """Seeded random input vectors; a named reset is asserted first, then rarely.
    Independent clocks tick during the initial reset window and randomly after
    it. Related clocks tick according to their declared ratios. With
    asynchronous set/clear or load flops, rows that would make an event-driven
    simulation of the RTL diverge from the level-sensitive model are redrawn
    (see `_AsyncGuard`)."""
    rng = random.Random(seed)
    ticks = set(model.tick_fields.values())
    columns = {sig.name: idx for idx, sig in enumerate(model.inputs)}
    ratios = [(columns[model.tick_fields[rel["fast"]]], columns[model.tick_fields[rel["slow"]]],
               rel["ratio"]) for rel in model.clock_relations]
    phases = [0] * len(ratios)
    guard = _AsyncGuard(model)
    rows: list[list[int]] = []
    for n in range(cycles):
        def draw(n=n) -> list[int]:
            row = []
            for sig in model.inputs:
                if sig.name in ticks:
                    row.append(1 if n < reset_cycles else rng.getrandbits(1))
                elif sig.origin == reset and sig.width == 1:
                    active = n < reset_cycles or rng.random() < 0.02
                    row.append(int(active != reset_active_low))
                else:
                    row.append(rng.getrandbits(sig.width) if sig.width else 0)
            # Relations are ordered from their source clocks down. A derived tick
            # can therefore be the source of another clock at the same instant.
            at = list(phases)
            for index, (fast, slow, ratio) in enumerate(ratios):
                at[index] = (at[index] + row[fast]) % ratio
                row[slow] = int(row[fast] and at[index] == 0)
            return row
        row = guard.choose(draw, rows[-1] if rows else None)
        for index, (fast, slow, ratio) in enumerate(ratios):
            phases[index] = (phases[index] + row[fast]) % ratio
        rows.append(row)
    return rows


def read_stimulus(model: Model, path: str | Path) -> list[list[int]]:
    """Input vectors from a file: a header line naming input ports (RTL names),
    then one line per cycle with an integer per named port (decimal, or 0x/0b
    prefixed; negative values wrap to the port width). Ports not named are
    held at 0; blank lines and lines starting with `#` are skipped."""
    lines = [l.split("#", 1)[0].strip() for l in Path(path).read_text(encoding="utf-8").splitlines()]
    lines = [l for l in lines if l]
    if not lines:
        raise ASIClibError(f"{path}: empty stimulus")
    by_name = {s.origin: k for k, s in enumerate(model.inputs)}
    header = lines[0].split()
    for name in header:
        if name not in by_name:
            raise ASIClibError(f"{path}: {name} is not an input of {model.top} "
                               f"(inputs: {', '.join(by_name) or 'none'})")
    cols = [by_name[n] for n in header]
    rows = []
    for ln, line in enumerate(lines[1:], 2):
        toks = line.split()
        if len(toks) != len(cols):
            raise ASIClibError(f"{path}: line {ln} has {len(toks)} values, expected {len(cols)}")
        row = [0] * len(model.inputs)
        for k, t in zip(cols, toks):
            row[k] = int(t, 0) % (1 << model.inputs[k].width) if model.inputs[k].width else 0
        rows.append(row)
    return rows


def write_trace(model: Model, rows: list[list[str]], path: str | Path) -> None:
    """The model's outputs per cycle: a header of RTL output names, then bit strings (MSB first)."""
    names = [s.origin for s, _ in model.outputs]
    Path(path).write_text(" ".join(names) + "\n" + "".join(" ".join(r) + "\n" for r in rows),
                          encoding="utf-8")


def _lean_driver(model: Model, namespace: str, observation: str, eval_name: str | None) -> str:
    fields = ", ".join(f"{s.name} := BitVec.ofNat {s.width} (v.getD {k} 0)"
                       for k, s in enumerate(model.inputs))
    helpers = f"""
namespace {namespace}

private def bin {{w : Nat}} (x : BitVec w) : String := Id.run do
  let mut result := ""
  for k in [:w] do
    result := result.push (if x.getLsbD (w - 1 - k) then '1' else '0')
  return result

private def parseInput (line : String) : Input := Id.run do
  let mut v : Array Nat := #[]
  let mut value := 0
  let mut hasDigit := false
  for c in line do
    if c == ' ' then
      if hasDigit then
        v := v.push value
        value := 0
        hasDigit := false
    else if c.isDigit then
      value := value * 10 + (c.toNat - '0'.toNat)
      hasDigit := true
  if hasDigit then
    v := v.push value
  return {{ {fields} }}

private def observe (s : State) (i : Input) : String :=
{observation}
"""
    if eval_name is not None:
        return helpers + f"""
def {eval_name} (input : String) : String := Id.run do
  if input.isEmpty then return ""
  let lines := input.splitOn "\\n"
  let lines := if input.endsWith "\\n" then lines.dropLast else lines
  let mut s := init
  let mut output : Array String := #[]
  for line in lines do
    let i := parseInput line
    output := output.push (observe s i)
    s := next s i
  return "\\n".intercalate output.toList

end {namespace}
"""
    return helpers + f"""
partial def runStream (h : IO.FS.Stream) (s : State) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let i := parseInput line
  IO.println (observe s i)
  runStream h (next s i)

end {namespace}

def main : IO Unit := do
  {namespace}.runStream (← IO.getStdin) {namespace}.init
"""


def _lean_output_driver(model: Model, namespace: str, eval_name: str | None) -> str:
    shows = "".join(f' ++ " " ++ bin o.{s.name}' for s, _ in model.outputs)
    return _lean_driver(model, namespace, f'  let o := out s i\n  "@out"{shows}', eval_name)


def _lean_main(model: Model, namespace: str) -> str:
    return _lean_output_driver(model, namespace, None)


def _lean_eval_driver(model: Model, namespace: str) -> str:
    return _lean_output_driver(model, namespace, "asiclibDiffRun")


def _run_lean_driver(src: Path, source: str, eval_source: str, fn_name: str,
                     rows: list[list[int]], timeout: float) -> str:
    src.write_text(source, encoding="utf-8")
    input_text = "".join("c " + " ".join(map(str, row)) + "\n" for row in rows)
    if lean_worker.available():
        evaluated = lean_worker.eval_str(src, eval_source, fn_name, input_text,
                                         module_name=src.stem, timeout=timeout)
        if evaluated is not None:
            ok, output, log = evaluated
            if not ok:
                raise ASIClibError(f"the Lean model failed to run:\n{log.strip()[-3000:]}")
            return output
    if tools.is_run_patched():
        cmd = [tools.require("lake"), "env", "lean", "--run", src]
        result = tools.run(cmd, tools.lean_root(), input=input_text, timeout=timeout)
    else:
        lean_cmd, lean_path = tools.lean_env()
        result = tools.run([*lean_cmd, "--run", src], tools.lean_root(), input=input_text,
                           timeout=timeout, env_overrides={"LEAN_PATH": lean_path})
    if result.returncode != 0:
        raise ASIClibError(f"the Lean model failed to run:\n{result.stdout.strip()[-3000:]}")
    return result.stdout


def run_lean(model: Model, rows: list[list[int]], work: Path, timeout: float = 900) -> list[list[str]]:
    ns = f"DiffTest.{model.name}"
    src = work / "DiffTest.lean"
    model_source = emit_lean.emit(model, ns)
    output = _run_lean_driver(src, model_source + _lean_main(model, ns),
                              model_source + _lean_eval_driver(model, ns), f"{ns}.asiclibDiffRun",
                              rows, timeout)
    return [line.split()[1:] for line in output.splitlines() if line.startswith("@out")]


@dataclass
class Replay:
    dumpfile: str
    expected: list[list[str]] | None = None
    checks: set[tuple[int, str]] | None = None
    assertion_cycle: int | None = None
    initial: dict[str, tuple[int, int]] = field(default_factory=dict)

    def start(self) -> list[str]:
        lines = [f"    $dumpfile({json.dumps(self.dumpfile)});", "    $dumpvars(0, asiclib_tb);"]
        for path, (width, value) in self.initial.items():
            lines.append(f"    force dut.{path} = {width}'d{value};")
        if self.initial:
            lines.append("    #0;")
            lines += [f"    release dut.{path};" for path in self.initial]
        return lines

    def sample(self, cycle: int, model: Model) -> list[str]:
        lines = []
        if cycle == self.assertion_cycle:
            lines.append(f'    $display("model assertion failure expected at cycle {cycle}");')
        if self.expected is not None and cycle < len(self.expected):
            for (sig, _), bits in zip(model.outputs, self.expected[cycle]):
                if self.checks is not None and (cycle, sig.name) not in self.checks:
                    continue
                if len(bits) != sig.width or not bits or set(bits) - {"0", "1"}:
                    continue
                # A known disagreement reduces to 1 even when other RTL bits are x/z.
                lines.append(f"    if ((|({sig.origin} ^ {sig.width}'b{bits})) === 1'b1)")
                lines.append('      $error("cycle %0d %s: expected %b, RTL %b", '
                             f"{cycle}, {json.dumps(sig.name)}, {sig.width}'b{bits}, {sig.origin});")
        return lines


def testbench(model: Model, rows: list[list[int]], top: str, *, replay: Replay | None = None) -> str:
    if model.tick_fields:
        return _testbench_multi(model, rows, top, replay=replay)
    ins = [s for s in model.inputs]
    outs = [s for s, _ in model.outputs]
    decl = [f"  reg [{s.width - 1}:0] {s.origin};" for s in ins]
    decl += [f"  wire [{s.width - 1}:0] {s.origin};" for s in outs]
    conns = [f".{s.origin}({s.origin})" for s in ins + outs]
    clk = model.clock
    if clk:
        decl.append(f"  reg {clk};")
        conns.append(f".{clk}({clk})")
    idle, active = ("1", "0") if model.negedge else ("0", "1")
    fmt = " ".join("%b" for _ in outs)
    args = ", ".join(s.origin for s in outs)
    show = f"    #4 $display(\"@out {fmt}\", {args});" if outs else "    #4 $display(\"@out\");"
    lines = ["`timescale 1ns/1ns", "module asiclib_tb;"] + decl + [
        f"  {top} dut ({', '.join(conns)});",
        "  initial begin"]
    if clk:
        lines.append(f"    {clk} = {idle};")
    if replay:
        lines += replay.start()
    for cycle, row in enumerate(rows):
        lines.append("    #1 " + " ".join(f"{s.origin} = {s.width}'d{v};" for s, v in zip(ins, row)))
        lines.append(show)
        if replay:
            lines += replay.sample(cycle, model)
        # idle edge at 10n+7, active edge at 10(n+1): exactly one active edge per cycle
        lines += [f"    #2 {clk} = {idle};", f"    #3 {clk} = {active};"] if clk else ["    #5;"]
    lines += ["    #1 $finish;" if replay else "    $finish;", "  end", "endmodule", ""]
    return "\n".join(lines)


def _testbench_multi(model: Model, rows: list[list[int]], top: str, *, replay: Replay | None = None) -> str:
    """Multi-clock testbench: per model step, raise exactly the clocks whose
    `tick_<clk>` input is true together, then lower them, so the simulator sees
    the same edges (in the same order of instants) as the model."""
    tick_cols = {s.name: k for k, s in enumerate(model.inputs)}
    ticks = {name: tick_cols[field] for name, field in model.tick_fields.items()}
    clocks = list(model.clocks)
    tick_fields = set(model.tick_fields.values())
    ins = [s for s in model.inputs if s.name not in tick_fields]
    outs = [s for s, _ in model.outputs]
    decl = [f"  reg [{s.width - 1}:0] {s.origin};" for s in ins]
    decl += [f"  reg {c};" for c in clocks]
    decl += [f"  wire [{s.width - 1}:0] {s.origin};" for s in outs]
    conns = [f".{s.origin}({s.origin})" for s in ins + outs]
    conns += [f".{c}({c})" for c in clocks]
    fmt = " ".join("%b" for _ in outs)
    args = ", ".join(s.origin for s in outs)
    show = f"    #4 $display(\"@out {fmt}\", {args});" if outs else "    #4 $display(\"@out\");"
    lines = ["`timescale 1ns/1ns", "module asiclib_tb;"] + decl + [
        f"  {top} dut ({', '.join(conns)});",
        "  initial begin"]
    lines += [f"    {c} = 0;" for c in clocks]
    if replay:
        lines += replay.start()
    for cycle, row in enumerate(rows):
        lines.append("    #1 " + " ".join(f"{s.origin} = {s.width}'d{row[tick_cols[s.name]]};" for s in ins))
        lines.append(show)
        if replay:
            lines += replay.sample(cycle, model)
        active = [c for c in clocks if row[ticks[c]] & 1]
        if active:
            lines.append("    #1 " + " ".join(f"{c} = 1;" for c in active))
            lines.append("    #1 " + " ".join(f"{c} = 0;" for c in active))
            lines.append("    #3;")
        else:
            lines.append("    #5;")
    lines += ["    #1 $finish;" if replay else "    $finish;", "  end", "endmodule", ""]
    return "\n".join(lines)


def write_replay(path: Path, model: Model, rows: list[list[int]], replay: Replay,
                 design: Design | None = None, *, formal: bool = False) -> None:
    """Save the shared Icarus testbench with a command that can be run from any directory."""
    flags = []
    if design is not None:
        sources = design.sources
        flags += [f"-I{p.resolve().as_posix()}" for p in design.include_dirs]
        flags += [f"-D{k}={v}" if v else f"-D{k}" for k, v in design.defines.items()]
        synthesis = design.synthesis
    else:
        # Models built by the Python API still retain the Yosys elaboration script.
        sources = []
        synthesis = True
        for line in model.script.splitlines():
            if line.startswith("read_verilog -sv "):
                tokens = shlex.split(line)
                sources.append(Path(tokens[-1]))
                flags += [arg for arg in tokens[2:-1] if arg.startswith(("-I", "-D"))]
                synthesis &= "-nosynthesis" not in tokens[2:-1]
    if formal and synthesis and not any(arg.split("=")[0] == "-DSYNTHESIS" for arg in flags):
        flags.append("-DSYNTHESIS")
    flags += [f"-I{p.as_posix()}" for p in dict.fromkeys(s.resolve().parent for s in sources)]
    cmd = ["-g2012", "-s", "asiclib_tb", "-o", "replay.vvp", *flags, path.as_posix(),
           *([s.resolve().as_posix() for s in sources] or ["rtl_sources.v"])]
    command = shlex.join(cmd)
    header = ["// ASIClib failure replay. Run these commands with Icarus Verilog on PATH.",
              f"// iverilog {command}", "// vvp -n replay.vvp",
              f"// The RTL waveform is written to {replay.dumpfile} in the current directory.",
              "// Cycle numbers are zero-based."]
    if replay.assertion_cycle is not None:
        header.append("// The cycle marker comes from the model; RTL assertions report independently.")
    if not sources:
        header.append("// Replace rtl_sources.v with the RTL source files for the DUT.")
    path.write_text("\n".join(header) + "\n" + testbench(model, rows, design.top if design else model.top,
                                                            replay=replay), encoding="utf-8")


def run_verilog(design: Design, model: Model, rows: list[list[int]], work: Path,
                timeout: float = 900) -> list[list[str]]:
    iverilog, vvp = tools.require("iverilog"), tools.require("vvp")
    for s in model.inputs + [s for s, _ in model.outputs]:
        if "." in s.origin:
            raise ASIClibError(f"difftest does not support blackboxes ({s.origin})")
    tb = work / "asiclib_tb.v"
    tb.write_text(testbench(model, rows, design.top), encoding="utf-8")
    flags = [f"-I{tools.spaceless(d)}" for d in design.include_dirs]
    # Yosys also searches the including file's directory; iverilog needs it spelled out
    flags += [f"-I{tools.spaceless(d)}" for d in dict.fromkeys(Path(s).parent for s in design.sources)]
    flags += [f"-D{k}={v}" if v != "" else f"-D{k}" for k, v in design.defines.items()]
    out = work / "tb.vvp"
    result = tools.run([iverilog, "-g2012", "-o", out, *flags, tb,
                        *[tools.spaceless(s) for s in design.sources]], work)
    if result.returncode != 0:
        raise ASIClibError(f"iverilog failed:\n{result.stdout.strip()[-3000:]}")
    result = tools.run([vvp, "-n", out], work, timeout=timeout)
    if result.returncode != 0:
        raise ASIClibError(f"vvp failed:\n{result.stdout.strip()[-3000:]}")
    return [l.split()[1:] for l in result.stdout.splitlines() if l.startswith("@out")]


def zero_init_rtl(design: Design, work: Path) -> Design:
    """The design as Yosys elaborates it, with every register, memory and `x`
    constant set to 0 (the model's power-on state and x-choice), written back
    as Verilog for iverilog. Separates power-on `x` effects (a register with no
    reset that reaches the outputs) from real model mismatches."""
    from asiclib.yosys import _bare, _q
    if design.clock_gates or design.blackboxes:
        raise ASIClibError("--zero-init needs a design with no clock gates or blackboxes "
                           "(use its simulation view)")
    flags = " ".join([f"-I{_bare(d)}" for d in design.include_dirs] +
                     [f"-D{k}={v}" if v != "" else f"-D{k}" for k, v in design.defines.items()])
    if not design.synthesis:
        flags = ("-nosynthesis " + flags).strip()
    out = work / "rtl_zero_init.v"
    lines = [f"read_verilog -sv {flags} {_q(s)}".replace("  ", " ") for s in design.sources]
    lines += [f"hierarchy -check -top {design.top}", "proc", "memory -nomap", "flatten -noscopeinfo",
              "setundef -zero -init -params", f"write_verilog -noattr {_q(out)}"]
    (work / "zero_init.ys").write_text("\n".join(lines) + "\n", encoding="utf-8")
    result = tools.run([tools.require("yosys"), "-q", "-s", work / "zero_init.ys"], work)
    if result.returncode != 0 or not out.is_file():
        raise ASIClibError(f"Yosys failed writing the zero-initialised RTL:\n{result.stdout.strip()[-3000:]}")
    return replace(design, sources=[out], include_dirs=[], defines={})


def _mismatch_artifacts(result: Result, model: Model, lean: list[list[str]],
                        refs: dict[str, list[list[str]]], rows: list[list[int]] | None,
                        workdir: str | Path | None, vcd_path: str | Path | None,
                        design: Design | None, *, keep_rtl: bool = False,
                        checks: set[tuple[int, str]] | None = None) -> Result:
    if result.ok:
        return result
    try:
        work = vcd.artifact_dir(workdir, "asiclib-mismatch-")
        work.mkdir(parents=True, exist_ok=True)
    except Exception as exc:
        result.artifact_warnings.append(f"could not prepare mismatch artifact directory: {exc}")
        return result

    try:
        path = Path(vcd_path).resolve() if vcd_path is not None else work / "mismatch.vcd"
        if path == work / "mismatch_tb.v":
            raise ValueError("waveform and replay must have different paths")
        path.parent.mkdir(parents=True, exist_ok=True)
        outputs = [sig for sig, _ in model.outputs]
        rtl_key = "iverilog" if "iverilog" in refs else next(iter(refs), "rtl")
        scopes = [("lean.output", lean), ("rtl", refs.get(rtl_key, []))]
        scopes += [(label, trace) for label, trace in refs.items() if label != rtl_key]
        signals = [vcd.signal_var("model.input", sig) for sig in model.inputs]
        signals += [vcd.signal_var("lean.state", sig) for sig in model.states]
        signals += [vcd.signal_var(scope, sig) for scope, _ in scopes for sig in outputs]
        signals += [(*vcd.signal_var("diff", sig)[:2], 1) for sig in outputs]
        states = []
        if rows is not None and model.states and sim.can_simulate(model):
            try:
                states, _ = sim.state_probe_trace(model, rows)
            except Exception as exc:
                result.artifact_warnings.append(f"could not simulate mismatch state trace: {exc}")

        def values_at(trace, cycle, width):
            row = trace[cycle][:width] if cycle < len(trace) else []
            return [*row, *([None] * (width - len(row)))]

        def wave_rows():
            count = max(result.cycles, *(len(trace) for _, trace in scopes))
            for cycle in range(count):
                stimulus_values = values_at(rows or [], cycle, len(model.inputs))
                state = states[cycle] if cycle < len(states) else {}
                compared = [values_at(trace, cycle, len(outputs)) for _, trace in scopes]
                flags = []
                for expected, *actual in zip(*compared):
                    if expected is None or any(value is None for value in actual):
                        flags.append(None)
                    else:
                        flags.append(int(not any(_match(expected, value) for value in actual)))
                yield [*stimulus_values, *(state.get(sig.name) for sig in model.states),
                       *(value for trace in compared for value in trace), *flags]

        vcd.write_vcd(path, signals, wave_rows(), clock=vcd.model_clock(model), negedge=model.negedge)
        result.vcd_path = str(path)
    except Exception as exc:
        result.artifact_warnings.append(f"could not write mismatch VCD: {exc}")

    if rows is None:
        result.artifact_warnings.append("could not write mismatch replay: stimulus was not supplied")
    else:
        try:
            if keep_rtl and design is not None:
                source = work / "rtl_zero_init.v"
                if design.sources[0] != source:
                    shutil.copyfile(design.sources[0], source)
                    design = replace(design, sources=[source])
            path = work / "mismatch_tb.v"
            write_replay(path, model, rows, Replay("mismatch_replay.vcd", expected=lean, checks=checks), design)
            result.testbench_path = str(path)
        except Exception as exc:
            result.artifact_warnings.append(f"could not write mismatch replay: {exc}")
    return result


def compare(model: Model, lean: list[list[str]], rtl: list[list[str]], cycles: int, *,
            rows: list[list[int]] | None = None, design: Design | None = None,
            workdir: str | Path | None = None, vcd_path: str | Path | None = None,
            keep_rtl: bool = False) -> Result:
    names = [s.name for s, _ in model.outputs]
    res = Result(cycles, names)
    if len(lean) != cycles or len(rtl) != cycles:
        res.mismatches.append(f"cycle counts differ: Lean {len(lean)}, iverilog {len(rtl)}, "
                              f"expected {cycles}")
    else:
        for n, (lrow, vrow) in enumerate(zip(lean, rtl)):
            for name, lv, vv in zip(names, lrow, vrow):
                if len(lv) != len(vv):
                    res.mismatches.append(f"cycle {n} {name}: width {len(lv)} vs {len(vv)}")
                    continue
                bad = False
                for lb, vb in zip(lv, vv):
                    if vb in "xXzZ":
                        res.wildcards += 1
                        res.wild_outputs.add(name)
                    elif lb != vb:
                        bad = True
                if bad:
                    res.mismatches.append(f"cycle {n} {name}: model {lv}, RTL {vv}")
    if res.mismatches and model.async_watch:
        res.notes.append("the design has asynchronous set/clear or load flops, which the model treats as "
                         "level-sensitive; an event-driven simulation keeps the old value when such a "
                         "control is released while another stays asserted, or when AD changes during "
                         "a load (the random stimulus avoids this; a stimulus file may not)")
    return _mismatch_artifacts(res, model, lean, {"iverilog": rtl}, rows, workdir, vcd_path,
                               design, keep_rtl=keep_rtl)


def run_yosys_eval(netlist_json: Path, model: Model, rows: list[list[int]], work: Path) -> list[list[str]]:
    """Yosys's own evaluator (`eval`, i.e. `kernel/calc.cc`) on the netlist, one
    vector per command: the exact semantics `ASIClib.Cells` implements, with no
    simulator in between. Combinational designs only."""
    if model.states or model.memories:
        raise ASIClibError("the Yosys evaluator reference is for combinational designs")
    lines = [f'read_json "{Path(netlist_json).as_posix()}"']
    shows = " ".join(f"-show {s.origin}" for s, _ in model.outputs)
    for row in rows:
        sets = " ".join(f"-set {s.origin} {s.width}'b{format(v, f'0{s.width}b')}"
                        for s, v in zip(model.inputs, row))
        lines.append(f"eval {sets} {shows}")
    script = work / "eval.ys"
    script.write_text("\n".join(lines) + "\n", encoding="utf-8")
    result = tools.run([tools.require("yosys"), "-s", script], work)
    if result.returncode != 0:
        raise ASIClibError(f"yosys eval failed:\n{result.stdout.strip()[-3000:]}")
    width = {s.origin: s.width for s, _ in model.outputs}
    blocks: list[dict[str, str]] = []
    for line in result.stdout.splitlines():
        if "Executing EVAL pass" in line:
            blocks.append({})
        elif line.startswith("Eval result:") and blocks:
            name, text = line[len("Eval result:"):].strip().split(" = ", 1)
            name, text = name.lstrip("\\"), text.rstrip(".")
            w = width[name]
            if "'" in text:  # W'bits; Yosys may shorten a run, extend like a Verilog literal
                bits = text.split("'", 1)[1]
                bits = bits[0] * (w - len(bits)) + bits if len(bits) < w else bits
            else:  # small fully-defined values are printed as decimal integers
                bits = format(int(text) % (1 << w), f"0{w}b")
            blocks[-1][name] = bits
    return [[b.get(s.origin, "x" * s.width) for s, _ in model.outputs] for b in blocks]


def difftest_eval(netlist_json: Path, model: Model, cycles: int = 200, seed: int = 1,
                  workdir: str | Path | None = None) -> Result:
    """The model against Yosys's evaluator on the same netlist (combinational)."""
    rows = stimulus(model, cycles, seed)
    with tempfile.TemporaryDirectory(prefix="asiclib-eval-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        lean = run_lean(model, rows, work)
        ref = run_yosys_eval(netlist_json, model, rows, work)
    return compare(model, lean, ref, cycles)


def _match(a: str, b: str) -> bool:
    return len(a) == len(b) and all(y in "xXzZ" or x == y for x, y in zip(a, b))


def compare_any(model: Model, lean: list[list[str]], refs: dict[str, list[list[str]]],
                cycles: int, *, rows: list[list[int]] | None = None, design: Design | None = None,
                workdir: str | Path | None = None, vcd_path: str | Path | None = None) -> Result:
    """Fail only where the model disagrees with *every* reference.

    Each reference has known divergences of its own (iverilog's `**` on an
    all-ones unsigned base; iverilog's extension of wide signed operands;
    Yosys `eval` coercing mixed-signedness cells to unsigned), so a value is
    accepted when at least one independent reference produces it."""
    names = [s.name for s, _ in model.outputs]
    res = Result(cycles, names)
    checks = set()
    for label, trace in refs.items():
        if len(trace) != cycles:
            res.mismatches.append(f"{label}: {len(trace)} cycles, expected {cycles}")
    if not res.mismatches and len(lean) == cycles:
        for n in range(cycles):
            for k, name in enumerate(names):
                if not any(_match(lean[n][k], trace[n][k]) for trace in refs.values()):
                    checks.add((n, name))
                    res.mismatches.append(f"cycle {n} {name}: model {lean[n][k]}, " + ", ".join(
                        f"{label} {trace[n][k]}" for label, trace in refs.items()))
    return _mismatch_artifacts(res, model, lean, refs, rows, workdir, vcd_path, design, checks=checks)


def difftest_any(design: Design, model: Model, netlist_json: Path, cycles: int = 200,
                 seed: int = 1, workdir: str | Path | None = None, *,
                 vcd_path: str | Path | None = None) -> Result:
    """A combinational design against both iverilog and Yosys `eval` (see `compare_any`)."""
    rows = stimulus(model, cycles, seed)
    with tempfile.TemporaryDirectory(prefix="asiclib-any-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        lean = run_lean(model, rows, work)
        refs = {"iverilog": run_verilog(design, model, rows, work),
                "yosys-eval": run_yosys_eval(netlist_json, model, rows, work)}
    return compare_any(model, lean, refs, cycles, rows=rows, design=design,
                       workdir=workdir, vcd_path=vcd_path)


def difftest(design: Design, model: Model, cycles: int = 500, seed: int = 1,
             workdir: str | Path | None = None, reset_cycles: int = 2,
             rows: list[list[int]] | None = None, trace_out: str | Path | None = None,
             timeout: float = 900, zero_init: bool = False,
             rtl_trace_out: str | Path | None = None, *,
             vcd_path: str | Path | None = None) -> Result:
    """`rows` (e.g. from `read_stimulus`) replaces the random stimulus;
    `trace_out` keeps the model's output trace (see `write_trace`), and
    `rtl_trace_out` iverilog's; `zero_init` simulates `zero_init_rtl`."""
    if rows is None:
        rows = stimulus(model, cycles, seed, design.reset, design.reset_active_low, reset_cycles)
    cycles = len(rows)
    with tempfile.TemporaryDirectory(prefix="asiclib-diff-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)

        def simulate_rtl() -> tuple[Design, list[list[str]]]:
            ref = zero_init_rtl(design, work) if zero_init else design
            return ref, run_verilog(ref, model, rows, work, timeout)

        with ThreadPoolExecutor(max_workers=2) as pool:
            lean_run = pool.submit(run_lean, model, rows, work, timeout)
            rtl_run = pool.submit(simulate_rtl)
            lean = lean_run.result()
            if trace_out:
                write_trace(model, lean, trace_out)
            ref, rtl = rtl_run.result()
        if rtl_trace_out:
            write_trace(model, rtl, rtl_trace_out)
        return compare(model, lean, rtl, cycles, rows=rows, design=ref, workdir=workdir,
                       vcd_path=vcd_path, keep_rtl=zero_init and workdir is None)


def _lean_state_driver(model: Model, namespace: str, probes: list[str],
                       eval_name: str | None) -> str:
    paths = emit_lean.field_paths(emit_lean.state_names(model), str)
    shows = "".join(f' ++ " " ++ bin s.{paths[v.name]}' for v in model.states)
    shows += "".join(f' ++ " " ++ bin ({p} s)' for p in probes)
    return _lean_driver(model, namespace, f'  "@st"{shows}', eval_name)


def _lean_state_main(model: Model, namespace: str, probes: list[str] = ()) -> str:
    """A `main` printing every register (not memories) each cycle, before the step,
    then each probe (a def from `emit_lean.probe_def`, taking the state)."""
    return _lean_state_driver(model, namespace, probes, None)


def state_trace(model: Model, rows: list[list[int]], work: Path, *,
                timeout: float = 900) -> list[dict[str, str]]:
    """Each cycle's registers (as bit strings, MSB first) of the Lean model under `rows`."""
    return state_probe_trace(model, rows, work, timeout=timeout)[0]


def state_probe_trace(model: Model, rows: list[list[int]], work: Path,
                      probes: dict[str, tuple[Ref, int]] | None = None, *, timeout: float = 900
                      ) -> tuple[list[dict[str, str]], dict[str, list[str]]]:
    """The registers per cycle, and the bit each probe takes, where a probe is
    `(wire Ref, bit)` evaluated on that cycle's state (`emit_lean.probe_def`)."""
    if not os.environ.get("ASICLIB_LEAN_TRACE") and sim.can_simulate(model):
        return sim.state_probe_trace(model, rows, probes)
    ns = f"StateTrace.{model.name}"
    probes = probes or {}
    defs: list[str] = []
    for name, (ref, bit) in probes.items():
        lines, _ = emit_lean.probe_def(model, name, ref, bit)
        defs += lines
    src = work / f"StateTrace{model.name}.lean"
    text = emit_lean.emit(model, ns)
    if defs:
        # inside the model namespace, so `State` and `Cells` mean what they do there
        head, tail = text.rsplit(f"end {ns}", 1)
        text = head + "\n".join(defs) + f"\nend {ns}" + tail
    output = _run_lean_driver(src, text + _lean_state_main(model, ns, list(probes)),
                              text + _lean_state_driver(model, ns, list(probes), "asiclibStateRun"),
                              f"{ns}.asiclibStateRun", rows, timeout)
    out, values = [], {p: [] for p in probes}
    for line in output.splitlines():
        if line.startswith("@st"):
            vals = line.split()[1:]
            out.append({v.name: x for v, x in zip(model.states, vals)})
            for k, p in enumerate(probes):
                values[p].append(vals[len(model.states) + k])
    return out, values
