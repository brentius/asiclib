"""Differential testing: the generated Lean model against iverilog on the RTL.

The same seeded random stimulus drives both:

* the Lean model, emitted to a standalone file with a `main` that reads one
  input vector per line and prints `out s i` before stepping `next s i`, run
  with `lake env lean --run` (the interpreter, so no build is needed);
* the original Verilog sources under iverilog, in a generated testbench:
  inputs change at 10n+1, outputs are sampled at 10n+5, the active clock edge
  is at 10(n+1).

Outputs are compared bit by bit. An `x` or `z` bit on the iverilog side is a
wildcard (the model's power-on state is 0 where the RTL has none; the
manifest's x-choices are the other source), and is counted. Any other
difference is a failure: the cycle, the output, and both values are reported.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import random
import tempfile

from asiclib import emit_lean, tools
from asiclib.config import Design
from asiclib.errors import ASIClibError
from asiclib.ir import Model

REPO = Path(__file__).resolve().parents[2]


@dataclass
class Result:
    cycles: int
    outputs: list[str]
    wildcards: int = 0
    wild_outputs: set[str] = field(default_factory=set)
    mismatches: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return not self.mismatches

    def render(self) -> str:
        head = (f"{self.cycles} cycles, {len(self.outputs)} outputs: "
                f"{'AGREE' if self.ok else 'DISAGREE'}"
                f" ({self.wildcards} x/z bits on the RTL side treated as wildcards"
                + (f", in {', '.join(sorted(self.wild_outputs))})" if self.wild_outputs else ")"))
        return "\n".join([head] + [f"  {m}" for m in self.mismatches[:20]])


def stimulus(model: Model, cycles: int, seed: int, reset: str | None = None,
             reset_active_low: bool = True, reset_cycles: int = 2) -> list[list[int]]:
    """Seeded random input vectors; a named reset is asserted first, then rarely."""
    rng = random.Random(seed)
    rows = []
    for n in range(cycles):
        row = []
        for sig in model.inputs:
            if sig.origin == reset and sig.width == 1:
                active = n < reset_cycles or rng.random() < 0.02
                row.append(int(active != reset_active_low))
            else:
                row.append(rng.getrandbits(sig.width) if sig.width else 0)
        rows.append(row)
    return rows


def _lean_main(model: Model, namespace: str) -> str:
    fields = ", ".join(f"{s.name} := BitVec.ofNat {s.width} (v.getD {k} 0)"
                       for k, s in enumerate(model.inputs))
    shows = "".join(f" ++ \" \" ++ bin o.{s.name}" for s, _ in model.outputs)
    return f"""
open {namespace} in
def bin {{w : Nat}} (x : BitVec w) : String :=
  String.ofList ((List.range w).reverse.map fun k => if x.getLsbD k then '1' else '0')

open {namespace} in
partial def loop (h : IO.FS.Stream) (s : State) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let toks := (line.splitOn " ").map (fun t => String.ofList (t.toList.filter Char.isDigit))
  let v : List Nat := (toks.filter (· ≠ "")).map String.toNat!
  let i : Input := {{ {fields} }}
  let o := out s i
  IO.println ("@out"{shows})
  loop h (next s i)

def main : IO Unit := do
  loop (← IO.getStdin) {namespace}.init
"""


def run_lean(model: Model, rows: list[list[int]], work: Path) -> list[list[str]]:
    lake = tools.require("lake")
    ns = f"DiffTest.{model.name}"
    src = work / "DiffTest.lean"
    src.write_text(emit_lean.emit(model, ns) + _lean_main(model, ns), encoding="utf-8")
    text = "".join("c " + " ".join(map(str, row)) + "\n" for row in rows)
    result = tools.run([lake, "env", "lean", "--run", src], REPO, input=text)
    if result.returncode != 0:
        raise ASIClibError(f"the Lean model failed to run:\n{result.stdout.strip()[-3000:]}")
    return [l.split()[1:] for l in result.stdout.splitlines() if l.startswith("@out")]


def testbench(model: Model, rows: list[list[int]], top: str) -> str:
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
    for row in rows:
        lines.append("    #1 " + " ".join(f"{s.origin} = {s.width}'d{v};" for s, v in zip(ins, row)))
        lines.append(show)
        # idle edge at 10n+7, active edge at 10(n+1): exactly one active edge per cycle
        lines += [f"    #2 {clk} = {idle};", f"    #3 {clk} = {active};"] if clk else ["    #5;"]
    lines += ["    $finish;", "  end", "endmodule", ""]
    return "\n".join(lines)


def run_verilog(design: Design, model: Model, rows: list[list[int]], work: Path) -> list[list[str]]:
    iverilog, vvp = tools.require("iverilog"), tools.require("vvp")
    for s in model.inputs + [s for s, _ in model.outputs]:
        if "." in s.origin:
            raise ASIClibError(f"difftest does not support blackboxes ({s.origin})")
    tb = work / "asiclib_tb.v"
    tb.write_text(testbench(model, rows, design.top), encoding="utf-8")
    flags = [f"-I{d}" for d in design.include_dirs]
    flags += [f"-D{k}={v}" if v != "" else f"-D{k}" for k, v in design.defines.items()]
    out = work / "tb.vvp"
    result = tools.run([iverilog, "-g2012", "-o", out, *flags, tb, *design.sources], work)
    if result.returncode != 0:
        raise ASIClibError(f"iverilog failed:\n{result.stdout.strip()[-3000:]}")
    result = tools.run([vvp, "-n", out], work)
    if result.returncode != 0:
        raise ASIClibError(f"vvp failed:\n{result.stdout.strip()[-3000:]}")
    return [l.split()[1:] for l in result.stdout.splitlines() if l.startswith("@out")]


def compare(model: Model, lean: list[list[str]], rtl: list[list[str]], cycles: int) -> Result:
    names = [s.name for s, _ in model.outputs]
    res = Result(cycles, names)
    if len(lean) != cycles or len(rtl) != cycles:
        res.mismatches.append(f"cycle counts differ: Lean {len(lean)}, iverilog {len(rtl)}, "
                              f"expected {cycles}")
        return res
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
    return res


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
                cycles: int) -> Result:
    """Fail only where the model disagrees with *every* reference.

    Each reference has known divergences of its own (iverilog's `**` on an
    all-ones unsigned base; iverilog's extension of wide signed operands;
    Yosys `eval` coercing mixed-signedness cells to unsigned), so a value is
    accepted when at least one independent reference produces it."""
    names = [s.name for s, _ in model.outputs]
    res = Result(cycles, names)
    for label, rows in refs.items():
        if len(rows) != cycles:
            res.mismatches.append(f"{label}: {len(rows)} cycles, expected {cycles}")
    if res.mismatches or len(lean) != cycles:
        return res
    for n in range(cycles):
        for k, name in enumerate(names):
            if not any(_match(lean[n][k], rows[n][k]) for rows in refs.values()):
                res.mismatches.append(f"cycle {n} {name}: model {lean[n][k]}, " + ", ".join(
                    f"{label} {rows[n][k]}" for label, rows in refs.items()))
    return res


def difftest_any(design: Design, model: Model, netlist_json: Path, cycles: int = 200,
                 seed: int = 1, workdir: str | Path | None = None) -> Result:
    """A combinational design against both iverilog and Yosys `eval` (see `compare_any`)."""
    rows = stimulus(model, cycles, seed)
    with tempfile.TemporaryDirectory(prefix="asiclib-any-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        lean = run_lean(model, rows, work)
        refs = {"iverilog": run_verilog(design, model, rows, work),
                "yosys-eval": run_yosys_eval(netlist_json, model, rows, work)}
    return compare_any(model, lean, refs, cycles)


def difftest(design: Design, model: Model, cycles: int = 500, seed: int = 1,
             workdir: str | Path | None = None, reset_cycles: int = 2) -> Result:
    rows = stimulus(model, cycles, seed, design.reset, design.reset_active_low, reset_cycles)
    with tempfile.TemporaryDirectory(prefix="asiclib-diff-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        lean = run_lean(model, rows, work)
        rtl = run_verilog(design, model, rows, work)
    return compare(model, lean, rtl, cycles)


def _lean_state_main(model: Model, namespace: str) -> str:
    """A `main` printing every register (not memories) each cycle, before the step."""
    fields = ", ".join(f"{s.name} := BitVec.ofNat {s.width} (v.getD {k} 0)"
                       for k, s in enumerate(model.inputs))
    names = emit_lean.state_names(model)
    shows = "".join(f" ++ \" \" ++ bin s.{emit_lean.field_path(names, v.name, str)}" for v in model.states)
    return f"""
open {namespace} in
def bin {{w : Nat}} (x : BitVec w) : String :=
  String.ofList ((List.range w).reverse.map fun k => if x.getLsbD k then '1' else '0')

open {namespace} in
partial def loop (h : IO.FS.Stream) (s : State) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let toks := (line.splitOn " ").map (fun t => String.ofList (t.toList.filter Char.isDigit))
  let v : List Nat := (toks.filter (· ≠ "")).map String.toNat!
  let i : Input := {{ {fields} }}
  IO.println ("@st"{shows})
  loop h (next s i)

def main : IO Unit := do
  loop (← IO.getStdin) {namespace}.init
"""


def state_trace(model: Model, rows: list[list[int]], work: Path) -> list[dict[str, str]]:
    """Each cycle's registers (as bit strings, MSB first) of the Lean model under `rows`."""
    lake = tools.require("lake")
    ns = f"StateTrace.{model.name}"
    src = work / f"StateTrace{model.name}.lean"
    src.write_text(emit_lean.emit(model, ns) + _lean_state_main(model, ns), encoding="utf-8")
    text = "".join("c " + " ".join(map(str, row)) + "\n" for row in rows)
    result = tools.run([lake, "env", "lean", "--run", src], REPO, input=text)
    if result.returncode != 0:
        raise ASIClibError(f"the Lean model failed to run:\n{result.stdout.strip()[-3000:]}")
    out = []
    for line in result.stdout.splitlines():
        if line.startswith("@st"):
            vals = line.split()[1:]
            out.append({v.name: x for v, x in zip(model.states, vals)})
    return out
