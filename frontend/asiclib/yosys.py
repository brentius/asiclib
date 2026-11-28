"""Elaborate a design with Yosys into the normalised netlist the emitter reads.

The recipe is fixed, recorded with every result and hashed with the sources,
so a generated model always names the exact netlist it came from:

* `read_verilog -sv` with the design's include directories and defines;
* `blackbox` for modules modelled only by a contract;
* `hierarchy -check -top`; `keep_hierarchy` cleared everywhere, then set on
  the cut modules and their parameterised copies; `proc`;
* `memory -nomap` (memories stay word-level `$mem_v2` cells, not flip-flops),
  *before* flattening, so a memory never absorbs a register from another
  module: the flat and the cut netlists then have the same registers (M3);
* `flatten -noscopeinfo` (everything else is inlined; no scope metadata cells);
* `opt_expr; opt_clean` (constant folding and dead-net removal only);
* `dffunmap` (enable and sync-reset flip-flop variants become plain `$dff` /
  `$adff` plus muxes, so the emitter only meets the basic kinds);
* `opt_clean`, `write_json`.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
import tempfile

from asiclib import tools
from asiclib.config import Design
from asiclib.errors import ASIClibError
from asiclib.netlist import Netlist


def _q(value: str | Path) -> str:
    text = str(value).replace("\\", "/")
    if '"' in text:
        raise ASIClibError(f"path or value contains a double quote: {text}")
    return f'"{text}"'


def _bare(value: str | Path) -> str:
    """A path for a flag Yosys does not unquote (`-I`): no quotes, so no spaces."""
    text = str(value).replace("\\", "/")
    if any(c in text for c in ' "'):
        raise ASIClibError(f"include directory {text!r} contains a space or quote; Yosys cannot take it")
    return text


def _defined_modules(design: Design) -> set[str]:
    names = set()
    for source in design.sources:
        try:
            text = source.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        names |= set(re.findall(r"^\s*module\s+([A-Za-z_][A-Za-z0-9_$]*)", text, re.M))
    return names


def script(design: Design, out_json: Path) -> str:
    """The Yosys script for `design`."""
    lines = []
    flags = " ".join([f"-I{_bare(d)}" for d in design.include_dirs] +
                     [f"-D{k}={v}" if v != "" else f"-D{k}" for k, v in design.defines.items()])
    if not design.synthesis:
        flags = ("-nosynthesis " + flags).strip()
    for source in design.sources:
        lines.append(f"read_verilog -sv {flags} {_q(source)}".replace("  ", " "))
    defined = _defined_modules(design)
    for module, pins in design.clock_gates.items():
        if module in defined:  # a behavioural model: replaced by its cycle-level meaning
            lines.append(f"blackbox {module}")
        else:  # a library cell: declare its pins
            ports = [f"input {p}" for p in [pins["clock"]] + pins["enable"]] + [f"output {pins['gated']}"]
            lines += ["read_verilog -lib <<EOT", f"module {module}({', '.join(ports)}); endmodule", "EOT"]
    for module in design.blackboxes:
        lines.append(f"blackbox {module}")
    lines.append(f"hierarchy -check -top {design.top}")
    # only the declared cuts keep their hierarchy (RTL may carry its own `keep_hierarchy`)
    lines.append("setattr -mod -unset keep_hierarchy *")
    # a parameterised instance's module is a copy named `$paramod\<module>\<params>`
    for module in design.cuts:
        lines.append(f"setattr -mod -set keep_hierarchy 1 {module} $paramod\\{module}\\*")
    lines.append("proc")
    lines += ["memory -nomap", "flatten -noscopeinfo", "opt_expr", "opt_clean", "dffunmap", "opt_clean",
              f"write_json {_q(out_json)}"]
    return "\n".join(lines) + "\n"


def source_digest(design: Design) -> str:
    """SHA-256 over the source names and contents, in order."""
    digest = hashlib.sha256()
    for source in design.sources:
        digest.update(source.name.encode() + b"\0" + hashlib.sha256(source.read_bytes()).digest())
    return digest.hexdigest()


def elaborate(design: Design, workdir: str | Path | None = None) -> Netlist:
    """Run Yosys on `design` and return the parsed netlist."""
    yosys = tools.require("yosys")
    with tempfile.TemporaryDirectory(prefix="asiclib-") as tmp:
        work = (Path(workdir) if workdir else Path(tmp)).resolve()
        work.mkdir(parents=True, exist_ok=True)
        out_json = work / "design.json"
        text = script(design, out_json)
        (work / "elaborate.ys").write_text(text, encoding="utf-8")
        result = tools.run([yosys, "-q", "-s", work / "elaborate.ys"], work)
        if result.returncode != 0 or not out_json.is_file():
            raise ASIClibError(f"Yosys elaboration failed:\n{result.stdout.strip()}")
        data = json.loads(out_json.read_text(encoding="utf-8"))
    return Netlist.from_json(data, top=design.top, script=text, digest=source_digest(design),
                             log=result.stdout)


def netlist_script(design: Design, out_json: Path) -> str:
    """The recipe for a gate-level netlist (M5): the Liberty cells as
    behavioural modules (`read_liberty` without `-lib`: `function` and `ff`
    groups become gates and flip-flops), the netlist, then flattening. No
    optimisation: the model is the netlist as written."""
    if not design.netlist or not design.liberty:
        raise ASIClibError("the design declares no gate-level netlist ([netlist] sources and liberty)")
    lines = [f"read_liberty {_q(lib)}" for lib in design.liberty]
    lines += [f"read_verilog -sv {_q(src)}" for src in design.netlist]
    lines += [f"hierarchy -check -top {design.netlist_top or design.top}", "proc",
              "flatten -noscopeinfo", "opt_clean", "dffunmap", "opt_clean", f"write_json {_q(out_json)}"]
    return "\n".join(lines) + "\n"


def netlist_digest(design: Design) -> str:
    digest = hashlib.sha256()
    for f in design.liberty + design.netlist:
        digest.update(f.name.encode() + b"\0" + hashlib.sha256(f.read_bytes()).digest())
    return digest.hexdigest()


def elaborate_netlist(design: Design, workdir: str | Path | None = None) -> Netlist:
    """The gate-level netlist, flattened onto the Liberty cells' behaviour."""
    yosys = tools.require("yosys")
    with tempfile.TemporaryDirectory(prefix="asiclib-gl-") as tmp:
        work = (Path(workdir) if workdir else Path(tmp)).resolve()
        work.mkdir(parents=True, exist_ok=True)
        out_json = work / "netlist.json"
        text = netlist_script(design, out_json)
        (work / "netlist.ys").write_text(text, encoding="utf-8")
        result = tools.run([yosys, "-q", "-s", work / "netlist.ys"], work)
        if result.returncode != 0 or not out_json.is_file():
            raise ASIClibError(f"Yosys failed on the netlist:\n{result.stdout.strip()}")
        data = json.loads(out_json.read_text(encoding="utf-8"))
    return Netlist.from_json(data, top=design.netlist_top or design.top, script=text,
                             digest=netlist_digest(design), log=result.stdout)
