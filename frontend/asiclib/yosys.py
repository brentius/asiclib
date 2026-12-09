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

from collections import deque
from dataclasses import asdict, replace
import hashlib
import json
import re
from os.path import relpath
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


def script(design: Design, out_json: Path, read_dff: bool = True) -> str:
    """The Yosys script for `design`. `read_dff=False` keeps the registers in front
    of or behind a memory read port as flip-flops (`memory -nordff`), as a
    synthesis flow that maps its ROMs to logic leaves them: for netlist comparison."""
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
    lines += ["memory -nomap" + ("" if read_dff else " -nordff"), "flatten -noscopeinfo", "opt_expr", "opt_clean", "dffunmap", "opt_clean",
              f"write_json {_q(out_json)}"]
    return "\n".join(lines) + "\n"


def source_digest(design: Design) -> str:
    """SHA-256 over the source names and contents, in order."""
    digest = hashlib.sha256()
    for source in design.sources:
        digest.update(source.name.encode() + b"\0" + hashlib.sha256(source.read_bytes()).digest())
    return digest.hexdigest()


# Consume comments and strings as whole tokens so their contents cannot be
# mistaken for directives. Only a literal include filename is captured.
_VERILOG_INCLUDE = re.compile(
    r'//[^\r\n]*|/\*.*?(?:\*/|\Z)|"(?:\\.|[^"\\])*"'
    r'|`include(?:\s|/\*(?:(?!\*/).)*\*/)*"([^"\r\n]+)"', re.DOTALL,
)


def inputs_digest(design: Design, design_path: str | Path | None = None) -> str:
    """Hash effective verification settings and the files they use.

    Follow literal RTL includes in source order, scanning each resolved header
    once. Keep unresolved include names in the digest for incomplete trees.
    """
    def path_name(path: Path) -> str:
        try:
            return Path(relpath(path, design.root)).as_posix()
        except ValueError:  # Paths on different Windows drives have no relative form.
            return path.as_posix()

    def file_record(path: Path, data: bytes | None = None) -> tuple[str, str]:
        if data is None:
            with path.open("rb") as stream:
                digest = hashlib.file_digest(stream, "sha256")
        else:
            digest = hashlib.sha256(data)
        return path_name(path), digest.hexdigest()

    sources = []
    pending = deque()
    for source in design.sources:
        data = source.read_bytes()
        sources.append(file_record(source, data))
        pending.append((source, data))

    seen = {source.resolve() for source in design.sources}
    includes = []
    unresolved = []
    while pending:
        path, data = pending.popleft()
        for token in _VERILOG_INCLUDE.finditer(data.decode("utf-8", errors="replace")):
            filename = token.group(1)
            if filename is None:
                continue
            candidates = (directory / filename for directory in (path.parent, *design.include_dirs))
            header = next((candidate for candidate in candidates if candidate.is_file()), None)
            if header is None:
                unresolved.append((path_name(path), filename))
                continue
            resolved = header.resolve()
            if resolved not in seen:
                seen.add(resolved)
                header_data = header.read_bytes()
                includes.append(file_record(header, header_data))
                pending.append((header, header_data))

    settings = asdict(design)
    for key in ("root", "sources", "liberty", "netlist"):
        del settings[key]
    payload = {
        "settings": settings,
        "sources": sources,
        "includes": includes,
        "unresolved_includes": unresolved,
        "liberty": [file_record(path) for path in design.liberty],
        "netlist": [file_record(path) for path in design.netlist],
    }
    optional_files = {
        "design_file": Path(design_path) if design_path is not None else None,
        "netlist_stimulus": design.netlist_stimulus,
        "spec_file": design.spec.file if design.spec is not None else None,
    }
    for key, path in optional_files.items():
        if path is not None and path.is_file():
            payload[key] = file_record(path)
    canonical = json.dumps(payload, default=path_name, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def check_log(text: str) -> None:
    """Fail closed on what Yosys's front end does silently.

    A memory lane that is constant `x` (never written, no initial contents) has
    no meaning in a working design; it is what Yosys leaves when it drops the
    writes to an unpacked array, e.g. an output port connected to a
    concatenation of array elements (`.q({x[n], y[n]})`): iverilog and
    Verilator drive the elements, Yosys silently does not, so the model (and a
    Yosys-synthesised chip) would differ from simulation."""
    lanes = sorted(set(re.findall(r"^(\S+): removing const-x lane", text, re.M)))
    if lanes:
        raise ASIClibError(
            "Yosys found memories that are never written and have no initial contents: "
            + ", ".join(lanes[:10]) + (" ..." if len(lanes) > 10 else "")
            + ". Yosys's front end drops writes to an unpacked array through an output port "
              "connected to a concatenation of its elements (`.q({x[n], y[n]})`); connect a "
              "packed vector and split it with an `assign` instead")


def elaborate(design: Design, workdir: str | Path | None = None, read_dff: bool = True) -> Netlist:
    """Run Yosys on `design` and return the parsed netlist."""
    yosys = tools.require("yosys")
    with tempfile.TemporaryDirectory(prefix="asiclib-") as tmp:
        work = (Path(workdir) if workdir else Path(tmp)).resolve()
        work.mkdir(parents=True, exist_ok=True)
        out_json = work / "design.json"
        text = script(design, out_json, read_dff)
        (work / "elaborate.ys").write_text(text, encoding="utf-8")
        log = work / "elaborate.log"
        result = tools.run([yosys, "-q", "-l", log, "-s", work / "elaborate.ys"], work)
        if result.returncode != 0 or not out_json.is_file():
            raise ASIClibError(f"Yosys elaboration failed:\n{result.stdout.strip()}")
        check_log(log.read_text(encoding="utf-8", errors="replace") if log.is_file() else "")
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
    # cells whose outputs have no `function` (clock gates written as a statetable) are skipped;
    # a netlist that instantiates one then fails `hierarchy -check`, so this stays fail-closed
    lines = [f"read_liberty -ignore_miss_func {_q(lib)}" for lib in design.liberty]
    lines += [f"read_verilog -sv {_q(src)}" for src in design.netlist]
    # declared clock gates that are library cells with no `function` (statetable ICGs): pins only;
    # the IR models their gated clocks as enables, exactly as on the RTL side
    defined = _defined_modules(replace(design, sources=design.netlist))
    for module, pins in design.clock_gates.items():
        if module in defined:
            lines.append(f"blackbox {module}")
        else:
            ports = [f"input {p}" for p in [pins["clock"]] + pins["enable"]] + [f"output {pins['gated']}"]
            lines += ["read_verilog -lib -overwrite <<EOT", f"module {module}({', '.join(ports)}); endmodule", "EOT"]
    for module in design.blackboxes:
        if module in defined:
            lines.append(f"blackbox {module}")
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
