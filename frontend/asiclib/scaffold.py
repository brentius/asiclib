"""`asiclib init`: scaffold a `design.toml` for an existing RTL project.

Only module headers and port declarations are read, with regular expressions:
no Yosys, no simulator. Inference is deliberately conservative. A value is
written to `design.toml` only when it is unambiguous; otherwise the section is
left commented out for the user to fill in.

The top module is the single module that no other module in the sources
instantiates. The clock is a single input named `clk`, `clock` or `*_clk`. The
reset is an input named `rst`, `rst_n`, `reset` or `*rst_n`; it is active low
when its name ends in `_n` or `n`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import json
import re

from asiclib.errors import ASIClibError

# Source globs tried when `--sources` is omitted, in order of preference.
_DEFAULT_SOURCE_GLOBS = ("rtl/*.v", "rtl/*.sv", "src/*.v", "src/*.sv", "*.v", "*.sv")

_MODULE_RE = re.compile(r"\bmodule\s+([A-Za-z_]\w*)", re.I)
_ENDMODULE_RE = re.compile(r"\bendmodule\b", re.I)
_DIRECTION_RE = re.compile(r"\b(input|output|inout)\b", re.I)
_CLOCK_RE = re.compile(r"(?:clk|clock|.*_clk)", re.I)
_RESET_RE = re.compile(r"(?:rst|rst_n|reset|reset_n|.*rst_n)", re.I)

_TYPE_WORDS = {
    "automatic", "bit", "integer", "localparam", "logic", "parameter", "reg",
    "signed", "static", "supply0", "supply1", "tri", "unsigned", "var", "wand",
    "wire", "wor",
}


@dataclass
class Module:
    """What `init` needs from one Verilog module."""

    name: str
    inputs: list[str] = field(default_factory=list)
    outputs: list[str] = field(default_factory=list)
    instances: set[str] = field(default_factory=set)
    body: str = ""


def _strip_noise(text: str) -> str:
    """Blank comments and string literals, so they cannot look like Verilog."""
    out: list[str] = []
    i = 0
    while i < len(text):
        char = text[i]
        if char == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        elif text.startswith("//", i):
            i += 2
            while i < len(text) and text[i] != "\n":
                i += 1
            out.append(" ")
        elif text.startswith("/*", i):
            end = text.find("*/", i + 2)
            i = len(text) if end < 0 else end + 2
            out.append(" ")
        else:
            out.append(char)
            i += 1
    return "".join(out)


def _skip_balanced(text: str, start: int, open_: str, close: str) -> int:
    """The index just past the `close` that balances the `open_` at `start`."""
    depth = 0
    for i in range(start, len(text)):
        if text[i] == open_:
            depth += 1
        elif text[i] == close:
            depth -= 1
            if depth == 0:
                return i + 1
    return -1


def _split_top(text: str, separator: str = ",") -> list[str]:
    """Split at `separator`, ignoring separators inside brackets or braces."""
    parts: list[str] = []
    depth = 0
    start = 0
    for i, char in enumerate(text):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth = max(0, depth - 1)
        elif char == separator and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return [part.strip() for part in parts if part.strip()]


def _port_name(segment: str) -> str | None:
    """The declared name in a port declaration fragment, if there is one."""
    segment = re.sub(r"\[[^\]]*\]", " ", segment)   # packed or unpacked dimensions
    segment = re.sub(r"=.*", " ", segment)          # default values
    for token in re.findall(r"[A-Za-z_]\w*", segment):
        if token.lower() not in _TYPE_WORDS and token.lower() not in ("input", "output", "inout"):
            return token
    return None


def _add_ports(declarations: str, inherited: str | None = None) -> list[tuple[str, str]]:
    """`(direction, name)` for every port in an ANSI or non-ANSI declaration."""
    ports: list[tuple[str, str]] = []
    current = inherited
    for segment in _split_top(declarations):
        match = re.match(r"\s*(input|output|inout)\b", segment, re.I)
        if match:
            current = match.group(1).lower()
            segment = segment[match.end():]
        if current is None or current == "inout":
            continue
        name = _port_name(segment)
        if name:
            ports.append((current, name))
    return ports


def parse(text: str) -> list[Module]:
    """Every module in `text`, with its input/output ports and its body."""
    clean = _strip_noise(text)
    modules: list[Module] = []
    for match in _MODULE_RE.finditer(clean):
        name = match.group(1)
        i = match.end()
        while i < len(clean) and clean[i].isspace():
            i += 1
        if i < len(clean) and clean[i] == "#":       # parameter list
            i += 1
            while i < len(clean) and clean[i].isspace():
                i += 1
            if i < len(clean) and clean[i] == "(":
                end = _skip_balanced(clean, i, "(", ")")
                if end < 0:
                    continue
                i = end
        while i < len(clean) and clean[i].isspace():
            i += 1
        header = ""
        if i < len(clean) and clean[i] == "(":       # port list
            end = _skip_balanced(clean, i, "(", ")")
            if end < 0:
                continue
            header = clean[i + 1:end - 1]
            i = end
        semi = clean.find(";", i)
        if semi < 0:
            continue
        end = _ENDMODULE_RE.search(clean, semi + 1)
        body = clean[semi + 1:end.start()] if end else clean[semi + 1:]
        if _DIRECTION_RE.search(header):              # ANSI header
            ports = _add_ports(header)
        else:                                          # non-ANSI body declarations
            ports = []
            for declaration in re.finditer(r"\b(input|output|inout)\b([^;]*);", body, re.I):
                ports += _add_ports(declaration.group(1) + declaration.group(2))
        inputs = [port for direction, port in ports if direction == "input"]
        outputs = [port for direction, port in ports if direction == "output"]
        modules.append(Module(name, inputs, outputs, body=body))
    return modules


def _instantiates(body: str, name: str) -> bool:
    """Whether `body` contains `name #(...) instance (...)`."""
    for match in re.finditer(rf"\b{re.escape(name)}\b", body):
        i = match.end()
        while i < len(body) and body[i].isspace():
            i += 1
        if i < len(body) and body[i] == "#":
            i += 1
            while i < len(body) and body[i].isspace():
                i += 1
            if i >= len(body) or body[i] != "(":
                continue
            i = _skip_balanced(body, i, "(", ")")
            if i < 0:
                continue
        while i < len(body) and body[i].isspace():
            i += 1
        start = i
        while i < len(body) and (body[i].isalnum() or body[i] == "_"):
            i += 1
        if i == start:
            continue
        while i < len(body) and body[i].isspace():
            i += 1
        if i < len(body) and body[i] == "(":
            return True
    return False


def _default_sources(root: Path) -> list[str]:
    for pattern in _DEFAULT_SOURCE_GLOBS:
        if any(root.glob(pattern)):
            return [pattern]
    return ["rtl/*.v"]


def _files(root: Path, patterns: list[str]) -> list[Path]:
    files: list[Path] = []
    for pattern in patterns:
        if Path(pattern).is_absolute():
            raise ASIClibError(f"source pattern {pattern!r} must be relative to {root}")
        matches = sorted(root.glob(pattern)) if any(c in pattern for c in "*?[") else [root / pattern]
        if not matches:
            raise ASIClibError(f"source pattern {pattern!r} matched nothing under {root}")
        for path in matches:
            if not path.is_file():
                raise ASIClibError(f"source {path} does not exist")
            if path not in files:
                files.append(path)
    return files


def _infer_top(modules: list[Module]) -> Module:
    instantiated = {name for module in modules for name in module.instances}
    roots = [module for module in modules if module.name not in instantiated]
    names = [module.name for module in roots]
    if len(roots) == 1:
        return roots[0]
    if not roots:
        raise ASIClibError("cannot infer the top module: every module is instantiated by another")
    raise ASIClibError(f"cannot infer the top module: {', '.join(names)} are not instantiated; "
                       "pass --top")


def _single(module: Module, pattern: re.Pattern) -> str | None:
    matches = [name for name in module.inputs if pattern.fullmatch(name)]
    return matches[0] if len(matches) == 1 else None


def _active_low(name: str) -> bool:
    return name.lower().endswith("_n") or name.lower().endswith("n")


def _quote(text: str) -> str:
    """A TOML basic string (JSON's escaping is a subset of TOML's)."""
    return json.dumps(text)


def render(*, name: str, top: str, sources: list[str], clock: str | None,
           reset: str | None, active_low: bool | None) -> str:
    lines = [
        "# design.toml: what the design is and how to cut it.",
        "# Generated by `asiclib init`; paths are relative to this file.",
        "# Uncomment and edit the optional sections the design needs.",
        "",
        "[design]",
        f"name = {_quote(name)}",
        f"top = {_quote(top)}",
        f"sources = [{', '.join(_quote(source) for source in sources)}]",
        "# synthesis = true              # define SYNTHESIS (Yosys's default); "
        "false: the simulation view",
        '# include_dirs = ["rtl"]',
        '# defines = { WIDTH = "8" }',
        "",
    ]
    if clock:
        lines += ["[clock]", f"port = {_quote(clock)}", ""]
    else:
        lines += ["# [clock]",
                  '# port = "clk"                  # optional; inferred when there is exactly one',
                  ""]
    if reset:
        lines += [
            "[reset]",
            f"port = {_quote(reset)}",
            f"active_low = {'true' if active_low else 'false'}",
            "",
        ]
    else:
        lines += ["# [reset]", '# port = "rst_n"', "# active_low = true", ""]
    lines += [
        "# [cuts]",
        "# modules = []                   # module names kept as separate Lean models (M3)",
        "",
        "# [blackboxes]",
        "# modules = []                   # modules modelled only by a declared contract",
        "",
        "# [clock_gates]                  # integrated clock gates (M6)",
        '# ICGx1_ASAP7_75t_R = { clock = "CLK", enable = ["ENA", "SE"], gated = "GCLK" }',
        "",
        "# [netlist]                      # a gate-level netlist of the same design (M5)",
        '# sources = ["gl/top.v"]',
        '# liberty = ["lib/cells.lib"]',
        "# top = ...                      # optional; default [design] top",
        "",
    ]
    return "\n".join(lines)


def init(directory: str | Path = ".", *, top: str | None = None,
         sources: list[str] | None = None, clock: str | None = None,
         reset: str | None = None, active_low: bool | None = None,
         force: bool = False) -> Path:
    """Write `design.toml` in `directory`; return its path."""
    root = Path(directory).expanduser().resolve()
    out = root / "design.toml"
    if out.exists() and not force:
        raise ASIClibError(f"{out} already exists; pass --force to overwrite it")
    root.mkdir(parents=True, exist_ok=True)

    patterns = [str(source) for source in sources] if sources else _default_sources(root)
    files = _files(root, patterns)
    modules: list[Module] = []
    seen: set[str] = set()
    for path in files:
        text = path.read_text(encoding="utf-8", errors="replace")
        for module in parse(text):
            if module.name not in seen:
                seen.add(module.name)
                modules.append(module)
    if not modules:
        raise ASIClibError(f"no Verilog modules found in {', '.join(str(f) for f in files)}")
    for module in modules:
        module.instances = {other.name for other in modules
                            if other.name != module.name and _instantiates(module.body, other.name)}

    top_module = next((module for module in modules if module.name == top), None)
    if top is None:
        top_module = _infer_top(modules)
        top = top_module.name
    elif top_module is None:
        raise ASIClibError(f"top module {top!r} not found (modules: "
                           f"{', '.join(module.name for module in modules)})")

    if clock is None:
        clock = _single(top_module, _CLOCK_RE)
    elif clock not in top_module.inputs:
        raise ASIClibError(f"clock {clock!r} is not an input of {top} "
                           f"(inputs: {', '.join(top_module.inputs) or 'none'})")
    if reset is None:
        reset = _single(top_module, _RESET_RE)
    elif reset not in top_module.inputs:
        raise ASIClibError(f"reset {reset!r} is not an input of {top} "
                           f"(inputs: {', '.join(top_module.inputs) or 'none'})")
    if reset is None and active_low is not None:
        raise ASIClibError("--active-low/--active-high needs a reset port; pass --reset")
    if reset is not None and active_low is None:
        active_low = _active_low(reset)

    text = render(name=top, top=top, sources=patterns, clock=clock, reset=reset,
                  active_low=active_low)
    out.write_text(text, encoding="utf-8", newline="\n")
    return out
