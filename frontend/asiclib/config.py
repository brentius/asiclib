"""`design.toml`: what a design is and how to cut it.

```toml
[design]
name = "counter"
top = "counter"
sources = ["rtl/*.v"]          # globs, relative to this file
synthesis = true                # define SYNTHESIS (Yosys's default); false: the simulation view
include_dirs = ["rtl"]
defines = { WIDTH = "8" }

[clock]
port = "clk"                    # optional; inferred when there is exactly one

[reset]
port = "rst_n"                  # optional
active_low = true

[cuts]
modules = []                    # module names kept as separate Lean models (M3)

[blackboxes]
modules = []                    # modules modelled only by a declared contract

[clock_gates]                   # integrated clock gates (M6): GCLK = CLK gated by the enables
ICGx1_ASAP7_75t_R = { clock = "CLK", enable = ["ENA", "SE"], gated = "GCLK" }

[netlist]                       # a gate-level netlist of the same design (M5)
sources = ["gl/top.v"]
liberty = ["lib/cells.lib"]     # cell meaning: `function` and `ff` groups
top = "counter"                 # optional; default [design] top
```
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import tomllib

from asiclib.errors import ASIClibError


@dataclass
class Design:
    name: str
    top: str
    sources: list[Path]
    root: Path
    include_dirs: list[Path] = field(default_factory=list)
    defines: dict[str, str] = field(default_factory=dict)
    clock: str | None = None
    reset: str | None = None
    reset_active_low: bool = True
    cuts: list[str] = field(default_factory=list)
    blackboxes: list[str] = field(default_factory=list)
    netlist: list[Path] = field(default_factory=list)
    liberty: list[Path] = field(default_factory=list)
    netlist_top: str | None = None
    synthesis: bool = True
    clock_gates: dict[str, dict] = field(default_factory=dict)


def _expand(root: Path, patterns: list[str]) -> list[Path]:
    files: list[Path] = []
    for pattern in patterns:
        matches = sorted(root.glob(pattern)) if any(c in pattern for c in "*?[") else [root / pattern]
        if not matches:
            raise ASIClibError(f"source pattern {pattern!r} matched nothing under {root}")
        for path in matches:
            if not path.is_file():
                raise ASIClibError(f"source {path} does not exist")
            if path not in files:
                files.append(path)
    return files


def load(path: str | Path) -> Design:
    """Read a `design.toml`. Paths inside it are relative to the file."""
    path = Path(path).resolve()
    try:
        data = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        raise ASIClibError(f"{path}: {exc}") from exc
    root = path.parent
    design = data.get("design")
    if not isinstance(design, dict) or "top" not in design or "sources" not in design:
        raise ASIClibError(f"{path}: [design] needs `top` and `sources`")
    known = {"design", "clock", "reset", "cuts", "blackboxes", "netlist", "clock_gates"}
    unknown = set(data) - known
    if unknown:
        raise ASIClibError(f"{path}: unknown sections {sorted(unknown)}")
    return Design(
        name=design.get("name", design["top"]),
        top=design["top"],
        sources=_expand(root, list(design["sources"])),
        root=root,
        include_dirs=[root / d for d in design.get("include_dirs", [])],
        defines={str(k): str(v) for k, v in design.get("defines", {}).items()},
        clock=data.get("clock", {}).get("port"),
        reset=data.get("reset", {}).get("port"),
        reset_active_low=bool(data.get("reset", {}).get("active_low", True)),
        cuts=list(data.get("cuts", {}).get("modules", [])),
        blackboxes=list(data.get("blackboxes", {}).get("modules", [])),
        netlist=_expand(root, list(data.get("netlist", {}).get("sources", []))),
        liberty=_expand(root, list(data.get("netlist", {}).get("liberty", []))),
        netlist_top=data.get("netlist", {}).get("top"),
        synthesis=bool(design.get("synthesis", True)),
        clock_gates=_clock_gates(path, data.get("clock_gates", {})),
    )


def _clock_gates(path: Path, raw: dict) -> dict[str, dict]:
    out = {}
    for name, spec in raw.items():
        if not isinstance(spec, dict) or not {"clock", "enable", "gated"} <= set(spec):
            raise ASIClibError(f"{path}: [clock_gates] {name} needs `clock`, `enable` and `gated` pins")
        en = spec["enable"]
        out[name] = {"clock": str(spec["clock"]), "enable": [en] if isinstance(en, str) else list(en),
                     "gated": str(spec["gated"])}
    return out


def from_files(top: str, files: list[str | Path], include_dirs: list[str | Path] = ()) -> Design:
    """A design given on the command line instead of a `design.toml`."""
    sources = [Path(f).resolve() for f in files]
    for source in sources:
        if not source.is_file():
            raise ASIClibError(f"source {source} does not exist")
    return Design(name=top, top=top, sources=sources, root=Path.cwd(),
                  include_dirs=[Path(d).resolve() for d in include_dirs])
