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
port = "clk"                    # one clock: optional, inferred when there is exactly one
# ports = ["clk_a", "clk_b"]    # several independent clock domains
# related = [{ fast = "clk_a", slow = "clk_b", ratio = 4 }]   # clk_a = 4 x clk_b, phase-aligned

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
stimulus = "netlist_stimulus.txt" # optional; input vectors for matching state

[interfaces.out]                # standard handshakes on the ports (asiclib.protocols)
protocol = "valid_ready"        # or "req_ack", "apb", "axi_lite", "spi"
role = "source"                 # the design drives valid/data ("sink": it drives ready)
valid = "o_valid"
ready = "o_ready"
data = ["o_data"]

[spec]                          # Tier-2 formal specification in Lean
file = "spec/CounterSpec.lean"
theorem = "CounterSpec.rtl_eq_spec"
ref_machine = "CounterSpec.specMachine"
ref_init = "CounterSpec.specInit"
premise = "ASIClib.noPrem"
allow_compiled = true

[check]                         # what `asiclib check` runs (all optional)
cycles = 500                    # random difftest length
reset_cycles = 2                # cycles the reset is held at the start of the difftest,
                                # and the bound for the `reset` step
timeout = 600                   # seconds per model-checker engine
skip = []                       # steps to leave out: difftest, rtl_equiv, reset, prove, interfaces, cuts, netlist, equiv, spec
equiv = []                      # other design.toml files (revisions, views) to prove equal
```
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
from pathlib import Path
import tomllib

from asiclib import protocols
from asiclib.errors import ASIClibError


@dataclass
class SpecConfig:
    file: Path
    theorem: str
    ref_machine: str | None = None
    ref_init: str | None = None
    premise: str = "ASIClib.noPrem"
    statement: str | None = None
    model_module: str | None = None
    namespace: str | None = None
    allow_compiled: bool = True


@dataclass
class Design:
    name: str
    top: str
    sources: list[Path]
    root: Path
    include_dirs: list[Path] = field(default_factory=list)
    defines: dict[str, str] = field(default_factory=dict)
    clock: str | None = None
    clock_ports: list[str] = field(default_factory=list)  # every declared clock domain, in order
    clock_relations: list[dict] = field(default_factory=list)  # [clock] related: {fast, slow, ratio}
    reset: str | None = None
    reset_active_low: bool = True
    cuts: list[str] = field(default_factory=list)
    blackboxes: list[str] = field(default_factory=list)
    netlist: list[Path] = field(default_factory=list)
    liberty: list[Path] = field(default_factory=list)
    netlist_top: str | None = None
    synthesis: bool = True
    clock_gates: dict[str, dict] = field(default_factory=dict)
    interfaces: list = field(default_factory=list)          # asiclib.protocols.Interface
    check: dict = field(default_factory=dict)               # [check] options
    wrapped: str | None = None    # the top is a generated monitor around this instance of the design
    netlist_stimulus: Path | None = None
    spec: SpecConfig | None = None
    safety: object | None = None  # asiclib.safety.Options, from [safety]


_TABLE_FIELDS = {
    "design": {"name": str, "top": str, "sources": list, "include_dirs": list,
               "defines": dict, "synthesis": bool},
    "reset": {"port": str, "active_low": bool},
    "cuts": {"modules": list},
    "blackboxes": {"modules": list},
    "netlist": {"sources": list, "liberty": list, "top": str, "stimulus": str},
    "spec": {"file": str, "theorem": str, "ref_machine": str, "ref_init": str,
             "premise": str, "statement": str, "model_module": str, "namespace": str,
             "allow_compiled": bool},
}


def _validate_table(raw, where: str, fields: dict | None = None) -> None:
    if not isinstance(raw, dict):
        raise ASIClibError(f"{where} must be a table")
    if fields is None:
        return
    for name, value in raw.items():
        if name not in fields:
            raise ASIClibError(f"{where}: unknown key {name!r}")
        expected = fields[name]
        types = expected if isinstance(expected, tuple) else (expected,)
        if type(value) not in types:
            raise ASIClibError(f"{where}: {name} has the wrong type")
        if isinstance(value, str) and not value:
            raise ASIClibError(f"{where}: {name} must be a non-empty string")
        if isinstance(value, list) and not all(isinstance(item, str) and item for item in value):
            raise ASIClibError(f"{where}: {name} must be a list of non-empty strings")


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
    except (OSError, UnicodeError, tomllib.TOMLDecodeError) as exc:
        raise ASIClibError(f"{path}: {exc}") from exc
    root = path.parent
    design = data.get("design")
    if not isinstance(design, dict) or "top" not in design or "sources" not in design:
        raise ASIClibError(f"{path}: [design] needs `top` and `sources`")
    known = {"design", "clock", "reset", "cuts", "blackboxes", "netlist", "clock_gates", "interfaces", "check", "spec",
             "safety"}
    unknown = set(data) - known
    if unknown:
        raise ASIClibError(f"{path}: unknown sections {sorted(unknown)}")
    for section, raw in data.items():
        _validate_table(raw, f"{path}: [{section}]", _TABLE_FIELDS.get(section))
    if not design["sources"]:
        raise ASIClibError(f"{path}: [design] sources must list at least one path or glob")
    reset = data.get("reset", {})
    if reset and "port" not in reset:
        raise ASIClibError(f"{path}: [reset] needs a port")
    clock_ports = _clocks(path, data.get("clock", {}))
    clock_relations = resolve_clock_relations(path, data.get("clock", {}), clock_ports)
    netlist = data.get("netlist", {})
    if netlist and not (netlist.get("sources") and netlist.get("liberty")):
        raise ASIClibError(f"{path}: [netlist] needs both sources and liberty")
    stimulus = netlist.get("stimulus")
    spec = _spec(path, root, data["spec"]) if "spec" in data else None
    safety_options = None
    if "safety" in data:
        from asiclib import safety  # imports this module
        safety_options = safety.parse_options(data["safety"], f"{path}: [safety]")
    return Design(
        name=design.get("name", design["top"]),
        top=design["top"],
        sources=_expand(root, list(design["sources"])),
        root=root,
        include_dirs=[root / d for d in design.get("include_dirs", [])],
        defines={str(k): str(v) for k, v in design.get("defines", {}).items()},
        clock=clock_ports[0] if clock_ports else None,
        clock_ports=clock_ports,
        clock_relations=clock_relations,
        reset=reset.get("port"),
        reset_active_low=reset.get("active_low", True),
        cuts=list(data.get("cuts", {}).get("modules", [])),
        blackboxes=list(data.get("blackboxes", {}).get("modules", [])),
        netlist=_expand(root, list(netlist.get("sources", []))),
        liberty=_expand(root, list(netlist.get("liberty", []))),
        netlist_top=netlist.get("top"),
        netlist_stimulus=root / stimulus if stimulus is not None else None,
        synthesis=design.get("synthesis", True),
        clock_gates=_clock_gates(path, data.get("clock_gates", {})),
        interfaces=protocols.parse(path, data.get("interfaces", {})),
        check=_check(path, root, data.get("check", {})),
        spec=spec,
        safety=safety_options,
    )


def _spec(path: Path, root: Path, raw: dict) -> SpecConfig:
    if "file" not in raw or "theorem" not in raw:
        raise ASIClibError(f"{path}: [spec] needs `file` and `theorem`")
    spec_file = root / raw["file"]
    if not spec_file.is_file():
        raise ASIClibError(f"{path}: [spec] file {spec_file} does not exist")
    has_ref_m = "ref_machine" in raw
    has_ref_i = "ref_init" in raw
    if has_ref_m != has_ref_i:
        raise ASIClibError(f"{path}: [spec] `ref_machine` and `ref_init` must appear together")
    if "premise" in raw and not has_ref_m:
        raise ASIClibError(f"{path}: [spec] `premise` requires `ref_machine` and `ref_init`")
    if "statement" in raw and has_ref_m:
        raise ASIClibError(f"{path}: [spec] `statement` and `ref_machine` are mutually exclusive")
    return SpecConfig(
        file=spec_file,
        theorem=raw["theorem"],
        ref_machine=raw.get("ref_machine"),
        ref_init=raw.get("ref_init"),
        premise=raw.get("premise", "ASIClib.noPrem"),
        statement=raw.get("statement"),
        model_module=raw.get("model_module"),
        namespace=raw.get("namespace"),
        allow_compiled=raw.get("allow_compiled", True),
    )


CHECK_KEYS = {"cycles": int, "reset_cycles": int, "timeout": (int, float), "skip": list, "equiv": list,
              "seed": int, "cover_bound": int, "cache": bool}
STEPS = ("difftest", "rtl_equiv", "reset", "prove", "covers", "safety", "interfaces", "cuts", "netlist", "equiv", "spec")


def _check(path: Path, root: Path, raw: dict) -> dict:
    _validate_table(raw, f"{path}: [check]", CHECK_KEYS)
    if raw.get("cycles", 500) < 1:
        raise ASIClibError(f"{path}: [check] cycles must be positive")
    if raw.get("reset_cycles", 2) < 0:
        raise ASIClibError(f"{path}: [check] reset_cycles must be non-negative")
    if raw.get("cover_bound", 40) < 0:
        raise ASIClibError(f"{path}: [check] cover_bound must be non-negative")
    timeout = raw.get("timeout", 600)
    if timeout <= 0 or (isinstance(timeout, float) and not math.isfinite(timeout)):
        raise ASIClibError(f"{path}: [check] timeout must be finite and positive")
    bad = set(raw.get("skip", [])) - set(STEPS)
    if bad:
        raise ASIClibError(f"{path}: [check] skip: unknown steps {sorted(bad)} (steps: {', '.join(STEPS)})")
    out = dict(raw)
    out["equiv"] = [root / e for e in raw.get("equiv", [])]
    return out


def _clocks(path: Path, raw: dict) -> list[str]:
    """The declared clock domains: `port` for one, `ports` for several."""
    if not isinstance(raw, dict):
        raise ASIClibError(f"{path}: [clock] must be a table")
    unknown = set(raw) - {"port", "ports", "related"}
    if unknown:
        raise ASIClibError(f"{path}: [clock] unknown keys {sorted(unknown)}")
    if "port" in raw and "ports" in raw:
        raise ASIClibError(f"{path}: [clock] has both `port` and `ports`; use `ports` for several")
    if "ports" in raw:
        ports = raw["ports"]
        if not isinstance(ports, list) or not ports or not all(isinstance(p, str) for p in ports):
            raise ASIClibError(f"{path}: [clock] ports must be a non-empty list of port names")
        if len(set(ports)) != len(ports):
            raise ASIClibError(f"{path}: [clock] ports has a duplicate")
        return list(ports)
    if "port" in raw:
        port = raw["port"]
        if not isinstance(port, str) or not port:
            raise ASIClibError(f"{path}: [clock] port must be a port name")
        return [port]
    return []


def resolve_clock_relations(path: str | Path, raw: dict, clock_ports: list[str]) -> list[dict]:
    """`[clock] related`: fixed integer ratios between clock domains (M6).

    Each entry `{ fast, slow, ratio }` declares that `fast` has `ratio` rising
    edges per rising edge of `slow`, phase-aligned (`slow` ticks on every
    `ratio`-th `fast` tick). The free `tick_<clk>` semantics stays the default:
    a clock named in no relation keeps its free tick input, and a relation only
    constrains the named clocks through an added assumption (a phase counter in
    the model)."""
    if "related" not in raw:
        return []
    rels = raw["related"]
    if not isinstance(rels, list) or not rels:
        raise ASIClibError(f"{path}: [clock] related must be a non-empty list of tables")
    keys = {"fast", "slow", "ratio"}
    pending = {}
    for i, r in enumerate(rels):
        if not isinstance(r, dict) or not keys <= set(r):
            raise ASIClibError(f"{path}: [clock] related[{i}] needs `fast`, `slow` and `ratio`")
        unknown = set(r) - keys
        if unknown:
            raise ASIClibError(f"{path}: [clock] related[{i}] unknown keys {sorted(unknown)}")
        fast, slow = r["fast"], r["slow"]
        if not isinstance(fast, str) or not isinstance(slow, str):
            raise ASIClibError(f"{path}: [clock] related[{i}] `fast` and `slow` must be port names")
        ratio = r["ratio"]
        if isinstance(ratio, bool) or not isinstance(ratio, int) or ratio < 1:
            raise ASIClibError(f"{path}: [clock] related[{i}] `ratio` must be a positive integer")
        if fast not in clock_ports or slow not in clock_ports:
            raise ASIClibError(f"{path}: [clock] related[{i}] names clocks not in `ports` "
                               f"({', '.join(clock_ports) or 'none declared'})")
        if fast == slow:
            raise ASIClibError(f"{path}: [clock] related[{i}] `fast` and `slow` are the same clock")
        if slow in pending:
            raise ASIClibError(f"{path}: [clock] related: clock {slow!r} has more than one ratio")
        pending[slow] = {"fast": fast, "slow": slow, "ratio": ratio}
    out = []
    while pending:
        ready = [slow for slow, relation in pending.items() if relation["fast"] not in pending]
        if not ready:
            raise ASIClibError(f"{path}: [clock] related contains a cycle ({', '.join(pending)})")
        out.extend(pending.pop(slow) for slow in ready)
    return out


def _clock_gates(path: Path, raw: dict) -> dict[str, dict]:
    out = {}
    fields = {"clock": str, "enable": (str, list), "gated": str}
    for name, spec in raw.items():
        where = f"{path}: [clock_gates.{name}]"
        _validate_table(spec, where, fields)
        if not fields.keys() <= spec.keys() or not spec["enable"]:
            raise ASIClibError(f"{where} needs `clock`, `enable` and `gated` pins")
        en = spec["enable"]
        out[name] = {**spec, "enable": [en] if isinstance(en, str) else list(en)}
    return out


def from_files(top: str, files: list[str | Path], include_dirs: list[str | Path] = ()) -> Design:
    """A design given on the command line instead of a `design.toml`."""
    sources = [Path(f).resolve() for f in files]
    for source in sources:
        if not source.is_file():
            raise ASIClibError(f"source {source} does not exist")
    return Design(name=top, top=top, sources=sources, root=Path.cwd(),
                  include_dirs=[Path(d).resolve() for d in include_dirs])
