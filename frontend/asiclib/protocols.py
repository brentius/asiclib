"""Interface protocols (M6, Tier 1): standard handshakes on the ports, written once.

A design declares its interfaces in `design.toml`:

```toml
[interfaces.m_axis]
protocol = "valid_ready"
role = "source"              # the design drives valid and data; "sink": it drives ready
valid = "m_valid"
ready = "m_ready"
data = ["m_data", "m_last"]

[interfaces.dma]
protocol = "req_ack"         # four-phase: (req, ack) goes 00 -> 10 -> 11 -> 01 -> 00
role = "source"              # the design drives req; "sink": it drives ack
req = "dma_req"
ack = "dma_ack"
```

`wrap` writes a monitor module around the design: the design's ports, the
design itself (instance `asiclib_dut`), and for each interface the rules of
its protocol as `assert`s (what the design drives) and `assume`s (what its
environment drives). Every rule is about a cycle and the one before it, and
applies only after the reset has been asserted once and while it is released.
The wrapped design then goes through the ordinary assertion flow
(`invariant.prove`: IC3 finds an inductive invariant, Lean re-proves it), so a
protocol theorem is checked by the Lean kernel like any embedded assertion.

Rules (prev = the previous cycle, both cycles out of reset):

* valid_ready: if prev had `valid && !ready` (a stall), then `valid` is still
  high and every `data` signal is unchanged. Owned by the valid side.
* req_ack: `req` stays high from 10 (until ack) and stays low from 01 (until
  ack drops); `ack` stays low from 00 and stays high from 11. `req` rules are
  owned by the req side, `ack` rules by the ack side.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import Path

from asiclib.errors import ASIClibError
from asiclib.netlist import Netlist

DUT = "asiclib_dut"

PROTOCOLS = {
    # protocol: (signal keys, {role: keys the design drives})
    "valid_ready": (("valid", "ready", "data"), {"source": ("valid", "data"), "sink": ("ready",)}),
    "req_ack": (("req", "ack"), {"source": ("req",), "sink": ("ack",)}),
}


@dataclass
class Interface:
    name: str
    protocol: str
    role: str
    signals: dict[str, list[str]] = field(default_factory=dict)  # key -> port names
    clock: str | None = None  # the domain the monitor samples this interface on

    def one(self, key: str) -> str:
        return self.signals[key][0]


def parse(path, raw: dict) -> list[Interface]:
    """The `[interfaces]` table of a design.toml."""
    out = []
    for name, spec in raw.items():
        where = f"{path}: [interfaces.{name}]"
        if not isinstance(spec, dict):
            raise ASIClibError(f"{where} must be a table")
        proto = spec.get("protocol")
        if proto not in PROTOCOLS:
            raise ASIClibError(f"{where}: protocol must be one of {sorted(PROTOCOLS)}, not {proto!r}")
        keys, roles = PROTOCOLS[proto]
        role = spec.get("role")
        if role not in roles:
            raise ASIClibError(f"{where}: role must be one of {sorted(roles)}, not {role!r}")
        unknown = set(spec) - {"protocol", "role", "clock", *keys}
        if unknown:
            raise ASIClibError(f"{where}: unknown keys {sorted(unknown)}")
        clock = spec.get("clock")
        if clock is not None and (not isinstance(clock, str) or not clock):
            raise ASIClibError(f"{where}: `clock` is one port name")
        signals = {}
        for key in keys:
            if key not in spec:
                raise ASIClibError(f"{where}: needs `{key}`")
            value = spec[key]
            signals[key] = [value] if isinstance(value, str) else [str(v) for v in value]
            if key != "data" and len(signals[key]) != 1:
                raise ASIClibError(f"{where}: `{key}` is one port")
            if not signals[key]:
                raise ASIClibError(f"{where}: `{key}` is empty")
        out.append(Interface(str(name), proto, role, signals, clock))
    return out


def _check_ports(itf: Interface, netlist: Netlist) -> None:
    ports = netlist.top_module.ports
    if itf.clock is not None:
        port = ports.get(itf.clock)
        if port is None:
            raise ASIClibError(f"interface {itf.name}: clock {itf.clock!r} is not a port of {netlist.top}")
        if port.direction != "input" or port.width != 1:
            raise ASIClibError(f"interface {itf.name}: clock {itf.clock!r} is not a 1-bit input")
    _, roles = PROTOCOLS[itf.protocol]
    driven = roles[itf.role]
    for key, names in itf.signals.items():
        want = "output" if key in driven else "input"
        for p in names:
            if p not in ports:
                raise ASIClibError(f"interface {itf.name}: {p!r} is not a port of {netlist.top}")
            if ports[p].direction != want:
                raise ASIClibError(
                    f"interface {itf.name} ({itf.protocol}, role {itf.role}): {key} port {p!r} is an "
                    f"{ports[p].direction}, but the {'design' if want == 'output' else 'environment'} "
                    f"drives it here (check `role`)")
        if key in ("valid", "ready", "req", "ack") and ports[names[0]].width != 1:
            raise ASIClibError(f"interface {itf.name}: {key} port {names[0]!r} is not one bit")


def _rules(itf: Interface, ports, clock: str = "asiclib_clk", live: str = "asiclib_live",
           live_q: str = "asiclib_live_q") -> tuple[list[str], list[tuple[str, str]]]:
    """Monitor declarations, and (`assert`|`assume`, condition) rules."""
    n = itf.name
    _, roles = PROTOCOLS[itf.protocol]
    driven = roles[itf.role]
    kind = lambda key: "assert" if key in driven else "assume"
    decls, rules = [], []
    if itf.protocol == "valid_ready":
        v, r = itf.one("valid"), itf.one("ready")
        data = "{" + ", ".join(itf.signals["data"]) + "}"
        w = sum(ports[p].width for p in itf.signals["data"])
        decls += [f"reg {n}_stall_q = 1'b0;", f"reg [{w - 1}:0] {n}_data_q = {w}'d0;",
                  f"always @(posedge {clock}) begin",
                  f"  {n}_stall_q <= {live} && {v} && !{r};",
                  f"  {n}_data_q <= {data};", "end"]
        rules.append((kind("valid"), f"!({live} && {n}_stall_q) || ({v} && {data} == {n}_data_q)"))
    elif itf.protocol == "req_ack":
        q, a = itf.one("req"), itf.one("ack")
        decls += [f"reg {n}_req_q = 1'b0;", f"reg {n}_ack_q = 1'b0;",
                  f"always @(posedge {clock}) begin", f"  {n}_req_q <= {q};", f"  {n}_ack_q <= {a};", "end"]
        chk = f"{live} && {live_q}"
        rules += [(kind("req"), f"!({chk} && {n}_req_q && !{n}_ack_q) || {q}"),
                  (kind("req"), f"!({chk} && !{n}_req_q && {n}_ack_q) || !{q}"),
                  (kind("ack"), f"!({chk} && !{n}_req_q && !{n}_ack_q) || !{a}"),
                  (kind("ack"), f"!({chk} && {n}_req_q && {n}_ack_q) || {a}")]
    return decls, rules


def wrapper_text(design, netlist: Netlist, interfaces: list[Interface]) -> tuple[str, str]:
    """The monitor module (name, Verilog) around `design`'s top."""
    top = netlist.top_module
    for itf in interfaces:
        _check_ports(itf, netlist)
    clock = design.clock
    if clock is None:
        clocks = [p for p, port in top.ports.items() if port.direction == "input"
                  and p.lower() in ("clk", "clock", "clk_i", "i_clk")]
        if len(clocks) != 1:
            raise ASIClibError("interfaces need the clock: set [clock] port in design.toml")
        clock = clocks[0]
    iface_clocks = [itf.clock or clock for itf in interfaces]
    distinct = sorted(set(iface_clocks))
    if any(p.direction == "inout" for p in top.ports.values()):
        raise ASIClibError("interfaces: the design has inout ports")
    name = f"asiclib_if_{design.top}"
    ports = top.ports
    lines = [f"// Generated by asiclib: interface monitor for {design.top}. Do not edit.",
             f"module {name} ("]
    decl = []
    for p, port in ports.items():
        rng = f"[{port.width - 1}:0] " if port.width > 1 else ""
        decl.append(f"  {port.direction} wire {rng}{p}")
    lines.append(",\n".join(decl))
    lines.append(");")
    conns = ", ".join(f".{p}({p})" for p in ports)
    lines.append(f"  {design.top} {DUT} ({conns});")
    reset_line = None
    if design.reset:
        active = f"!{design.reset}" if design.reset_active_low else design.reset
        reset_line = f"  wire asiclib_rst = {active};"
    if len(distinct) == 1:
        clock = distinct[0]
        lines.append(f"  wire asiclib_clk = {clock};")
        if design.reset:
            lines += [reset_line, "  reg asiclib_armed = 1'b0;",
                      "  always @(posedge asiclib_clk) if (asiclib_rst) asiclib_armed <= 1'b1;",
                      "  wire asiclib_live = asiclib_armed && !asiclib_rst;"]
        else:
            lines.append("  wire asiclib_live = 1'b1;")
        lines += ["  reg asiclib_live_q = 1'b0;",
                  "  always @(posedge asiclib_clk) asiclib_live_q <= asiclib_live;"]
        monitor_clock = lambda itf: ("asiclib_clk", "asiclib_live", "asiclib_live_q")
    else:
        # Each interface's history and liveness live in its own clock domain.
        if design.reset:
            lines.append(reset_line)
        for itf, itf_clock in zip(interfaces, iface_clocks):
            n = itf.name
            lines.append(f"  wire {n}_clk = {itf_clock};")
            if design.reset:
                lines += [f"  reg {n}_armed = 1'b0;",
                          f"  always @(posedge {n}_clk) if (asiclib_rst) {n}_armed <= 1'b1;",
                          f"  wire {n}_live = {n}_armed && !asiclib_rst;"]
            else:
                lines.append(f"  wire {n}_live = 1'b1;")
            lines += [f"  reg {n}_live_q = 1'b0;",
                      f"  always @(posedge {n}_clk) {n}_live_q <= {n}_live;"]
        monitor_clock = lambda itf: (f"{itf.name}_clk", f"{itf.name}_live", f"{itf.name}_live_q")
    all_rules = []
    for itf in interfaces:
        clk, live, live_q = monitor_clock(itf)
        decls, rules = _rules(itf, ports, clk, live, live_q)
        lines.append(f"  // {itf.name}: {itf.protocol}, the design is the {itf.role}")
        lines += ["  " + d for d in decls]
        all_rules += rules
    lines.append("  always @* begin")
    lines += [f"    {k} ({c});" for k, c in all_rules]
    lines += ["  end", "endmodule", ""]
    return name, "\n".join(lines)


def wrap(design, netlist: Netlist, interfaces: list[Interface], work: Path):
    """`design` with the monitor as its top; the design's own top-level `assume`s stay premises."""
    name, text = wrapper_text(design, netlist, interfaces)
    work.mkdir(parents=True, exist_ok=True)
    src = work.resolve() / f"{name}.v"
    src.write_text(text, encoding="utf-8")
    return replace(design, top=name, sources=list(design.sources) + [src], cuts=[], wrapped=DUT)
