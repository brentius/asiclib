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

[interfaces.cfg]
protocol = "apb"             # AMBA APB: setup -> access -> complete
role = "master"              # the design drives psel/penable/pwrite/paddr/pwdata
psel = "p_psel"
penable = "p_penable"
pwrite = "p_pwrite"
paddr = "p_addr"
pwdata = "p_wdata"
pready = "p_ready"
prdata = "p_rdata"

[interfaces.ctrl]
protocol = "axi_lite"        # AMBA AXI4-Lite: five independent valid/ready channels
role = "manager"             # drives aw/w/ar valid+payload and b/r ready
awaddr = "m_awaddr"
awvalid = "m_awvalid"
awready = "m_awready"
wdata = "m_wdata"
wstrb = "m_wstrb"
wvalid = "m_wvalid"
wready = "m_wready"
bresp = "m_bresp"
bvalid = "m_bvalid"
bready = "m_bready"
araddr = "m_araddr"
arvalid = "m_arvalid"
arready = "m_arready"
rdata = "m_rdata"
rresp = "m_rresp"
rvalid = "m_rvalid"
rready = "m_rready"

[interfaces.flash]
protocol = "spi"             # SPI framing and idle polarity; mode 0..3 via cpol/cpha
role = "controller"          # the design drives sclk/cs_n/mosi; "peripheral": miso
cpol = 0                     # sclk idle level
cpha = 0                     # sampling edge (0: leading, 1: trailing)
sclk = "spi_sclk"
cs_n = "spi_cs_n"            # active-low chip select
mosi = "spi_mosi"
miso = "spi_miso"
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
* apb: a selected access follows exactly one setup cycle and continues until
  `PREADY`. `PSEL`, `PADDR`, `PWRITE` and write data stay stable over the
  transfer. `PENABLE` may be high while another peripheral is selected.
  `role = "master"` asserts these rules. `role = "slave"` assumes them.
* axi_lite: each of the five channels (aw, w, b, ar, r) is an independent
  valid/ready handshake with the same stall rule as valid_ready: after a
  stall the channel's `valid` stays high and its payload is unchanged. Owned
  by the channel's source (manager for aw/w/ar, subordinate for b/r). No
  ordering between channels is asserted.
* spi: the controller holds `sclk` at its idle level (`cpol`) whenever `cs_n`
  is high and when asserting `cs_n`. While selected, each data driver holds
  its pin stable across the sampling edge indicated by `cpol` and `cpha`.
  The monitor clock must observe each SCLK edge. Checks use sampled levels.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import Path

from asiclib.errors import ASIClibError
from asiclib.netlist import Netlist

DUT = "asiclib_dut"


@dataclass(frozen=True)
class Protocol:
    """The static shape of one interface protocol.

    `keys` are the signal keys of `design.toml` (in a canonical order);
    `roles` says which keys each role drives (the rest are driven by the
    environment); `ctrl` are the 1-bit control signals that must be single
    ports of width 1; `extra` are non-signal configuration keys; `channels`
    lists the valid/ready handshakes as `(label, valid, ready, payload_keys)`.
    """

    keys: tuple[str, ...]
    roles: dict[str, tuple[str, ...]]
    ctrl: frozenset[str] = frozenset()
    extra: frozenset[str] = frozenset()
    channels: tuple[tuple[str, str, str, tuple[str, ...]], ...] = ()


PROTOCOLS = {
    "valid_ready": Protocol(
        ("valid", "ready", "data"),
        {"source": ("valid", "data"), "sink": ("ready",)},
        frozenset({"valid", "ready"}),
        channels=(("", "valid", "ready", ("data",)),),
    ),
    "req_ack": Protocol(
        ("req", "ack"),
        {"source": ("req",), "sink": ("ack",)},
        frozenset({"req", "ack"}),
    ),
    "apb": Protocol(
        ("psel", "penable", "pwrite", "paddr", "pwdata", "pready", "prdata"),
        {"master": ("psel", "penable", "pwrite", "paddr", "pwdata"),
         "slave": ("pready", "prdata")},
        frozenset({"psel", "penable", "pwrite", "pready"}),
    ),
    "axi_lite": Protocol(
        ("awaddr", "awvalid", "awready",
         "wdata", "wstrb", "wvalid", "wready",
         "bresp", "bvalid", "bready",
         "araddr", "arvalid", "arready",
         "rdata", "rresp", "rvalid", "rready"),
        {"manager": ("awaddr", "awvalid", "wdata", "wstrb", "wvalid",
                     "araddr", "arvalid", "bready", "rready"),
         "subordinate": ("awready", "wready", "bresp", "bvalid",
                         "arready", "rdata", "rresp", "rvalid")},
        frozenset({"awvalid", "awready", "wvalid", "wready", "bvalid", "bready",
                   "arvalid", "arready", "rvalid", "rready"}),
        channels=(
            ("aw", "awvalid", "awready", ("awaddr",)),
            ("w", "wvalid", "wready", ("wdata", "wstrb")),
            ("b", "bvalid", "bready", ("bresp",)),
            ("ar", "arvalid", "arready", ("araddr",)),
            ("r", "rvalid", "rready", ("rdata", "rresp")),
        ),
    ),
    "spi": Protocol(
        ("sclk", "cs_n", "mosi", "miso"),
        {"controller": ("sclk", "cs_n", "mosi"), "peripheral": ("miso",)},
        frozenset({"sclk", "cs_n", "mosi", "miso"}),
        extra=frozenset({"cpol", "cpha"}),
    ),
}


@dataclass
class Interface:
    name: str
    protocol: str
    role: str
    signals: dict[str, list[str]] = field(default_factory=dict)  # key -> port names
    clock: str | None = None  # the domain the monitor samples this interface on
    params: dict[str, int] = field(default_factory=dict)  # protocol parameters (cpol, cpha)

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
        if not isinstance(proto, str) or proto not in PROTOCOLS:
            raise ASIClibError(f"{where}: protocol must be one of {sorted(PROTOCOLS)}, not {proto!r}")
        p = PROTOCOLS[proto]
        role = spec.get("role")
        if not isinstance(role, str) or role not in p.roles:
            raise ASIClibError(f"{where}: role must be one of {sorted(p.roles)}, not {role!r}")
        unknown = set(spec) - {"protocol", "role", "clock", *p.keys, *p.extra}
        if unknown:
            raise ASIClibError(f"{where}: unknown keys {sorted(unknown)}")
        clock = spec.get("clock")
        if clock is not None and (not isinstance(clock, str) or not clock):
            raise ASIClibError(f"{where}: `clock` is one port name")
        params = {}
        for key in p.extra:
            if key not in spec:
                raise ASIClibError(f"{where}: needs `{key}` (0 or 1)")
            value = spec[key]
            if type(value) is not int or value not in (0, 1):
                raise ASIClibError(f"{where}: `{key}` must be 0 or 1, not {value!r}")
            params[key] = value
        signals = {}
        for key in p.keys:
            if key not in spec:
                raise ASIClibError(f"{where}: needs `{key}`")
            value = spec[key]
            if isinstance(value, str) and value:
                signals[key] = [value]
            elif isinstance(value, list) and all(isinstance(v, str) and v for v in value):
                signals[key] = value
            else:
                raise ASIClibError(f"{where}: `{key}` needs port names")
            if key != "data" and len(signals[key]) != 1:
                raise ASIClibError(f"{where}: `{key}` is one port")
            if not signals[key]:
                raise ASIClibError(f"{where}: `{key}` is empty")
        out.append(Interface(str(name), proto, role, signals, clock, params))
    return out


def _check_ports(itf: Interface, netlist: Netlist) -> None:
    ports = netlist.top_module.ports
    if itf.clock is not None:
        port = ports.get(itf.clock)
        if port is None:
            raise ASIClibError(f"interface {itf.name}: clock {itf.clock!r} is not a port of {netlist.top}")
        if port.direction != "input" or port.width != 1:
            raise ASIClibError(f"interface {itf.name}: clock {itf.clock!r} is not a 1-bit input")
    p = PROTOCOLS[itf.protocol]
    driven = p.roles[itf.role]
    for key, names in itf.signals.items():
        want = "output" if key in driven else "input"
        for name in names:
            if name not in ports:
                raise ASIClibError(f"interface {itf.name}: {name!r} is not a port of {netlist.top}")
            if ports[name].direction != want:
                raise ASIClibError(
                    f"interface {itf.name} ({itf.protocol}, role {itf.role}): {key} port {name!r} is an "
                    f"{ports[name].direction}, but the {'design' if want == 'output' else 'environment'} "
                    f"drives it here (check `role`)")
        if key in p.ctrl and ports[names[0]].width != 1:
            raise ASIClibError(f"interface {itf.name}: {key} port {names[0]!r} is not one bit")


def _channel_rules(itf: Interface, label: str, valid_key: str, ready_key: str,
                   payload_keys: tuple[str, ...], ports, clock: str, live: str,
                   kind) -> tuple[list[str], list[tuple[str, str]]]:
    """A valid/ready stall rule: after `valid && !ready`, `valid` stays high and
    the payload is unchanged. Owned by the valid (source) side."""
    n = itf.name
    pre = f"{n}_{label}" if label else n
    v = itf.one(valid_key)
    r = itf.one(ready_key)
    names = [pn for key in payload_keys for pn in itf.signals[key]]
    payload = "{" + ", ".join(names) + "}"
    w = sum(ports[pn].width for pn in names)
    decls = [f"reg {pre}_stall_q = 1'b0;", f"reg [{w - 1}:0] {pre}_data_q = {w}'d0;",
             f"always @(posedge {clock}) begin",
             f"  {pre}_stall_q <= {live} && {v} && !{r};",
             f"  {pre}_data_q <= {payload};", "end"]
    rules = [(kind(valid_key), f"!({live} && {pre}_stall_q) || ({v} && {payload} == {pre}_data_q)")]
    return decls, rules


def _rules(itf: Interface, ports, clock: str = "asiclib_clk", live: str = "asiclib_live",
           live_q: str = "asiclib_live_q") -> tuple[list[str], list[tuple[str, str]]]:
    """Monitor declarations, and (`assert`|`assume`, condition) rules."""
    n = itf.name
    p = PROTOCOLS[itf.protocol]
    driven = p.roles[itf.role]
    kind = lambda key: "assert" if key in driven else "assume"
    decls: list[str] = []
    rules: list[tuple[str, str]] = []
    if p.channels:
        for label, v_key, r_key, payload in p.channels:
            d, r = _channel_rules(itf, label, v_key, r_key, payload, ports, clock, live, kind)
            decls += d
            rules += r
    elif itf.protocol == "req_ack":
        q, a = itf.one("req"), itf.one("ack")
        decls += [f"reg {n}_req_q = 1'b0;", f"reg {n}_ack_q = 1'b0;",
                  f"always @(posedge {clock}) begin", f"  {n}_req_q <= {q};", f"  {n}_ack_q <= {a};", "end"]
        chk = f"{live} && {live_q}"
        rules += [(kind("req"), f"!({chk} && {n}_req_q && !{n}_ack_q) || {q}"),
                  (kind("req"), f"!({chk} && !{n}_req_q && {n}_ack_q) || !{q}"),
                  (kind("ack"), f"!({chk} && !{n}_req_q && !{n}_ack_q) || !{a}"),
                  (kind("ack"), f"!({chk} && {n}_req_q && {n}_ack_q) || {a}")]
    elif itf.protocol == "apb":
        psel, penable = itf.one("psel"), itf.one("penable")
        pwrite, paddr = itf.one("pwrite"), itf.one("paddr")
        pwdata, pready = itf.one("pwdata"), itf.one("pready")
        wa, wd = ports[paddr].width, ports[pwdata].width
        decls += [f"reg {n}_psel_q = 1'b0;", f"reg {n}_penable_q = 1'b0;",
                  f"reg {n}_pready_q = 1'b0;", f"reg {n}_pwrite_q = 1'b0;",
                  f"reg [{wa - 1}:0] {n}_paddr_q = {wa}'d0;",
                  f"reg [{wd - 1}:0] {n}_pwdata_q = {wd}'d0;",
                  f"always @(posedge {clock}) begin",
                  f"  {n}_psel_q <= {psel};", f"  {n}_penable_q <= {penable};",
                  f"  {n}_pready_q <= {pready};", f"  {n}_pwrite_q <= {pwrite};",
                  f"  {n}_paddr_q <= {paddr};", f"  {n}_pwdata_q <= {pwdata};", "end"]
        chk = f"{live} && {live_q}"
        mid = f"{n}_psel_q && !({n}_penable_q && {n}_pready_q)"
        rules += [
            (kind("penable"), f"!({live} && {psel} && {penable}) || ({live_q} && {mid})"),
            (kind("penable"), f"!({chk} && {mid}) || {penable}"),
            (kind("psel"), f"!({chk} && {mid}) || {psel}"),
            (kind("paddr"), f"!({chk} && {mid}) || ({paddr} == {n}_paddr_q)"),
            (kind("pwrite"), f"!({chk} && {mid}) || ({pwrite} == {n}_pwrite_q)"),
            (kind("pwdata"), f"!({chk} && {mid} && {n}_pwrite_q) || ({pwdata} == {n}_pwdata_q)"),
        ]
    elif itf.protocol == "spi":
        sclk, cs = itf.one("sclk"), itf.one("cs_n")
        mosi, miso = itf.one("mosi"), itf.one("miso")
        cpol, cpha = itf.params["cpol"], itf.params["cpha"]
        idle = f"1'b{cpol}"
        sample_level = f"1'b{1 ^ cpol ^ cpha}"
        decls += [f"reg {n}_cs_q = 1'b1;", f"reg {n}_sclk_q = {idle};",
                  f"reg {n}_mosi_q = 1'b0;", f"reg {n}_miso_q = 1'b0;",
                  f"always @(posedge {clock}) begin", f"  {n}_cs_q <= {cs};",
                  f"  {n}_sclk_q <= {sclk};", f"  {n}_mosi_q <= {mosi};",
                  f"  {n}_miso_q <= {miso};", "end"]
        chk = f"{live} && {live_q}"
        sample = f"{chk} && !{n}_cs_q && !{cs} && ({sclk} == {sample_level}) && ({sclk} != {n}_sclk_q)"
        rules += [
            (kind("sclk"), f"!({live} && {cs} && ({sclk} != {idle}))"),
            (kind("sclk"), f"!({chk} && {n}_cs_q && !{cs} && ({sclk} != {idle}))"),
            (kind("mosi"), f"!({sample}) || ({mosi} == {n}_mosi_q)"),
            (kind("miso"), f"!({sample}) || ({miso} == {n}_miso_q)"),
        ]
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
    for itf in interfaces:
        clk, live, live_q = monitor_clock(itf)
        decls, rules = _rules(itf, ports, clk, live, live_q)
        lines.append(f"  // {itf.name}: {itf.protocol}, the design is the {itf.role}")
        lines += ["  " + d for d in decls]
        sensitivity = f"@(posedge {clk})" if len(design.clock_ports) > 1 else "@*"
        lines += [f"  always {sensitivity} begin"]
        lines += [f"    {kind} ({condition});" for kind, condition in rules]
        lines += ["  end"]
    lines += ["endmodule", ""]
    return name, "\n".join(lines)


def wrap(design, netlist: Netlist, interfaces: list[Interface], work: Path):
    """`design` with the monitor as its top; the design's own top-level `assume`s stay premises."""
    name, text = wrapper_text(design, netlist, interfaces)
    work.mkdir(parents=True, exist_ok=True)
    src = work.resolve() / f"{name}.v"
    src.write_text(text, encoding="utf-8")
    return replace(design, top=name, sources=list(design.sources) + [src], cuts=[], wrapped=DUT)
