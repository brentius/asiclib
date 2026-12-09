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
max_outstanding = 4          # optional: writes/reads in flight the environment may keep

[interfaces.video]
protocol = "axi_stream"      # AMBA AXI4-Stream: one valid/ready channel
role = "source"              # the design drives tvalid and the payload; "sink": tready
tvalid = "v_tvalid"
tready = "v_tready"
tdata = "v_tdata"
tlast = "v_tlast"            # optional: tlast, tkeep, tstrb, tuser, tid, tdest
tkeep = "v_tkeep"
tkeep_nonzero = 1            # optional (default 0): every presented beat keeps a byte

[interfaces.wb]
protocol = "wishbone"        # Wishbone B4 classic (non-pipelined) cycles
role = "master"              # drives cyc/stb/we/adr/dat_w/sel; "slave": ack/err/rty/dat_r
cyc = "wb_cyc"
stb = "wb_stb"
we = "wb_we"
adr = "wb_adr"
ack = "wb_ack"
dat_w = "wb_dat_w"           # optional: dat_w, sel, dat_r, err, rty
sel = "wb_sel"

[interfaces.wptr]
protocol = "cdc_gray"        # a pointer that crosses clock domains in Gray code
role = "source"              # the design drives it; "sink": the environment does
ptr = "wptr_gray"
clock = "wclk"               # the pointer's own clock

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
* axi_lite: each of the five channels (aw, w, b, ar, r) is a valid/ready
  handshake with the same stall rule as valid_ready: after a stall the
  channel's `valid` stays high and its payload is unchanged. Owned by the
  channel's source (manager for aw/w/ar, subordinate for b/r). Across
  channels, the monitor counts accepted AW, W and AR transfers not yet
  answered (`max_outstanding`, default 4, bounds each count): `BVALID` only
  while an AW and a W handshake, both in earlier cycles, await a response;
  `RVALID` only while an earlier AR awaits one. Both are owned by the
  subordinate. The bound is always an environment premise and only ever
  restricts the environment's own pin, so it cannot exclude a behaviour of
  the design: a design subordinate is driven by managers that raise
  AWVALID/WVALID/ARVALID only with fewer than `max_outstanding` of that kind
  in flight (this agrees with the stall rule: a stalled request was raised
  below the bound, and a count only grows when a request completes, which
  ends the stall); a design manager talks to
  subordinates that raise AWREADY/WREADY/ARREADY only below the bound. The
  proof covers exactly those environments.
* axi_stream: TVALID stays high after a stall (`tvalid_hold`); while it does,
  TDATA and every mapped TLAST/TKEEP/TSTRB/TUSER/TID/TDEST stay unchanged
  (`payload_stable`). With `tkeep_nonzero = 1`, a presented beat has a
  nonzero TKEEP. Owned by the source.
* wishbone (classic): STB only inside CYC; after a cycle with CYC && STB and
  no termination (ACK/ERR/RTY), CYC and STB stay high and ADR, WE, SEL (and
  DAT_W after a write) are unchanged. Owned by the master. A termination
  only while CYC && STB, and at most one of ACK/ERR/RTY. Owned by the slave.
  Aborting a cycle by dropping CYC early is outside this classic profile.
* cdc_gray: between consecutive samples on the interface clock (both out of
  reset) the pointer changes in at most one bit. Owned by its driver.

Rules of the form "trigger implies obligation" are emitted as
`if (trigger) <label>: assert (obligation);`, so the audit's per-assertion
reachability check requires each trigger to occur under the assumptions.
Every rule is labelled `<interface>__<rule>`; the label is the check's name in
the netlist and in reports.
* spi: the controller holds `sclk` at its idle level (`cpol`) whenever `cs_n`
  is high and when asserting `cs_n`. While selected, each data driver holds
  its pin stable across the sampling edge indicated by `cpol` and `cpha`.
  The monitor clock must observe each SCLK edge. Checks use sampled levels.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import NamedTuple

from asiclib.errors import ASIClibError
from asiclib.netlist import Netlist

DUT = "asiclib_dut"


@dataclass(frozen=True)
class Protocol:
    """The static shape of one interface protocol.

    `keys` are the signal keys of `design.toml` (in a canonical order);
    `roles` says which keys each role drives (the rest are driven by the
    environment); `ctrl` are the 1-bit control signals that must be single
    ports of width 1; `extra` are required 0/1 configuration keys; `channels`
    lists the valid/ready handshakes as `(label, valid, ready, payload_keys)`;
    `optional` are signal keys that may be left out; `options` are optional
    integer settings as `(key, default, min, max)`.
    """

    keys: tuple[str, ...]
    roles: dict[str, tuple[str, ...]]
    ctrl: frozenset[str] = frozenset()
    extra: frozenset[str] = frozenset()
    channels: tuple[tuple[str, str, str, tuple[str, ...]], ...] = ()
    optional: frozenset[str] = frozenset()
    options: tuple[tuple[str, int, int, int], ...] = ()


class Rule(NamedTuple):
    """One protocol rule: `kind` (`assert`|`assume`) `cond`, whenever `guard` holds
    (`None`: always). `label` names the check, unique within the monitor."""

    kind: str
    label: str
    cond: str
    guard: str | None = None


AXIS_PAYLOAD = ("tdata", "tlast", "tkeep", "tstrb", "tuser", "tid", "tdest")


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
        options=(("max_outstanding", 4, 1, 255),),
    ),
    "axi_stream": Protocol(
        ("tvalid", "tready", *AXIS_PAYLOAD),
        {"source": ("tvalid", *AXIS_PAYLOAD), "sink": ("tready",)},
        frozenset({"tvalid", "tready", "tlast"}),
        channels=(("", "tvalid", "tready", AXIS_PAYLOAD),),
        optional=frozenset(AXIS_PAYLOAD) - {"tdata"},
        options=(("tkeep_nonzero", 0, 0, 1),),
    ),
    "wishbone": Protocol(
        ("cyc", "stb", "we", "adr", "dat_w", "sel", "ack", "err", "rty", "dat_r"),
        {"master": ("cyc", "stb", "we", "adr", "dat_w", "sel"),
         "slave": ("ack", "err", "rty", "dat_r")},
        frozenset({"cyc", "stb", "we", "ack", "err", "rty"}),
        optional=frozenset({"dat_w", "sel", "err", "rty", "dat_r"}),
    ),
    "cdc_gray": Protocol(
        ("ptr",),
        {"source": ("ptr",), "sink": ()},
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
    params: dict[str, int] = field(default_factory=dict)  # settings (cpol, max_outstanding, ...)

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
        unknown = set(spec) - {"protocol", "role", "clock", *p.keys, *p.extra, *(o[0] for o in p.options)}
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
        for key, default, lo, hi in p.options:
            value = spec.get(key, default)
            if type(value) is not int or not lo <= value <= hi:
                raise ASIClibError(f"{where}: `{key}` must be an integer from {lo} to {hi}, not {value!r}")
            params[key] = value
        signals = {}
        for key in p.keys:
            if key not in spec:
                if key in p.optional:
                    continue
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
        if params.get("tkeep_nonzero") and "tkeep" not in signals:
            raise ASIClibError(f"{where}: `tkeep_nonzero` needs `tkeep`")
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


def _regs(clock: str, arst: str | None, hist: list[tuple[str, str]],
          plain: list[tuple[str, str]] = ()) -> list[str]:
    """Register updates on `clock`. The `hist` registers gate rules on earlier
    cycles. With `arst` (a design with several clocks and a reset) they clear
    asynchronously: a reset pulse between two edges of `clock` resets the
    design asynchronously, and must not leave stale history behind."""
    if arst is None:
        return [f"always @(posedge {clock}) begin", *(f"  {t} <= {e};" for t, e in [*hist, *plain]), "end"]
    out = [f"always @(posedge {clock} or posedge {arst})", f"  if ({arst}) begin",
           *(f"    {t} <= 0;" for t, _ in hist), "  end else begin",
           *(f"    {t} <= {e};" for t, e in hist), "  end"]
    if plain:
        out += [f"always @(posedge {clock}) begin", *(f"  {t} <= {e};" for t, e in plain), "end"]
    return out


def _payload(itf: Interface, keys) -> list[str]:
    """The port names of the mapped `keys`, in key order."""
    return [pn for key in keys if key in itf.signals for pn in itf.signals[key]]


def _channel_rules(itf: Interface, label: str, valid_key: str, ready_key: str,
                   payload_keys: tuple[str, ...], ports, clock: str, live: str,
                   kind, split: bool = False, arst: str | None = None) -> tuple[list[str], list[Rule]]:
    """A valid/ready stall rule: after `valid && !ready`, `valid` stays high and
    the payload is unchanged. Owned by the valid (source) side. `split` makes
    it two rules: `<valid>_hold`, and `payload_stable` while valid stays high."""
    n = itf.name
    pre = f"{n}_{label}" if label else n
    tag = f"{label}_" if label else ""
    v = itf.one(valid_key)
    r = itf.one(ready_key)
    names = _payload(itf, payload_keys)
    payload = "{" + ", ".join(names) + "}"
    w = sum(ports[pn].width for pn in names)
    decls = [f"reg {pre}_stall_q = 1'b0;", f"reg [{w - 1}:0] {pre}_data_q = {w}'d0;",
             *_regs(clock, arst, [(f"{pre}_stall_q", f"{live} && {v} && !{r}")], [(f"{pre}_data_q", payload)])]
    if not split:
        return decls, [Rule(kind(valid_key), f"{n}__{tag}hold",
                            f"!({live} && {pre}_stall_q) || ({v} && {payload} == {pre}_data_q)")]
    stalled = f"{live} && {pre}_stall_q"
    return decls, [Rule(kind(valid_key), f"{n}__{tag}{valid_key}_hold", v, stalled),
                   Rule(kind(valid_key), f"{n}__{tag}payload_stable", f"{payload} == {pre}_data_q",
                        f"{stalled} && {v}")]


def _axi_lite_order(itf: Interface, live: str, clock: str, kind,
                    arst: str | None = None) -> tuple[list[str], list[Rule]]:
    """Cross-channel ordering: a B answers an earlier AW and an earlier W, an R an
    earlier AR. Bounded counters track the accepted requests not yet answered.

    The bound is an environment premise on the environment's own pin of each
    request channel (VALID when the design is the subordinate, READY when it
    is the manager): the environment starts no transfer that would make the
    count exceed `max_outstanding`. It never constrains a design output, it
    can always be met by holding that pin low, and it agrees with the stall
    rule (a stalled request was raised below the bound; the count only grows
    by completing a request, which ends the stall). So it narrows the
    environments covered, not the design's behaviours."""
    n = itf.name
    bound = itf.params["max_outstanding"]
    w = bound.bit_length()
    driven = PROTOCOLS["axi_lite"].roles[itf.role]

    def hs(ch: str) -> str:
        return f"{itf.one(ch + 'valid')} && {itf.one(ch + 'ready')}"

    decls: list[str] = []
    bounds: list[Rule] = []
    for ch, answer in (("aw", "b"), ("w", "b"), ("ar", "r")):
        cnt = f"{n}_{ch}_out_q"
        decls += [f"reg [{w - 1}:0] {cnt} = {w}'d0;",
                  *_regs(clock, arst, [(cnt, f"!{live} ? {w}'d0 : {cnt} + ({hs(ch)}) - "
                                             f"({hs(answer)} && {cnt} != {w}'d0)")])]
        env = next(k for k in (ch + "valid", ch + "ready") if k not in driven)
        bounds.append(Rule("assume", f"{n}__{ch}_bound", f"{cnt} < {w}'d{bound}", f"{live} && {itf.one(env)}"))
    rules = [Rule(kind("bvalid"), f"{n}__b_order", f"{n}_aw_out_q != {w}'d0 && {n}_w_out_q != {w}'d0",
                  f"{live} && {itf.one('bvalid')}"),
             Rule(kind("rvalid"), f"{n}__r_order", f"{n}_ar_out_q != {w}'d0", f"{live} && {itf.one('rvalid')}")]
    return decls, rules + bounds


def _wishbone_rules(itf: Interface, ports, clock: str, live: str, kind,
                    arst: str | None = None) -> tuple[list[str], list[Rule]]:
    """Classic (non-pipelined) Wishbone cycles."""
    n = itf.name
    cyc, stb, we, adr = (itf.one(k) for k in ("cyc", "stb", "we", "adr"))
    terms = [itf.one(k) for k in ("ack", "err", "rty") if k in itf.signals]
    term = " || ".join(terms)
    req_names = _payload(itf, ("we", "adr", "sel"))
    req = "{" + ", ".join(req_names) + "}"
    wr = sum(ports[pn].width for pn in req_names)
    decls = [f"reg {n}_stall_q = 1'b0;", f"reg [{wr - 1}:0] {n}_req_q = {wr}'d0;",
             f"reg {n}_we_q = 1'b0;"]
    plain = [(f"{n}_req_q", req), (f"{n}_we_q", we)]
    stable = f"{req} == {n}_req_q"
    if "dat_w" in itf.signals:
        dw = itf.one("dat_w")
        wd = ports[dw].width
        decls.append(f"reg [{wd - 1}:0] {n}_dat_w_q = {wd}'d0;")
        plain.append((f"{n}_dat_w_q", dw))
        stable += f" && (!{n}_we_q || {dw} == {n}_dat_w_q)"
    decls += _regs(clock, arst, [(f"{n}_stall_q", f"{live} && {cyc} && {stb} && !({term})")], plain)
    stalled = f"{live} && {n}_stall_q"
    rules = [Rule(kind("stb"), f"{n}__stb_in_cyc", cyc, f"{live} && {stb}"),
             Rule(kind("stb"), f"{n}__stb_hold", f"{cyc} && {stb}", stalled),
             Rule(kind("adr"), f"{n}__req_stable", stable, f"{stalled} && {cyc} && {stb}"),
             Rule(kind("ack"), f"{n}__term_in_cycle", f"{cyc} && {stb}", f"{live} && ({term})")]
    if len(terms) > 1:
        pairs = [f"!({a} && {b})" for i, a in enumerate(terms) for b in terms[i + 1:]]
        rules.append(Rule(kind("ack"), f"{n}__term_onehot", " && ".join(pairs), f"{live} && ({term})"))
    return decls, rules


def _rules(itf: Interface, ports, clock: str = "asiclib_clk", live: str = "asiclib_live",
           live_q: str = "asiclib_live_q", arst: str | None = None) -> tuple[list[str], list[Rule]]:
    """Monitor declarations, and the interface's rules. `arst`: see `_regs`."""
    n = itf.name
    p = PROTOCOLS[itf.protocol]
    driven = p.roles[itf.role]
    kind = lambda key: "assert" if key in driven else "assume"
    decls: list[str] = []
    rules: list[Rule] = []
    for label, v_key, r_key, payload in p.channels:
        d, r = _channel_rules(itf, label, v_key, r_key, payload, ports, clock, live, kind,
                              split=itf.protocol == "axi_stream", arst=arst)
        decls += d
        rules += r
    chk = f"{live} && {live_q}"
    if itf.protocol == "axi_lite":
        d, r = _axi_lite_order(itf, live, clock, kind, arst)
        decls += d
        rules += r
    elif itf.protocol == "axi_stream":
        if itf.params.get("tkeep_nonzero"):
            tkeep = itf.one("tkeep")
            rules.append(Rule(kind("tkeep"), f"{n}__tkeep_nonzero", f"{tkeep} != {ports[tkeep].width}'d0",
                              f"{live} && {itf.one('tvalid')}"))
    elif itf.protocol == "wishbone":
        d, r = _wishbone_rules(itf, ports, clock, live, kind, arst)
        decls += d
        rules += r
    elif itf.protocol == "cdc_gray":
        ptr = itf.one("ptr")
        w = ports[ptr].width
        diff = f"{n}_ptr_diff"
        decls += [f"reg [{w - 1}:0] {n}_ptr_q = {w}'d0;", f"wire [{w - 1}:0] {diff} = {ptr} ^ {n}_ptr_q;",
                  f"always @(posedge {clock}) {n}_ptr_q <= {ptr};"]
        # one changed bit: the difference is one of the w one-hot values
        onehot = " || ".join(f"{diff} == {w}'d{1 << i}" for i in range(w))
        rules.append(Rule(kind("ptr"), f"{n}__gray", onehot, f"{chk} && {diff} != {w}'d0"))
    elif itf.protocol == "req_ack":
        q, a = itf.one("req"), itf.one("ack")
        decls += [f"reg {n}_req_q = 1'b0;", f"reg {n}_ack_q = 1'b0;",
                  f"always @(posedge {clock}) begin", f"  {n}_req_q <= {q};", f"  {n}_ack_q <= {a};", "end"]
        rules += [Rule(kind("req"), f"{n}__req_hold", f"!({chk} && {n}_req_q && !{n}_ack_q) || {q}"),
                  Rule(kind("req"), f"{n}__req_low", f"!({chk} && !{n}_req_q && {n}_ack_q) || !{q}"),
                  Rule(kind("ack"), f"{n}__ack_low", f"!({chk} && !{n}_req_q && !{n}_ack_q) || !{a}"),
                  Rule(kind("ack"), f"{n}__ack_hold", f"!({chk} && {n}_req_q && {n}_ack_q) || {a}")]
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
        mid = f"{n}_psel_q && !({n}_penable_q && {n}_pready_q)"
        rules += [
            Rule(kind("penable"), f"{n}__setup_first",
                 f"!({live} && {psel} && {penable}) || ({live_q} && {mid})"),
            Rule(kind("penable"), f"{n}__penable_hold", f"!({chk} && {mid}) || {penable}"),
            Rule(kind("psel"), f"{n}__psel_hold", f"!({chk} && {mid}) || {psel}"),
            Rule(kind("paddr"), f"{n}__paddr_stable", f"!({chk} && {mid}) || ({paddr} == {n}_paddr_q)"),
            Rule(kind("pwrite"), f"{n}__pwrite_stable", f"!({chk} && {mid}) || ({pwrite} == {n}_pwrite_q)"),
            Rule(kind("pwdata"), f"{n}__pwdata_stable",
                 f"!({chk} && {mid} && {n}_pwrite_q) || ({pwdata} == {n}_pwdata_q)"),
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
        sample = f"{chk} && !{n}_cs_q && !{cs} && ({sclk} == {sample_level}) && ({sclk} != {n}_sclk_q)"
        rules += [
            Rule(kind("sclk"), f"{n}__sclk_idle", f"!({live} && {cs} && ({sclk} != {idle}))"),
            Rule(kind("sclk"), f"{n}__select_idle", f"!({chk} && {n}_cs_q && !{cs} && ({sclk} != {idle}))"),
            Rule(kind("mosi"), f"{n}__mosi_stable", f"!({sample}) || ({mosi} == {n}_mosi_q)"),
            Rule(kind("miso"), f"{n}__miso_stable", f"!({sample}) || ({miso} == {n}_miso_q)"),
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
    # With several clocks a reset can pulse between two edges of an interface's
    # clock: the liveness and history registers then clear asynchronously.
    arst = "asiclib_rst" if design.reset and len(design.clock_ports) > 1 else None
    if design.reset:
        active = f"!{design.reset}" if design.reset_active_low else design.reset
        reset_line = f"  wire asiclib_rst = {active};"
    if len(distinct) == 1:
        clock = distinct[0]
        lines.append(f"  wire asiclib_clk = {clock};")
        if design.reset:
            lines += [reset_line, "  reg asiclib_armed = 1'b0;",
                      f"  always @(posedge asiclib_clk{' or posedge asiclib_rst' if arst else ''}) "
                      "if (asiclib_rst) asiclib_armed <= 1'b1;",
                      "  wire asiclib_live = asiclib_armed && !asiclib_rst;"]
        else:
            lines.append("  wire asiclib_live = 1'b1;")
        lines += ["  reg asiclib_live_q = 1'b0;",
                  *("  " + x for x in _regs("asiclib_clk", arst, [("asiclib_live_q", "asiclib_live")]))]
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
                          f"  always @(posedge {n}_clk{' or posedge asiclib_rst' if arst else ''}) "
                          f"if (asiclib_rst) {n}_armed <= 1'b1;",
                          f"  wire {n}_live = {n}_armed && !asiclib_rst;"]
            else:
                lines.append(f"  wire {n}_live = 1'b1;")
            lines += [f"  reg {n}_live_q = 1'b0;",
                      *("  " + x for x in _regs(f"{n}_clk", arst, [(f"{n}_live_q", f"{n}_live")]))]
        monitor_clock = lambda itf: (f"{itf.name}_clk", f"{itf.name}_live", f"{itf.name}_live_q")
    for itf in interfaces:
        clk, live, live_q = monitor_clock(itf)
        decls, rules = _rules(itf, ports, clk, live, live_q, arst)
        lines.append(f"  // {itf.name}: {itf.protocol}, the design is the {itf.role}")
        lines += ["  " + d for d in decls]
        sensitivity = f"@(posedge {clk})" if len(design.clock_ports) > 1 else "@*"
        lines += [f"  always {sensitivity} begin"]
        lines += [f"    {'' if r.guard is None else f'if ({r.guard}) '}{r.label}: {r.kind} ({r.cond});"
                  for r in rules]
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
