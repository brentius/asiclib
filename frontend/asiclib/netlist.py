"""A thin, typed view of Yosys's JSON netlist.

Yosys JSON connects cells and ports by *bit*: every signal bit is an integer
net id, or one of the constants "0", "1", "x", "z". A bus is a little-endian
tuple of bits. This module only parses and indexes; it makes no semantic
decisions (that is the emitter's job, from M1).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Union

from asiclib.errors import ASIClibError

Bit = Union[int, str]


def param_int(value: str | int, signed: bool = False) -> int:
    """Decode a Yosys parameter (a binary string, or an int in older output)."""
    if isinstance(value, int):
        return value
    text = value.strip()
    if not text or any(c not in "01" for c in text):
        raise ASIClibError(f"parameter {value!r} is not a binary integer")
    number = int(text, 2)
    if signed and text[0] == "1":
        number -= 1 << len(text)
    return number


@dataclass
class Port:
    name: str
    direction: str
    bits: tuple[Bit, ...]

    @property
    def width(self) -> int:
        return len(self.bits)


@dataclass
class Cell:
    name: str
    type: str
    parameters: dict[str, str]
    connections: dict[str, tuple[Bit, ...]]
    port_directions: dict[str, str]
    attributes: dict[str, str] = field(default_factory=dict)

    @property
    def internal(self) -> bool:
        """A Yosys internal cell (`$add`, `$dff`, ...) rather than a module instance."""
        return self.type.startswith("$")

    def param(self, name: str, signed: bool = False) -> int:
        if name not in self.parameters:
            raise ASIClibError(f"{self.name} ({self.type}): missing parameter {name}")
        return param_int(self.parameters[name], signed)


@dataclass
class Module:
    name: str
    ports: dict[str, Port]
    cells: dict[str, Cell]
    netnames: dict[str, tuple[Bit, ...]]
    attributes: dict[str, str]
    net_attributes: dict[str, dict[str, str]] = field(default_factory=dict)

    @property
    def blackbox(self) -> bool:
        return str(self.attributes.get("blackbox", "0")).strip("0") != ""


@dataclass
class Netlist:
    modules: dict[str, Module]
    top: str
    script: str = ""
    digest: str = ""
    log: str = ""

    @classmethod
    def from_json(cls, data: dict, top: str, script: str = "", digest: str = "",
                  log: str = "") -> "Netlist":
        modules = {}
        for name, raw in data.get("modules", {}).items():
            ports = {p: Port(p, v["direction"], tuple(v["bits"]))
                     for p, v in raw.get("ports", {}).items()}
            cells = {c: Cell(c, v["type"], dict(v.get("parameters", {})),
                             {k: tuple(b) for k, b in v.get("connections", {}).items()},
                             dict(v.get("port_directions", {})), dict(v.get("attributes", {})))
                     for c, v in raw.get("cells", {}).items()}
            nets = {n: tuple(v["bits"]) for n, v in raw.get("netnames", {}).items()}
            net_attrs = {n: dict(v.get("attributes", {})) for n, v in raw.get("netnames", {}).items()}
            modules[name] = Module(name, ports, cells, nets, dict(raw.get("attributes", {})), net_attrs)
        if top not in modules:
            raise ASIClibError(f"top module {top!r} not in the netlist")
        return cls(modules, top, script, digest, log)

    @property
    def top_module(self) -> Module:
        return self.modules[self.top]


# ---------------------------------------------------------------------------
# Gate-level netlists (M5)
#
# `read_liberty` turns standard cells into Yosys's fine-grained gates
# (`$_AND_`, `$_DFF_PP0_`, ...). `coarsen` rewrites them, in place, as the
# 1-bit word-level cells the emitter already models, so a gate netlist is
# just another netlist to the IR. Compound gates (`$_AOI3_`, ...) become a few
# cells joined by fresh nets.

_FINE_1 = {"$_BUF_": "$pos", "$_NOT_": "$not"}
_FINE_2 = {"$_AND_": "$and", "$_OR_": "$or", "$_XOR_": "$xor", "$_XNOR_": "$xnor"}


def coarsen(mod: Module) -> int:
    """Rewrite fine-grained gate cells as 1-bit word-level cells. Returns how many."""
    next_bit = 1 + max([b for bits in mod.netnames.values() for b in bits if isinstance(b, int)]
                       + [b for c in mod.cells.values() for bits in c.connections.values()
                          for b in bits if isinstance(b, int)] + [0])
    new: dict[str, Cell] = {}
    done = 0

    def fresh() -> int:
        nonlocal next_bit
        next_bit += 1
        return next_bit - 1

    def cell(name, kind, conns, params=None):
        p = {"A_SIGNED": "0", "B_SIGNED": "0", "A_WIDTH": "1", "B_WIDTH": "1", "Y_WIDTH": "1"}
        if kind in ("$not", "$pos"):
            p = {"A_SIGNED": "0", "A_WIDTH": "1", "Y_WIDTH": "1"}
        if kind == "$mux":
            p = {"WIDTH": "1"}
        if params is not None:
            p = params
        dirs = {k: ("output" if k in ("Y", "Q") else "input") for k in conns}
        new[name] = Cell(name, kind, p, {k: tuple(v) for k, v in conns.items()}, dirs, {})

    for name, c in list(mod.cells.items()):
        t, k = c.type, c.connections
        if not t.startswith("$_"):
            new[name] = c
            continue
        done += 1
        A, B, C, D, S, Y = (k.get(x) for x in ("A", "B", "C", "D", "S", "Y"))
        if t in _FINE_1:
            cell(name, _FINE_1[t], {"A": A, "Y": Y})
        elif t in _FINE_2:
            cell(name, _FINE_2[t], {"A": A, "B": B, "Y": Y})
        elif t in ("$_NAND_", "$_NOR_"):
            w = (fresh(),)
            cell(name + "$0", "$and" if t == "$_NAND_" else "$or", {"A": A, "B": B, "Y": w})
            cell(name, "$not", {"A": w, "Y": Y})
        elif t in ("$_ANDNOT_", "$_ORNOT_"):  # A & !B, A | !B
            w = (fresh(),)
            cell(name + "$0", "$not", {"A": B, "Y": w})
            cell(name, "$and" if t == "$_ANDNOT_" else "$or", {"A": A, "B": w, "Y": Y})
        elif t in ("$_MUX_", "$_NMUX_"):
            if t == "$_MUX_":
                cell(name, "$mux", {"A": A, "B": B, "S": S, "Y": Y})
            else:
                w = (fresh(),)
                cell(name + "$0", "$mux", {"A": A, "B": B, "S": S, "Y": w})
                cell(name, "$not", {"A": w, "Y": Y})
        elif t in ("$_AOI3_", "$_OAI3_"):  # !((A & B) | C), !((A | B) & C)
            w1, w2 = (fresh(),), (fresh(),)
            inner, outer = ("$and", "$or") if t == "$_AOI3_" else ("$or", "$and")
            cell(name + "$0", inner, {"A": A, "B": B, "Y": w1})
            cell(name + "$1", outer, {"A": w1, "B": C, "Y": w2})
            cell(name, "$not", {"A": w2, "Y": Y})
        elif t in ("$_AOI4_", "$_OAI4_"):  # !((A & B) | (C & D)), !((A | B) & (C | D))
            w1, w2, w3 = (fresh(),), (fresh(),), (fresh(),)
            inner, outer = ("$and", "$or") if t == "$_AOI4_" else ("$or", "$and")
            cell(name + "$0", inner, {"A": A, "B": B, "Y": w1})
            cell(name + "$1", inner, {"A": C, "B": D, "Y": w2})
            cell(name + "$2", outer, {"A": w1, "B": w2, "Y": w3})
            cell(name, "$not", {"A": w3, "Y": Y})
        elif t in ("$_DFF_P_", "$_DFF_N_"):
            cell(name, "$dff", {"CLK": k["C"], "D": k["D"], "Q": k["Q"]},
                 {"WIDTH": "1", "CLK_POLARITY": "1" if t[-2] == "P" else "0"})
        elif re.fullmatch(r"\$_DFF_[PN][PN][01]_", t):
            clk, rst, val = t[6], t[7], t[8]
            cell(name, "$adff", {"CLK": k["C"], "ARST": k["R"], "D": k["D"], "Q": k["Q"]},
                 {"WIDTH": "1", "CLK_POLARITY": "1" if clk == "P" else "0",
                  "ARST_POLARITY": "1" if rst == "P" else "0", "ARST_VALUE": val})
        elif t in ("$_DLATCH_P_", "$_DLATCH_N_"):
            cell(name, "$dlatch", {"EN": k["E"], "D": k["D"], "Q": k["Q"]},
                 {"WIDTH": "1", "EN_POLARITY": "1" if t[-2] == "P" else "0"})
        elif re.fullmatch(r"\$_DLATCH_[PN][PN][01]_", t):
            en, rst, val = t[9], t[10], t[11]
            cell(name, "$adlatch", {"EN": k["E"], "ARST": k["R"], "D": k["D"], "Q": k["Q"]},
                 {"WIDTH": "1", "EN_POLARITY": "1" if en == "P" else "0",
                  "ARST_POLARITY": "1" if rst == "P" else "0", "ARST_VALUE": val})
        else:
            new[name] = c  # left for the IR to reject (set/reset flops, ...)
            done -= 1
    mod.cells = new
    return done
