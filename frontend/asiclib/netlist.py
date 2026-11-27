"""A thin, typed view of Yosys's JSON netlist.

Yosys JSON connects cells and ports by *bit*: every signal bit is an integer
net id, or one of the constants "0", "1", "x", "z". A bus is a little-endian
tuple of bits. This module only parses and indexes; it makes no semantic
decisions (that is the emitter's job, from M1).
"""

from __future__ import annotations

from dataclasses import dataclass, field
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
