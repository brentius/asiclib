"""Dependency-free VCD output for pre-edge model traces."""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from pathlib import Path
import re
import tempfile
from typing import TextIO

from asiclib.ir import Model, Signal

Value = int | str | None
Variable = tuple[str, str, int]  # dot-separated module scope, reference name, width


def _code(index: int) -> str:
    """VCD identifier codes use printable non-whitespace ASCII."""
    out = ""
    while True:
        index, digit = divmod(index, 94)
        out = chr(33 + digit) + out
        if not index:
            return out


def _token(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_$\[\]:-]", "_", name) or "_"


def _bits(value: Value, width: int) -> str:
    if isinstance(value, int):
        return format(value & ((1 << width) - 1), f"0{width}b")
    if value is None or not value:
        return "x" * width
    bits = re.sub(r"[^01]", "x", value)
    return bits[-width:].rjust(width, "x" if bits.startswith("x") else "0")


def _value(stream: TextIO, code: str, bits: str) -> None:
    stream.write(f"{bits}{code}\n" if len(bits) == 1 else f"b{bits} {code}\n")


def write_vcd(path: str | Path, signals: Sequence[Variable], rows: Iterable[Sequence[Value]], *,
              clock: Variable | None = ("model", "clk", 1), negedge: bool = False) -> None:
    """Write one 10 ns period per row, with its active edge at the midpoint.

    Each row follows the signal declaration order. Missing values can be
    supplied as None, and strings are MSB-first bit vectors.
    """
    variables = [clock, *signals] if clock is not None else list(signals)
    declarations: dict[tuple[str, ...], list[tuple[str, int, str]]] = {}
    children: dict[tuple[str, ...], dict[str, None]] = {}
    seen: set[tuple[tuple[str, ...], str]] = set()
    for index, (scope, name, width) in enumerate(variables):
        if width < 1 or (index == 0 and clock is not None and width != 1):
            raise ValueError(f"invalid VCD width {width} for {name}")
        parts = tuple(_token(part) for part in (scope or "trace").split("."))
        for k, part in enumerate(parts):
            children.setdefault(parts[:k], {})[part] = None
        base = name = _token(name)
        suffix = 2
        while (parts, name) in seen:
            name = f"{base}_{suffix}"
            suffix += 1
        seen.add((parts, name))
        declarations.setdefault(parts, []).append((name, width, _code(index)))

    with Path(path).open("w", encoding="ascii", newline="\n") as stream:
        def declare(scope: tuple[str, ...]) -> None:
            if scope:
                stream.write(f"$scope module {scope[-1]} $end\n")
            for name, width, code in declarations.get(scope, []):
                stream.write(f"$var wire {width} {code} {name} $end\n")
            for child in children.get(scope, {}):
                declare((*scope, child))
            if scope:
                stream.write("$upscope $end\n")

        stream.write("$version ASIClib $end\n$timescale 1ns $end\n")
        declare(())
        stream.write("$enddefinitions $end\n")
        idle, active = ("1", "0") if negedge else ("0", "1")
        offset = int(clock is not None)
        widths = [width for _, _, width in signals]
        codes = [_code(k + offset) for k in range(len(signals))]
        prev: list[str] = []
        end = 0
        for cycle, row in enumerate(rows):
            if len(row) != len(signals):
                raise ValueError(f"VCD cycle {cycle} has {len(row)} values for {len(signals)} signals")
            now = 10 * cycle
            stream.write(f"#{now}\n")
            if cycle == 0:
                stream.write("$dumpvars\n")
            if clock is not None:
                _value(stream, _code(0), idle)
            values = [_bits(value, width) for value, width in zip(row, widths)]
            for k, (code, bits) in enumerate(zip(codes, values)):
                if not prev or bits != prev[k]:
                    _value(stream, code, bits)
            prev = values
            if cycle == 0:
                stream.write("$end\n")
            if clock is not None:
                stream.write(f"#{now + 5}\n")
                _value(stream, _code(0), active)
            end = now + 10
        if end:
            stream.write(f"#{end}\n")
            if clock is not None:
                _value(stream, _code(0), idle)


def signal_var(scope: str, signal: Signal) -> Variable:
    parent, _, _ = signal.origin.rpartition(".")
    return (f"{scope}.{parent}" if parent else scope, signal.name, signal.width)


def model_clock(model: Model) -> Variable:
    return ("model", model.clock or "clk", 1)


def write_model_vcd(path: str | Path, model: Model, inputs: Sequence[Sequence[Value]],
                    states: Sequence[Mapping[str, Value]], outputs: Sequence[Sequence[Value]]) -> None:
    """Record each model input, register and output with its model width."""
    signals = [signal_var("model.input", sig) for sig in model.inputs]
    signals += [signal_var("model.state", sig) for sig in model.states]
    signals += [signal_var("model.output", sig) for sig, _ in model.outputs]
    rows = ([*ins, *(state.get(sig.name) for sig in model.states), *out]
            for ins, state, out in zip(inputs, states, outputs, strict=True))
    write_vcd(path, signals, rows, clock=model_clock(model), negedge=model.negedge)


def artifact_dir(workdir: str | Path | None, prefix: str) -> Path:
    """Keep artifacts after the solver/simulator scratch directory is cleaned up."""
    return Path(workdir).resolve() if workdir is not None else Path(tempfile.mkdtemp(prefix=prefix))


def artifact_lines(vcd_path: str | None, testbench_path: str | None, warnings: Sequence[str]) -> list[str]:
    paths = [(label, path) for label, path in (("VCD waveform", vcd_path),
                                               ("Verilog replay", testbench_path)) if path]
    return [f"  {label}: {path}" for label, path in paths] + [
        f"  warning: {warning}" for warning in warnings
    ]
