"""Bounded, untrusted reachability witnesses for embedded cover checks."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

from asiclib import btor, invariant, sim, vcd
from asiclib.errors import ASIClibError
from asiclib.ir import Check, Model, sanitize

DEFAULT_BOUND = 40
Values = dict[str, int | str]


@dataclass
class CoverResult:
    name: str
    origin: str
    status: str  # "reached" | "unreached" | "error"
    bound: int
    engine: str | None = None
    cycle: int | None = None
    witness: Path | None = None
    vcd: Path | None = None
    initial_state: Values = field(default_factory=dict)
    inputs: list[Values] = field(default_factory=list)
    error: str | None = None

    def render(self) -> str:
        label = f"cover {self.name}" + (f" ({self.origin})" if self.origin else "")
        if self.status == "reached":
            artifacts = f"witness {self.witness}" + (f", VCD {self.vcd}" if self.vcd else "")
            return f"{label}: reached at cycle {self.cycle} ({self.engine}, {artifacts})"
        if self.status == "unreached":
            return f"{label}: unreached within bound {self.bound} (not a proof of unreachability)"
        return f"{label}: error: {self.error}"

    def as_dict(self) -> dict:
        return {
            "name": self.name, "origin": self.origin, "status": self.status, "bound": self.bound,
            "engine": self.engine, "cycle": self.cycle, "witness": str(self.witness) if self.witness else None,
            "vcd": str(self.vcd) if self.vcd else None, "initial_state": self.initial_state,
            "inputs": self.inputs, "error": self.error,
        }


def _write_vcd(model: Model, path: Path, states: list[Values], inputs: list[Values], *, replay: bool) -> None:
    input_rows = [[frame.get(sig.name) for sig in model.inputs] for frame in inputs]
    if replay and any(sig.name not in frame for frame in states for sig in model.states) and sim.can_simulate(model) and all(
            isinstance(value, int) for row in input_rows for value in row):
        replayed, _ = sim.state_probe_trace(model, input_rows)
        states = [replay | witness for replay, witness in zip(replayed, states, strict=True)]
    signals = [vcd.signal_var("model.input", sig) for sig in model.inputs]
    state_signals = [*model.states, *invariant.memory_signals(model).values()]
    signals += [vcd.signal_var("model.state", sig) for sig in state_signals]
    rows = ([*row, *(state.get(sig.name) for sig in state_signals)]
            for row, state in zip(input_rows, states, strict=True))
    clock = vcd.model_clock(model) if model.clock else None
    vcd.write_vcd(path, signals, rows, clock=clock, negedge=model.negedge)


def _search(model: Model, check: Check, prefix: Path, bound: int, timeout: float,
            arbitrary_memory_init: bool) -> CoverResult:
    result = CoverResult(check.name, check.origin, "error", bound)
    witness = prefix.with_suffix(".witness")
    waveform = prefix.with_suffix(".vcd")
    logs = []
    try:
        witness.unlink(missing_ok=True)
        waveform.unlink(missing_ok=True)
        for engine in invariant.BMC_ENGINES:
            delayed = engine == "pono"
            src = prefix.with_suffix(".pono.btor" if delayed else ".btor")
            problem = btor.emit_cover(model, check, delayed=delayed, arbitrary_memory_init=arbitrary_memory_init)
            src.write_text(problem, encoding="utf-8")
            answer = invariant.run_bmc(src, engine, bound + int(delayed), timeout)
            if answer.status == "error":
                logs.append(f"{engine}: {answer.log}")
                continue
            result.engine = engine
            if answer.status == "bounded":
                result.status = "unreached"
                return result
            witness.write_text(answer.log, encoding="utf-8")
            result.witness = witness
            input_frames, state_frames = invariant.parse_witness(problem, answer.log)
            if set(input_frames) != set(range(len(input_frames))):
                raise ASIClibError("nonconsecutive input frames in BTOR2 witness")
            # Pono samples the cover into a monitor. Drop its extra frame.
            cycle = len(input_frames) - 1 - int(delayed)
            if not 0 <= cycle <= bound:
                raise ASIClibError("BTOR2 witness lies outside the cover bound")

            def value(bits: str) -> int | str:
                return bits if "x" in bits else int(bits, 2)

            inputs = [{name: value(bits) for name, bits in input_frames[n].items()}
                      for n in range(cycle + 1)]
            regs = {sig.name: sig for sig in model.states}
            names = regs | invariant.memory_signals(model)
            states = [{names[symbol].name: value(bits) for symbol, bits in state_frames.get(n, {}).items()
                       if symbol in names} for n in range(cycle + 1)]
            states[0] = {sig.name: sig.init for sig in (regs if arbitrary_memory_init else names).values()} | states[0]
            _write_vcd(model, waveform, states, inputs, replay=not arbitrary_memory_init)
            result.status = "reached"
            result.cycle = cycle
            result.vcd = waveform
            result.initial_state = states[0]
            result.inputs = inputs
            return result
    except (ASIClibError, OSError, ValueError) as exc:
        logs.append(str(exc))
    result.error = "\n".join(logs)
    return result


def run(model: Model, workdir: str | Path, bound: int = DEFAULT_BOUND, timeout: float = 60, *,
        arbitrary_memory_init: bool = False) -> list[CoverResult]:
    """Search each cover independently, in model order, through cycle `bound`."""
    if bound < 0:
        raise ASIClibError("cover bound must be nonnegative")
    checks = [check for check in model.checks if check.flavor == "cover"]
    if not checks:
        return []
    work = Path(workdir).resolve()
    work.mkdir(parents=True, exist_ok=True)
    used: set[str] = set()
    prefixes = []
    for check in checks:
        base = f"cover_{sanitize(check.name)}"
        name, suffix = base, 1
        while name.casefold() in used:
            suffix += 1
            name = f"{base}_{suffix}"
        used.add(name.casefold())
        prefixes.append(work / name)
    with ThreadPoolExecutor(max_workers=min(4, len(checks))) as pool:
        return list(pool.map(lambda check, prefix: _search(model, check, prefix, bound, timeout,
                                                          arbitrary_memory_init), checks, prefixes))
