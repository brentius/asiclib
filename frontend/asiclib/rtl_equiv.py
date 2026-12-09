"""Compare kernel-elaborated Lean definitions with independently elaborated RTL."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from dataclasses import dataclass
import json
from pathlib import Path
import re
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic

from asiclib import emit_lean, lean_worker, tools, yosys
from asiclib.config import Design
from asiclib.errors import ASIClibError, Unsupported
from asiclib.ir import Model


@dataclass
class RtlEquivResult:
    ok: bool
    status: str
    outputs: int
    states: int
    has_prop: bool
    has_assm: bool
    seconds: float
    summary: str
    log: str = ""

    def render(self) -> str:
        head = f"rtl_equiv: {self.status.upper()} ({self.summary}, {self.seconds:.1f} s)"
        return head if self.ok else head + ("\n" + self.log[-4000:] if self.log else "")


_UNSUPPORTED_OPS = {"div", "mod", "divfloor", "modfloor", "pow", "memRead", "memWrite"}
_UNSUPPORTED_CELLS = {
    "$mem", "$mem_v2", "$dlatch", "$adlatch", "$dlatchsr", "$sr",
    "$div", "$mod", "$divfloor", "$modfloor", "$pow",
}
# Flops whose asynchronous controls `async2sync` turns into logic around a `$dff`
# (the model's level-sensitive semantics; simultaneous set and clear is `x` there,
# which the miter ignores, and the model's clear-over-set refines).
_ASYNC_FLOPS = ("$adff", "$adffe", "$dffsr", "$dffsre", "$aldff", "$aldffe")
_FORMAL = {"$check", "$assert", "$assume", "$cover"}


class _Failure(Exception):
    def __init__(self, summary: str, log: str = ""):
        super().__init__(summary)
        self.log = log


def _precheck(design: Design, model: Model) -> None:
    for present, reason in (
        (model.instances, "cut instances require a flat model"),
        (model.memories, "memories"),
        (model.blackboxes or design.blackboxes, "blackboxes"),
        (design.clock_gates, "clock gates"),
        (model.clock_relations or design.clock_relations, "clock ratios"),
    ):
        if present:
            raise Unsupported(reason)
    for node in model.nodes:
        if node.op in _UNSUPPORTED_OPS:
            raise Unsupported(f"unsupported Lean cell {node.op}")


def _export(model: Model, work: Path, timeout: float) -> dict:
    ns = f"RtlEquiv.{model.name}"
    mtext, _ = emit_lean.emit_full(model, ns)
    imports = {"import ASIClib.Export": None}
    body = []
    for line in mtext.splitlines():
        if line.startswith("import "):
            imports[line] = None
        else:
            body.append(line)
    source = work / "RtlEquivExport.lean"
    rtl = work / "lean_comb.v"
    meta = work / "lean_meta.json"
    command = (f"#asiclib_export_rtl {ns} {json.dumps(rtl.as_posix(), ensure_ascii=False)} "
               f"{json.dumps(meta.as_posix(), ensure_ascii=False)}")
    text = "\n".join([*imports, "", *body, command, ""])
    source.write_text(text, encoding="utf-8")
    for output in (rtl, meta):
        output.unlink(missing_ok=True)
    ok, stdout = lean_worker.check(source, text, module_name="RtlEquivExport", timeout=timeout)
    unsupported = re.search(r"ASICLIB_EXPORT_UNSUPPORTED:[ \t]*(.*)", stdout)
    if unsupported:
        raise Unsupported(unsupported[1].strip() or "unsupported Lean export", stdout)
    if not ok or "ASICLIB_EXPORT_OK" not in stdout or not rtl.is_file() or not meta.is_file():
        raise _Failure("Lean export failed", stdout)
    return _load_json(meta)


def _load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def _write_json(path: Path, data: dict) -> None:
    path.write_text(json.dumps(data), encoding="utf-8")


def _yosys(work: Path, name: str, commands: list[str], timeout: float, failure: str) -> str:
    script = work / (name + ".ys")
    script.write_text("\n".join(commands) + "\n", encoding="utf-8")
    r = tools.run([tools.require("yosys"), "-s", script], work, timeout=timeout)
    if r.returncode:
        raise _Failure(failure, r.stdout)
    return r.stdout


def _elaborate(design: Design, work: Path, timeout: float) -> dict:
    flags = [f"-I{yosys._bare(d)}" for d in design.include_dirs]
    flags += [f"-D{k}={v}" if v != "" else f"-D{k}" for k, v in design.defines.items()]
    if not design.synthesis:
        flags.insert(0, "-nosynthesis")
    raw = work / "gold_raw.json"
    log = _yosys(work, "gold_raw", [
        " ".join(["read_verilog", "-sv", *flags, yosys._q(source)])
        for source in design.sources
    ] + [
        f"hierarchy -check -top {design.top}",
        "proc",
        "flatten -noscopeinfo",
        # Keep the original $check triggers and unsupported latch/FF types.
        "async2sync -nolower " + " ".join(f"t:{t}" for t in _ASYNC_FLOPS),
        "dffunmap",
        "setundef -init -zero",
        "opt_clean",
        f"write_json {yosys._q(raw)}",
    ], timeout, "raw RTL elaboration failed")
    yosys.check_log(log)
    data = _load_json(raw)
    mod = data["modules"][design.top]
    for name, cell in mod["cells"].items():
        ctype = cell["type"]
        if ctype in _UNSUPPORTED_CELLS or ctype.startswith("$mem"):
            raise Unsupported(f"unsupported cell {ctype} in raw RTL")
        if ctype in data["modules"] or not ctype.startswith("$"):
            raise Unsupported(f"unflattened instance {name} ({ctype}) in raw RTL")
    if mod.get("memories"):
        raise Unsupported("memories in raw RTL")
    return data


class _Module:
    """Add ports and basic word-level cells to a Yosys JSON module."""

    def __init__(self, module: dict):
        self.ports = module["ports"]
        self.cells = module["cells"]
        self.nets = module["netnames"]
        buses = [port["bits"] for port in self.ports.values()]
        buses += [net["bits"] for net in self.nets.values()]
        buses += [bits for cell in self.cells.values() for bits in cell["connections"].values()]
        self.next_bit = 1 + max((b for bus in buses for b in bus if isinstance(b, int)), default=1)
        self.next_cell = 0

    def bits(self, width: int) -> list:
        bits = list(range(self.next_bit, self.next_bit + width))
        self.next_bit += width
        return bits

    def port(self, name: str, direction: str, bits: list) -> None:
        if name in self.ports or name in self.nets or name in self.cells:
            raise _Failure(f"generated port {name} collides with an RTL name")
        self.ports[name] = {"direction": direction, "bits": bits}
        self.nets[name] = {"hide_name": 0, "bits": bits, "attributes": {}}

    def cell(self, ctype: str, width: int, **inputs: list) -> list:
        name = f"$asiclib_rtl_equiv${self.next_cell}"
        while name in self.cells or name in self.nets or name + "_Y" in self.nets:
            self.next_cell += 1
            name = f"$asiclib_rtl_equiv${self.next_cell}"
        self.next_cell += 1
        out = self.bits(width)
        params = {"WIDTH": width} if ctype == "$mux" else {
            "Y_WIDTH": width,
            **{f"{pin}_{param}": value
               for pin, bits in inputs.items()
               for param, value in (("WIDTH", len(bits)), ("SIGNED", 0))},
        }
        self.cells[name] = {
            "hide_name": 1, "type": ctype,
            "parameters": {k: f"{v:032b}" for k, v in params.items()},
            "attributes": {}, "port_directions": dict.fromkeys(inputs, "input") | {"Y": "output"},
            "connections": inputs | {"Y": out},
        }
        # Give each generated wire a stable name across JSON round trips.
        self.nets[name + "_Y"] = {"hide_name": 1, "bits": out, "attributes": {}}
        return out

    def bool1(self, bits: list) -> list:
        if not bits:
            return ["0"]
        return bits if len(bits) == 1 else self.cell("$reduce_bool", 1, A=bits)


def _param(cell: dict, key: str, default: int = 0) -> int:
    value = cell["parameters"].get(key, default)
    return int(value, 2) if isinstance(value, str) else value


def _clock_bits(gold: _Module, model: Model) -> dict:
    bits = {}
    for clock in model.clocks:
        bus = gold.nets.get(clock, {}).get("bits", [])
        if len(bus) != 1 or not isinstance(bus[0], int):
            raise _Failure(f"cannot identify raw RTL clock {clock}")
        if len(model.clocks) > 1 and gold.ports.get(clock, {}).get("direction") != "input":
            raise _Failure(f"raw RTL clock {clock} is not an input")
        bits[bus[0]] = clock
    return bits


def _ticks(gold: _Module, model: Model) -> dict[str, str]:
    ticks = {}
    if len(model.clocks) > 1:
        for clock in model.clocks:
            name = f"tick_{clock}"
            while name in gold.ports or name in gold.nets:
                name = "_" + name
            gold.port(name, "input", gold.bits(1))
            ticks[clock] = name
    return ticks


def _check_domain(conn: dict, pin: str, clocks: dict, what: str) -> str:
    bits = conn[pin]
    if len(bits) != 1 or bits[0] not in clocks:
        raise _Failure(f"{what} is not on a declared clock")
    return clocks[bits[0]]


def _formal(design: Design, model: Model, gold: _Module, meta: dict,
            clocks: dict, ticks: dict[str, str]) -> bool:
    checks: dict[str, list] = {"prop": [], "assm": []}
    changed = False
    prefix = "$flatten\\" + str(design.wrapped) + "."
    for name, cell in list(gold.cells.items()):
        ctype = cell["type"]
        if ctype not in _FORMAL:
            continue
        del gold.cells[name]
        changed = True
        flavor = cell["parameters"].get("FLAVOR", "assert") if ctype == "$check" else ctype[1:]
        if flavor == "cover":
            continue
        if flavor not in {"assert", "assume"}:
            raise Unsupported(f"unsupported formal check {flavor} in raw RTL")
        attrs = cell["attributes"]
        internal = (name.startswith("$flatten\\") or " " in str(attrs.get("hdlname", ""))
                    or "|" in str(attrs.get("src", "")))
        if design.wrapped and name.startswith(prefix):
            internal = name[len(prefix):].startswith("\\")
        conn = cell["connections"]
        en = gold.bool1(conn["EN"])
        if ctype == "$check" and _param(cell, "TRG_WIDTH") > 0:
            domain = _check_domain(conn, "TRG", clocks, f"check {name}")
            if _param(cell, "TRG_ENABLE") != 1 or _param(cell, "TRG_POLARITY", 1) != (not model.negedge):
                raise _Failure(f"clock polarity or trigger mismatch on check {name}")
            if ticks:
                en = gold.cell("$and", 1, A=en, B=gold.ports[ticks[domain]]["bits"])
        ok = gold.cell("$or", 1, A=gold.cell("$not", 1, A=en), B=gold.bool1(conn["A"]))
        checks["prop" if flavor == "assert" or internal else "assm"].append(ok)

    for kind, what in (("prop", "assertion"), ("assm", "assumption")):
        parts = checks[kind]
        if bool(parts) != bool(meta[f"has_{kind}"]):
            raise _Failure(f"{what} presence mismatch")
        if parts:
            ok, *rest = parts
            for other in rest:
                ok = gold.cell("$and", 1, A=ok, B=other)
            gold.port(f"__asiclib_{kind}", "output", ok)
    return changed


def _initial_bits(gold: _Module) -> dict:
    values = {}
    for net in gold.nets.values():
        init = net["attributes"].pop("init", None)
        if init is None:
            continue
        bits = net["bits"]
        for bit, ch in zip(bits, str(init)[-len(bits):][::-1]):
            if isinstance(bit, int) and ch in "01":
                value = int(ch)
                if bit in values and values[bit] != value:
                    raise _Failure(f"conflicting raw RTL initial values on bit {bit}")
                values[bit] = value
    return values


def _normalize_cell(name: str) -> str:
    return name.lstrip("\\").replace(".\\", ".")


def _state_ports(gold: _Module, model: Model, meta: dict,
                 clocks: dict, ticks: dict[str, str]) -> None:
    states = {v.name: v for v in model.states}
    fields = {v["name"]: v for v in meta["states"]}
    if {k: v.width for k, v in states.items()} != {k: v["width"] for k, v in fields.items()}:
        raise _Failure("Lean export state fields differ from the model")

    # Bit IDs are local to each JSON file. Match by named nets, following the
    # reset-output mux inserted by async2sync, or by the preserved flop name.
    by_bit: dict[int, list[tuple[str, int]]] = {}
    by_cell: dict[str, list[str]] = {}
    for v in states.values():
        bits = gold.nets.get(v.origin, {}).get("bits", [])
        if len(bits) == v.width:
            for index, bit in enumerate(bits):
                if isinstance(bit, int):
                    by_bit.setdefault(bit, []).append((v.name, index))
        if v.cell:
            by_cell.setdefault(_normalize_cell(v.cell), []).append(v.name)

    reset_muxes = {}
    for name, cell in gold.cells.items():
        if cell["type"] == "$mux" and name.startswith("$auto$async2sync"):
            conn = cell["connections"]
            for pin, other in (("A", "B"), ("B", "A")):
                if all(isinstance(b, str) for b in conn[other]):
                    for q, visible, reset in zip(conn[pin], conn["Y"], conn[other]):
                        reset_muxes[q] = (visible, pin, reset, conn["S"])

    # Flop outputs `async2sync` renamed: the RTL net keeps the visible value.
    async_q = {b for net, info in gold.nets.items() if net.startswith("$auto$async2sync")
               for b in info["bits"] if isinstance(b, int)}

    init_bits = _initial_bits(gold)
    matched: dict[str, dict[int, tuple]] = {name: {} for name in states}
    for name, cell in list(gold.cells.items()):
        if cell["type"] != "$dff":
            continue
        conn = cell["connections"]
        domain = _check_domain(conn, "CLK", clocks, f"flop {name}")
        if _param(cell, "CLK_POLARITY") != (not model.negedge) or (ticks and model.negedge):
            raise _Failure(f"clock polarity mismatch on flop {name}")
        q, d = conn["Q"], conn["D"]
        named = by_cell.get(_normalize_cell(name), [])
        for index, (qb, db) in enumerate(zip(q, d)):
            reset = reset_muxes.get(qb)
            candidates = by_bit.get(reset[0] if reset else qb, [])
            if len(candidates) > 1:
                candidates = [candidate for candidate in candidates if candidate[0] in named]
            if len(candidates) == 1:
                field, offset = candidates[0]
            elif not candidates and len(named) == 1 and len(q) == states[named[0]].width:
                field, offset = named[0], index
            else:
                raise _Failure(f"cannot match raw RTL flop {name} bit {index}")
            if offset in matched[field]:
                raise _Failure(f"multiple raw RTL flops match {field} bit {offset}")
            if ticks and states[field].clock != domain:
                raise _Failure(f"clock domain mismatch on {field}")
            if ticks and not reset and qb in async_q:
                # set/clear or load logic: when the clock does not tick the next
                # value is the visible one, the state's named RTL net
                visible = gold.nets.get(states[field].origin, {}).get("bits", [])
                if len(visible) != states[field].width or not isinstance(visible[offset], int):
                    raise Unsupported(f"cannot find the visible value of {field} (asynchronous "
                                      f"set/clear or load flop without a named output) in a "
                                      f"multi-clock design")
                reset = ("visible", visible[offset])
            matched[field][offset] = (qb, db, domain, reset)
        del gold.cells[name]

    for field, v in states.items():
        parts = matched[field]
        if len(parts) != v.width:
            raise _Failure(f"cannot match all raw RTL state bits on {field}")
        ordered = [parts[i] for i in range(v.width)]
        q = [qb for qb, _, _, _ in ordered]
        d = [db for _, db, _, _ in ordered]
        init = sum(init_bits.get(bit, 0) << i for i, bit in enumerate(q))
        if init != fields[field]["init"]:
            raise _Failure(f"initial state mismatch on {field}")
        if ticks and ordered:
            domain = ordered[0][2]
            d = gold.cell("$mux", v.width, A=q, B=d, S=gold.ports[ticks[domain]]["bits"]).copy()
            # The async reset remains active when its clock does not tick.
            for i, (_, _, _, reset) in enumerate(ordered):
                if reset and reset[0] == "visible":
                    d[i] = gold.cell("$mux", 1, A=[reset[1]], B=[ordered[i][1]],
                                     S=gold.ports[ticks[domain]]["bits"])[0]
                elif reset:
                    _, pin, value, select = reset
                    a, b = ([d[i]], [value]) if pin == "A" else ([value], [d[i]])
                    d[i] = gold.cell("$mux", 1, A=a, B=b, S=select)[0]
        gold.port(f"__st_{field}", "input", q or gold.bits(1))
        gold.port(f"__nxt_{field}", "output", d or ["0"])


def _verilog_id(name: str) -> str:
    # Escaping also covers RTL port names that are Verilog keywords.
    if not name or any(ord(c) < 33 or ord(c) > 126 for c in name):
        raise Unsupported(f"invalid Verilog identifier {name!r}")
    return "\\" + name + " "


def _gate_wrapper(gold: _Module, model: Model, meta: dict,
                  clocks: dict, ticks: dict[str, str]) -> str:
    connections = {}
    for field in meta["states"]:
        name = field["name"]
        connections[f"st_{name}"] = f"__st_{name}"
        connections[f"nxt_{name}"] = f"__nxt_{name}"
    for kind in ("prop", "assm"):
        if meta[f"has_{kind}"]:
            connections[f"{kind}_ok"] = f"__asiclib_{kind}"
    synthetic = set(connections.values())
    tick_fields = {model.tick_fields[clk]: port for clk, port in ticks.items()}
    for direction, records, signals, prefix in (
        ("input", meta["inputs"], model.inputs, "in"),
        ("output", meta["outputs"], [sig for sig, _ in model.outputs], "out"),
    ):
        fields = {f["name"]: f["width"] for f in records}
        if fields != {sig.name: sig.width for sig in signals}:
            raise _Failure(f"Lean export {direction} fields differ from the model")
        mapped = set()
        for sig in signals:
            name = tick_fields.get(sig.name, sig.origin) if direction == "input" else sig.origin
            if not sig.width and name not in gold.ports:
                gold.port(name, direction, gold.bits(1) if direction == "input" else ["0"])
            port = gold.ports.get(name)
            if port and not port["bits"] and sig.width == 0:
                port["bits"] = gold.bits(1) if direction == "input" else ["0"]
                gold.nets[name]["bits"] = port["bits"]
            if not port or port["direction"] != direction or len(port["bits"]) != max(1, sig.width):
                raise _Failure(f"raw RTL port mismatch on {name}")
            if name in mapped:
                raise _Failure(f"multiple Lean fields match raw RTL port {name}")
            connections[f"{prefix}_{sig.name}"] = name
            mapped.add(name)
        for name, port in gold.ports.items():
            if port["direction"] != direction or name in mapped or name in synthetic:
                continue
            if direction == "input" and len(port["bits"]) == 1 and port["bits"][0] in clocks:
                continue
            raise _Failure(f"no Lean {direction} field for raw RTL port {name}")

    decls = []
    for name, port in gold.ports.items():
        width, offset = len(port["bits"]), port.get("offset", 0)
        left, right = offset + width - 1, offset
        if port.get("upto"):
            left, right = right, left
        rng = f"[{left}:{right}] " if width > 1 or offset else ""
        signed = "signed " if port.get("signed") else ""
        decls.append(f"  {port['direction']} {signed}{rng}{_verilog_id(name)}")
    pins = [f"    .{_verilog_id(pin)}({_verilog_id(port)})" for pin, port in connections.items()]
    return ("module asiclib_gate_wrap(\n" + ",\n".join(decls) + "\n);\n"
            "  asiclib_lean_comb u_lean(\n" + ",\n".join(pins) + "\n  );\nendmodule\n")


def _compare(design: Design, model: Model, meta: dict, work: Path, timeout: float,
             *, raw_data: dict | None = None) -> None:
    data = _elaborate(design, work, timeout) if raw_data is None else raw_data
    gold = _Module(data["modules"][design.top])
    ticks = _ticks(gold, model)
    if _formal(design, model, gold, meta, _clock_bits(gold, model), ticks):
        formal, clean = work / "gold_formal.json", work / "gold_clean.json"
        _write_json(formal, data)
        _yosys(work, "gold_clean", [
            f"read_json {yosys._q(formal)}", "opt_clean", f"write_json {yosys._q(clean)}",
        ], timeout, "raw RTL cleanup failed")
        data = _load_json(clean)
        gold = _Module(data["modules"][design.top])
    clocks = _clock_bits(gold, model)
    _state_ports(gold, model, meta, clocks, ticks)
    wrapper = work / "gate_comb.v"
    wrapper.write_text(_gate_wrapper(gold, model, meta, clocks, ticks), encoding="utf-8")
    comb = work / "gold_comb.json"
    _write_json(comb, data)
    _yosys(work, "rtl_equiv", [
        f"read_json {yosys._q(comb)}",
        "design -stash gold",
        f"read_verilog -sv {yosys._q(work / 'lean_comb.v')}",
        f"read_verilog -sv {yosys._q(wrapper)}",
        "hierarchy -check -top asiclib_gate_wrap",
        "proc",
        "flatten -noscopeinfo",
        "design -stash gate",
        f"design -copy-from gold -as gold {design.top}",
        "design -copy-from gate -as gate asiclib_gate_wrap",
        "miter -equiv -flatten -ignore_gold_x -make_assert gold gate miter",
        "hierarchy -top miter",
        "opt_clean",
        "sat -verify -prove trigger 0 -enable_undef -set-def-inputs -show-inputs -show-outputs miter",
    ], timeout, "Yosys SAT equivalence failed")


def prove(design: Design, model: Model, workdir: str | Path | None = None,
          timeout: float = 600.0) -> RtlEquivResult:
    """Prove agreement on initial state, outputs, next state and formal checks."""
    start = monotonic()
    outputs, states = len(model.outputs), len(model.states)
    has_prop, has_assm = bool(model.asserts()), bool(model.assumes())

    def result(status: str, summary: str, log: str = "") -> RtlEquivResult:
        return RtlEquivResult(status != "failed", status, outputs, states, has_prop, has_assm,
                              monotonic() - start, summary, log)

    stage = "Lean export"
    try:
        _precheck(design, model)
        directory = TemporaryDirectory(prefix="asiclib-rtl-equiv-") if workdir is None else nullcontext(workdir)
        with directory as location:
            work = Path(location).resolve()
            work.mkdir(parents=True, exist_ok=True)
            with ThreadPoolExecutor(max_workers=2) as pool:
                export = pool.submit(_export, model, work, timeout)
                elaborate = pool.submit(_elaborate, design, work, timeout)
                meta = export.result()
                outputs, states = len(meta["outputs"]), len(meta["states"])
                has_prop, has_assm = bool(meta["has_prop"]), bool(meta["has_assm"])
                stage = "RTL equivalence"
                data = elaborate.result()
            _compare(design, model, meta, work, timeout, raw_data=data)
    except Unsupported as exc:
        return result("skipped", exc.args[0], exc.args[1] if len(exc.args) > 1 else "")
    except _Failure as exc:
        return result("failed", str(exc), exc.log)
    except TimeoutExpired as exc:
        return result("failed", f"{stage} timed out", tools.timeout_log(exc))
    except (ASIClibError, OSError, ValueError, KeyError) as exc:
        return result("failed", f"{stage} failed", str(exc))
    summary = f"{outputs} outputs, {states} states"
    if has_prop:
        summary += ", assertions"
    if has_assm:
        summary += ", assumptions"
    return result("proved", summary)
