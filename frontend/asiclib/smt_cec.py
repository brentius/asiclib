"""Use incremental SMT to search for invariants and netlist equivalences.

The solver guides proof generation. Lean checks the resulting invariants,
cutpoints, and equivalence obligations.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
import os
from pathlib import Path
import re
import shutil
import subprocess
import threading
import time
from typing import TYPE_CHECKING
import weakref

from asiclib import emit_lean, tools
from asiclib.errors import Unsupported
from asiclib.ir import Bus, Model, Node, Piece, Ref, StateVar

if TYPE_CHECKING:
    from asiclib.cutpoints import WordCutpointGroup
    from asiclib.netlist_eq import FlopMatch


_SOLVER_ARGS = {
    "bitwuzla": ("--lang=smt2",),
    "z3": ("-in", "-smt2"),
    "yices-smt2": ("--incremental",),
}


def find_smt_solver() -> tuple[str, Path] | None:
    override = os.environ.get("ASICLIB_SMT_SOLVER")
    if override is not None:
        kind = Path(override).stem.lower()
        if kind not in _SOLVER_ARGS:
            return None
        if override.lower() == kind:
            path = tools.find(kind)
        else:
            path = Path(override).expanduser()
            if not path.is_file():
                found = shutil.which(override)
                path = Path(found) if found else None
        return (kind, path.resolve()) if path is not None and path.is_file() else None

    for kind in _SOLVER_ARGS:
        path = tools.find(kind)
        if path is not None and path.is_file():
            return kind, path.resolve()
    return None


def _solver_command(kind: str, path: Path) -> list[str]:
    return [str(path), *_SOLVER_ARGS[kind]]


# Tokens for solver replies, including quoted symbols and SMT-LIB strings.
_TOKEN = re.compile(r';[^\n]*|"(?:""|[^"])*"|\|[^|]*\||[()]|[^\s();]+')
_SIMPLE_SYMBOL = re.compile(r"[A-Za-z_][A-Za-z_0-9]*\Z")


def _symbol(name: str) -> str:
    if _SIMPLE_SYMBOL.fullmatch(name):
        return name
    if any(c in "|\\" or not c.isprintable() for c in name):
        raise Unsupported(f"cannot encode SMT symbol {name!r}")
    return f"|{name}|"


def _parse_values(tokens: list[str], names: list[str]) -> dict[str, int]:
    try:
        stack: list[list] = [[]]
        for token in tokens:
            if token == "(":
                child: list = []
                stack[-1].append(child)
                stack.append(child)
            elif token == ")":
                stack.pop()
            else:
                stack[-1].append(token)
        root, = stack
        pairs, = root
        result = {}
        for name, value in pairs:
            if isinstance(value, str) and value.startswith("#b"):
                result[name.strip("|")] = int(value[2:], 2)
            elif isinstance(value, str) and value.startswith("#x"):
                result[name.strip("|")] = int(value[2:], 16)
            elif isinstance(value, list) and len(value) == 3 and value[0] == "_" and value[1].startswith("bv"):
                result[name.strip("|")] = int(value[1][2:])
            else:
                raise ValueError(f"unexpected value {value!r}")
        return {name: result[name.strip("|")] for name in names}
    except (AttributeError, IndexError, KeyError, TypeError, ValueError) as exc:
        raise Unsupported(f"invalid SMT get-value response: {' '.join(tokens)[:200]}") from exc


class _Watchdog:
    """One daemon thread per session, started on first use, that runs
    `on_expire` when an armed deadline passes. Arming and disarming only take a
    lock (no thread per query). `on_expire` runs under that lock, so once
    `disarm` returns the callback has either completed or will never run."""

    def __init__(self, on_expire: Callable[[], None]):
        self._cond = threading.Condition()
        self._deadlines: dict[int, float] = {}
        self._serial = 0
        self._closed = False
        self._thread: threading.Thread | None = None
        self._on_expire = on_expire

    def arm(self, timeout: float) -> int:
        with self._cond:
            self._serial += 1
            self._deadlines[self._serial] = time.monotonic() + max(0.0, timeout)
            if self._thread is None and not self._closed:
                self._thread = threading.Thread(target=self._run, name="asiclib-smt-watchdog",
                                                daemon=True)
                self._thread.start()
            self._cond.notify()
            return self._serial

    def disarm(self, token: int) -> None:
        with self._cond:
            self._deadlines.pop(token, None)
            self._cond.notify()

    def close(self) -> None:
        with self._cond:
            self._closed = True
            self._deadlines.clear()
            self._cond.notify()
        thread = self._thread
        if thread is not None and thread is not threading.current_thread():
            thread.join(timeout=5.0)

    def _run(self) -> None:
        with self._cond:
            while not self._closed:
                if not self._deadlines:
                    self._cond.wait()
                    continue
                remaining = min(self._deadlines.values()) - time.monotonic()
                if remaining > 0:
                    self._cond.wait(remaining)
                    continue
                self._deadlines.clear()
                try:
                    self._on_expire()
                except Exception:   # pragma: no cover - the kill is best effort
                    pass


class SmtSession:
    """A single interactive solver. A watchdog kills a stalled query."""

    def __init__(self, solver: tuple[str, Path] | None = None):
        # the watchdog holds the session weakly, so an abandoned session is still collected
        ref = weakref.ref(self)

        def expire() -> None:
            session = ref()
            if session is not None:
                session._expire()

        self._watchdog = _Watchdog(expire)
        solver = solver or find_smt_solver()
        if solver is None:
            raise Unsupported("no SMT solver found (Bitwuzla, Z3, or Yices)")
        try:
            self.proc = subprocess.Popen(
                _solver_command(*solver), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
                env=tools._env(),
            )
        except OSError as exc:
            raise Unsupported(f"cannot start SMT solver {solver[1]}: {exc}") from exc
        self.dead = False
        try:
            logic = "(set-logic QF_BV)"
            models = "(set-option :produce-models true)"
            self.send(f"{models}\n{logic}" if solver[0] == "yices-smt2" else f"{logic}\n{models}")
        except BaseException:
            self.close()
            raise

    def __enter__(self) -> SmtSession:
        return self

    def __exit__(self, *_exc) -> None:
        self.close()

    def __del__(self) -> None:
        self.close()

    def close(self) -> None:
        watchdog = getattr(self, "_watchdog", None)
        if watchdog is not None:
            try:
                watchdog.close()
            except Exception:   # pragma: no cover - e.g. from `__del__` at interpreter exit
                pass
        proc = getattr(self, "proc", None)
        if proc is None or proc.stdout.closed:
            return
        self.dead = True
        if proc.poll() is None:
            proc.kill()
        proc.wait()
        # A flush can fail if a write was interrupted by the watchdog.
        try:
            proc.stdin.close()
        except OSError:
            pass
        proc.stdout.close()

    def _expire(self) -> None:
        self.dead = True
        proc = getattr(self, "proc", None)
        if proc is not None and proc.poll() is None:
            proc.kill()

    def arm(self, timeout: float) -> int:
        """Kill the solver unless `disarm` is called within `timeout` seconds."""
        return self._watchdog.arm(timeout)

    def disarm(self, token: int) -> None:
        self._watchdog.disarm(token)

    def send(self, cmd: str, *, timeout: float | None = None) -> None:
        if self.dead:
            return
        token = self.arm(timeout) if timeout is not None else None
        try:
            self.proc.stdin.write(cmd + "\n")
            self.proc.stdin.flush()
        except OSError as exc:
            if not self.dead:
                raise Unsupported("SMT solver closed its input") from exc
        finally:
            if token is not None:
                self.disarm(token)
        if self.dead:
            self.close()
            raise Unsupported("SMT solver timed out during write")

    def push(self) -> None:
        self.send("(push 1)")

    def pop(self) -> None:
        self.send("(pop 1)")

    def assert_expr(self, expr: str) -> None:
        self.send(f"(assert {expr})")

    def _response(self) -> list[str]:
        tokens: list[str] = []
        depth = 0
        while line := self.proc.stdout.readline():
            for token in _TOKEN.findall(line):
                if token.startswith(";") or (not tokens and token == "success"):
                    continue
                tokens.append(token)
                depth += (token == "(") - (token == ")")
            if tokens and depth <= 0:
                return tokens
        return []

    def _query(self, command: str, timeout: float) -> list[str] | None:
        if self.dead:
            return None
        token = self.arm(timeout)
        try:
            self.send(command)
            tokens = self._response()
        except Unsupported:
            if not self.dead:
                raise
            tokens = []
        finally:
            self.disarm(token)
        if self.dead:
            self.close()
            return None
        if not tokens or tokens[0] == "(" and tokens[1:2] == ["error"]:
            raise Unsupported(f"SMT solver failed on {command[:100]}: {' '.join(tokens)[:200] or 'EOF'}")
        return tokens

    def check_sat(self, timeout: float = 10.0) -> str:
        reply = self._query("(check-sat)", timeout)
        if reply is None:
            return "unknown"
        if len(reply) != 1 or reply[0] not in {"sat", "unsat", "unknown"}:
            raise Unsupported(f"unexpected SMT check-sat response: {' '.join(reply)[:200]}")
        return reply[0]

    def get_values(self, names: list[str], timeout: float = 10.0) -> dict[str, int]:
        if not names:
            return {}
        arguments = " ".join(name if name.startswith("|") else _symbol(name) for name in names)
        reply = self._query(f"(get-value ({arguments}))", timeout)
        return {} if reply is None else _parse_values(reply, names)


def _sort(width: int) -> str:
    if width <= 0:
        raise Unsupported(f"SMT does not support a bit-vector of width {width}")
    return f"(_ BitVec {width})"


def _bv(value: int, width: int) -> str:
    if width <= 0:
        _sort(width)
    value %= 1 << width
    if value.bit_length() > 2000:
        # Binary literals avoid Python's decimal integer string limit.
        return f"#b{value:0{width}b}"
    return f"(_ bv{value} {width})"


def _declare(name: str, width: int) -> str:
    return f"(declare-const {name} {_sort(width)})"


def _define(name: str, width: int, expr: str) -> str:
    return f"(define-fun {name} () {_sort(width)} {expr})"


def _apply(op: str, *terms: str) -> str:
    return f"({op} {' '.join(terms)})"


def _fold(op: str, terms: list[str], empty: str) -> str:
    """Balance wide reductions and concatenations."""
    while len(terms) > 1:
        terms = [_apply(op, *terms[k:k + 2]) if k + 1 < len(terms) else terms[k]
                 for k in range(0, len(terms), 2)]
    return terms[0] if terms else empty


def _slice(expr: str, width: int, lo: int, length: int) -> str:
    """The zero-padding slice used by Cells.sliceF."""
    if lo >= width:
        return _bv(0, length)
    take = min(length, width - lo)
    if lo == 0 and take == width:
        term = expr
    else:
        term = _apply(f"(_ extract {lo + take - 1} {lo})", expr)
    return _extend(term, take, length)


def _extend(expr: str, old: int, new: int, signed: bool = False) -> str:
    if old == new:
        return expr
    if old > new:
        return _apply(f"(_ extract {new - 1} 0)", expr)
    extension = "sign_extend" if signed else "zero_extend"
    return _apply(f"(_ {extension} {new - old})", expr)


def _of_bool(expr: str, width: int) -> str:
    return _apply("ite", expr, _bv(1, width), _bv(0, width))


def _is_zero(expr: str, width: int) -> str:
    return _apply("=", expr, _bv(0, width))


def _one(expr: str, width: int, bit: int) -> str:
    return _apply("=", _slice(expr, width, bit, 1), "#b1")


def _not(expr: str) -> str:
    return _apply("not", expr)


class ModelSmtEncoder:
    """Encode the IR in dependency order, sharing input names across models."""

    def __init__(self, model: Model, prefix: str = ""):
        if model.memories or model.instances:
            raise Unsupported("SMT CEC requires a flat model without memories")
        self.model = model
        self.prefix = prefix
        self.widths: dict[Ref, int] = {}
        for space, signals in (("i", model.inputs), ("s", model.states), ("w", model.nodes)):
            for sig in signals:
                if sig.width <= 0:
                    op = f" ({sig.op})" if isinstance(sig, Node) else ""
                    raise Unsupported(f"{sig.name}{op}: SMT CEC does not support width {sig.width}")
                self.widths[Ref(space, sig.name)] = sig.width
        self.bindings: dict[Ref, str] = {}
        self.slices: dict[tuple[Ref, int, int], str] = {}

    def ref(self, ref: Ref) -> str:
        if ref in self.bindings:
            return self.bindings[ref]
        if ref.space == "i":
            return _symbol(f"in__{ref.name}")
        return _symbol(f"{self.prefix}{ref.space}_{ref.name}")

    def state(self, name: str) -> str:
        return self.ref(Ref("s", name))

    def next_state(self, name: str) -> str:
        return _symbol(f"{self.prefix}next_{name}")

    def piece(self, piece: Piece) -> str:
        if piece.length <= 0:
            _sort(piece.length)
        if piece.ref is None:
            return _bv(piece.value, piece.length)
        cut = self.slices.get((piece.ref, piece.lo, piece.length))
        if cut is not None:
            return cut
        return _slice(self.ref(piece.ref), self.widths[piece.ref], piece.lo, piece.length)

    def bus(self, bus: Bus) -> tuple[str, int]:
        if not bus:
            raise Unsupported("SMT CEC does not support an empty bus")
        return (_fold("concat", [self.piece(p) for p in reversed(bus)], ""),
                sum(p.length for p in bus))

    def node_expr(self, n: Node) -> str:
        op, a, y = n.op, n.args, n.width
        bus = self.bus
        if op == "bus":
            return bus(a[0])[0]
        if op in ("not", "pos", "neg"):
            x = _extend(*bus(a[2]), y, a[0])
            return x if op == "pos" else _apply(f"bv{op}", x)
        if op in ("and", "or", "xor", "xnor", "add", "sub", "mul"):
            x, z = (_extend(*bus(b), y, a[0]) for b in a[2:4])
            if op == "xnor":
                return _apply("bvnot", _apply("bvxor", x, z))
            return _apply(f"bv{op}", x, z)
        if op in ("lt", "le", "gt", "ge", "eq", "ne"):
            (x, wx), (z, wz) = bus(a[2]), bus(a[3])
            width = max(wx, wz)
            x, z = _extend(x, wx, width, a[0]), _extend(z, wz, width, a[0])
            if op in ("eq", "ne"):
                cond = _apply("=", x, z)
                return _of_bool(_not(cond) if op == "ne" else cond, y)
            sign = "s" if a[0] else "u"
            return _of_bool(_apply(f"bv{sign}{op}", x, z), y)
        if op in ("reduceXor", "reduceXnor"):
            x, width = bus(a[1])
            parity = _fold("bvxor", [_slice(x, width, k, 1) for k in range(width)], "#b0")
            return _extend(_apply("bvnot", parity) if op == "reduceXnor" else parity, 1, y)
        if op in ("reduceAnd", "reduceOr", "reduceBool", "logicNot"):
            x, width = bus(a[1])
            if op == "reduceAnd":
                cond = _apply("=", x, _bv(-1, width))
            else:
                cond = _is_zero(x, width)
                if op != "logicNot":
                    cond = _not(cond)
            return _of_bool(cond, y)
        if op in ("logicAnd", "logicOr"):
            x, z = (_not(_is_zero(*bus(b))) for b in a[1:3])
            return _of_bool(_apply("and" if op == "logicAnd" else "or", x, z), y)
        if op in ("shl", "sshl", "shr", "sshr", "shift", "shiftx"):
            return self._shift(n)
        if op == "mux":
            x, z = (bus(b)[0] for b in a[:2])
            return _apply("ite", _one(*bus(a[2]), 0), z, x)
        if op == "bwmux":
            x, z, s = (bus(b)[0] for b in a)
            return _apply("bvor", _apply("bvand", x, _apply("bvnot", s)), _apply("bvand", z, s))
        if op == "pmux":
            x, (z, wz), (s, ws) = bus(a[1])[0], bus(a[2]), bus(a[3])
            zero = _bv(0, y)
            terms = [_apply("ite", _one(s, ws, k), _slice(z, wz, k * y, y), zero)
                     for k in range(ws)]
            return _apply("ite", _is_zero(s, ws), x, _fold("bvor", terms, zero))
        if op in ("bmux", "demux"):
            (x, wx), (s, ws) = bus(a[1]), bus(a[2])
            stride = y if op == "bmux" else wx
            # Keep all bits of the unsigned product: wraparound would select
            # a valid low slice for an out-of-range selector.
            width = max(wx, y, ws + (stride - 1).bit_length())
            offset = _apply("bvmul", _extend(s, ws, width), _bv(stride, width))
            shift = "bvlshr" if op == "bmux" else "bvshl"
            return _extend(_apply(shift, _extend(x, wx, width), offset), width, y)
        if op == "arst":
            pol, rst, rv, x = a
            selected = _apply("=", bus(rst)[0], _bv(int(pol), 1))
            return _apply("ite", selected, self.piece(rv), bus(x)[0])
        if op == "lut":
            x, width = bus(a[2])
            table = a[1]
            hits = []
            while table:
                low = table & -table
                bit = low.bit_length() - 1
                if bit.bit_length() > width:
                    break
                hits.append(_apply("=", x, _bv(bit, width)))
                table ^= low
            return _of_bool(_fold("or", hits, "false"), y)
        if op == "sop":
            _, width, depth, table, source = a
            x, wx = bus(source)
            products = []
            for row in range(depth):
                terms = []
                for bit in range(width):
                    req = (table >> (2 * (width * row + bit))) & 3
                    if req == 3:
                        terms.append("false")
                        break
                    if req:
                        terms.append(_apply("=", _slice(x, wx, bit, 1), _bv(req - 1, 1)))
                products.append(_fold("and", terms, "true"))
            return _of_bool(_fold("or", products, "false"), y)
        raise Unsupported(f"{n.origin or n.name}: cell `{op}` has no SMT CEC encoding")

    def _shift(self, n: Node) -> str:
        op, a, y = n.op, n.args, n.width
        signed = op != "shiftx" and a[0]
        amount_signed = (op == "shift" and a[1]) or (op == "shiftx" and a[0])
        offset = 3 if op == "shift" else 2
        (x, wx), (z, wz) = self.bus(a[offset]), self.bus(a[offset + 1])
        left = op in ("shl", "sshl")
        arithmetic = op == "sshr" and signed
        data_width = y if left else max(y, wx)
        width = max(data_width, wz)
        x = _extend(_extend(x, wx, data_width, signed), data_width, width, arithmetic)
        z_wide = _extend(z, wz, width)
        operation = "bvshl" if left else "bvashr" if arithmetic else "bvlshr"
        result = _apply(operation, x, z_wide)
        if amount_signed:
            magnitude = _extend(_apply("bvneg", z), wz, width)
            result = _apply("ite", _one(z, wz, wz - 1), _apply("bvshl", x, magnitude), result)
        return _extend(result, width, y)

    def _nodes(self, nodes: Iterable[Node]) -> list[str]:
        return [_define(self.ref(Ref("w", n.name)), n.width, self.node_expr(n))
                for n in nodes if Ref("w", n.name) not in self.bindings]

    def _next(self, v: StateVar) -> str:
        ref = Ref("w", v.next) if v.next is not None else Ref("s", v.name)
        return _define(self.next_state(v.name), v.width, self.ref(ref))

    def output(self, name: str) -> str:
        return _symbol(f"{self.prefix}out_{name}")

    def encode(self, *, declare_inputs: bool = True, declare_state: bool = True) -> list[str]:
        commands = []
        if declare_inputs:
            commands += [_declare(self.ref(Ref("i", sig.name)), sig.width) for sig in self.model.inputs]
        if declare_state:
            commands += [_declare(self.state(v.name), v.width) for v in self.model.states]
        commands += self._nodes(self.model.nodes)
        commands += [self._next(v) for v in self.model.states]
        commands += [_define(self.output(sig.name), sig.width, self.bus(bus)[0])
                     for sig, bus in self.model.outputs]
        return commands


def _roots(bus: Bus) -> set[Ref]:
    return {p.ref for p in bus if p.ref is not None}


def _refs(node: Node) -> set[Ref]:
    refs = set()
    for arg in node.args:
        if isinstance(arg, list):
            refs.update(_roots(arg))
        elif isinstance(arg, Piece) and arg.ref is not None:
            refs.add(arg.ref)
        elif isinstance(arg, Ref):
            refs.add(arg)
    return refs


def _cone(model: Model, roots: Iterable[Ref], stops: Iterable[Ref] = ()) -> set[Ref]:
    stopped = set(stops)
    stack = list(roots)
    seen: set[Ref] = set()
    while stack:
        ref = stack.pop()
        if ref not in seen:
            seen.add(ref)
            if ref.space == "w" and ref not in stopped:
                stack.extend(_refs(model.node(ref.name)))
    return seen


def _next_ref(state: StateVar) -> Ref:
    return Ref("w", state.next) if state.next is not None else Ref("s", state.name)


def _match_ref(match: FlopMatch) -> Ref:
    if match.net is not None:
        return Ref(*match.net[:2])
    return Ref("s", match.decoder[0] if match.decoder is not None else match.reg)


def _match_expr(encoder: ModelSmtEncoder, match: FlopMatch) -> str:
    ref = _match_ref(match)
    if match.decoder is not None and match.net is None:
        cond = _apply("=", encoder.ref(ref), _bv(match.decoder[1], encoder.widths[ref]))
        value = _of_bool(cond, 1)
    else:
        bit = match.net[2] if match.net is not None else match.bit
        value = encoder.piece(Piece(1, ref, bit))
    return _apply("bvnot", value) if match.inverted else value


@dataclass(frozen=True)
class _Obligation:
    key: str
    name: str
    rtl_bus: Bus | None = None
    gate_bus: Bus | None = None
    match: FlopMatch | None = None
    inverted: bool = False


class _Equivalence:
    def __init__(self, rtl: Model, gate: Model, matches: Iterable[FlopMatch]):
        self.rtl = ModelSmtEncoder(rtl, "r__")
        self.gate = ModelSmtEncoder(gate, "g__")
        self.matches = {m.field: m for m in matches}
        self.rstates = {v.name: v for v in rtl.states}
        self.gstates = {v.name: v for v in gate.states}
        if self.matches.keys() != self.gstates.keys() or any(v.width != 1 for v in gate.states):
            raise Unsupported("SMT CEC needs a one-bit RTL image for every gate state field")
        self.inputs: dict[str, int] = {}
        for sig in rtl.inputs + gate.inputs:
            if self.inputs.setdefault(sig.name, sig.width) != sig.width:
                raise Unsupported(f"SMT CEC input widths differ for {sig.name}")

        self.probe_roots = {_match_ref(m) for m in self.matches.values()}
        self.probe_cone = _cone(rtl, self.probe_roots)
        if any(ref.space == "i" for ref in self.probe_cone):
            raise Unsupported("SMT CEC requires input-free flop probes")
        self.probe_next = ModelSmtEncoder(rtl, "r__probe_next__")
        self.probe_next.bindings.update({Ref("s", v.name): self.rtl.next_state(v.name)
                                         for v in rtl.states})
        self.obligations: dict[str, _Obligation] = {}
        gate_outputs = {sig.name: (sig, bus) for sig, bus in gate.outputs}
        output_names = [sig.name for sig, _ in rtl.outputs]
        if gate_outputs.keys() != set(output_names):
            raise Unsupported("SMT CEC model outputs differ")
        output_paths = emit_lean.field_paths(output_names)
        for sig, bus in rtl.outputs:
            gsig, gbus = gate_outputs[sig.name]
            if gsig.width != sig.width:
                raise Unsupported(f"SMT CEC output widths differ for {sig.name}")
            path = output_paths[sig.name]
            key = f"out.{path}"
            self.obligations[key] = _Obligation(key, sig.name, bus, gbus)
        for m in self.matches.values():
            key = f"next.{m.path}"
            self.obligations[key] = _Obligation(key, m.field, match=m)

    def encode(self) -> list[str]:
        r, g = self.rtl, self.gate
        commands = [_declare(r.ref(Ref("i", name)), width) for name, width in self.inputs.items()]
        commands += r.encode(declare_inputs=False)
        commands += self.probe_next._nodes(n for n in r.model.nodes
                                            if Ref("w", n.name) in self.probe_cone)
        commands += [_define(g.state(m.field), 1, _match_expr(r, m)) for m in self.matches.values()]
        return commands + g.encode(declare_inputs=False, declare_state=False)

    def rtl_match_next_expr(self, match: FlopMatch) -> str:
        return _match_expr(self.probe_next, match)

    def gate_roots(self, obligation: _Obligation) -> set[Ref]:
        if obligation.match is None:
            return _roots(obligation.gate_bus)
        return {_next_ref(self.gstates[obligation.name])}

    def terms(self, obligation: _Obligation) -> tuple[str, str]:
        if obligation.match is None:
            return self.rtl.output(obligation.name), self.gate.output(obligation.name)
        return self.rtl_match_next_expr(obligation.match), self.gate.next_state(obligation.name)

    def rtl_cone_states(self, obligation: _Obligation) -> list[str]:
        rtl, gate = self.rtl.model, self.gate.model
        gate_refs = _cone(gate, self.gate_roots(obligation))
        roots = {_match_ref(self.matches[ref.name]) for ref in gate_refs if ref.space == "s"}
        if obligation.match is None:
            roots.update(_roots(obligation.rtl_bus))
        else:
            probe = _cone(rtl, [_match_ref(obligation.match)])
            roots.update(_next_ref(self.rstates[ref.name]) for ref in probe if ref.space == "s")
        refs = _cone(rtl, roots)
        return [v.name for v in rtl.states if Ref("s", v.name) in refs]


def encode_abs(rtl: Model, gate: Model, matches: Iterable[FlopMatch]) -> _Equivalence:
    """Build the paired SMT encoding and its current- and next-state flop map."""
    return _Equivalence(rtl, gate, matches)


def _prepare(candidates: Iterable) -> tuple[Callable[[Callable[[str], str]], str], ...]:
    callbacks = tuple(getattr(c, "smt", None) for c in candidates)
    if not all(callable(fn) for fn in callbacks):
        raise Unsupported("an invariant candidate has no SMT encoding")
    return callbacks


def _install(session: SmtSession, commands: Iterable[str],
             deadline: float | None = None) -> None:
    """Send `commands` in one write (one flush, not one per command)."""
    commands = list(commands)
    if deadline is None:
        if commands:
            session.send("\n".join(commands))
        return
    timeout = deadline - time.monotonic()
    if timeout <= 0:
        raise Unsupported("SMT solver timed out before install")
    token = session.arm(timeout)
    try:
        if commands:
            session.send("\n".join(commands))
    finally:
        session.disarm(token)
    if session.dead:
        session.close()
        raise Unsupported("SMT solver timed out during setup")


def _check(session: SmtSession, expr: str, deadline: float, query_timeout: float) -> str:
    timeout = min(query_timeout, deadline - time.monotonic())
    if session.dead or timeout <= 0:
        return "unknown"
    session.push()
    try:
        session.assert_expr(expr)
        return session.check_sat(timeout)
    finally:
        session.pop()


def smt_houdini(rtl: Model, cands, base=(), *, timeout: float = 600.0,
                query_timeout: float = 10.0) -> list:
    """Return candidates that hold at init and form a fixed point under step."""
    deadline = time.monotonic() + timeout
    cands = list(cands)
    enc = ModelSmtEncoder(rtl, "r__")
    alive = list(zip(cands, _prepare(cands)))
    base_exprs = [fn(enc.state) for fn in _prepare(base)]
    if not alive:
        return []
    initial = {v.name: _bv(v.init, v.width) for v in rtl.states}
    with SmtSession() as session:
        _install(session, enc.encode(), deadline=deadline)
        next_alive = []
        for c, fn in alive:
            res = _check(session, _not(fn(initial.__getitem__)), deadline, query_timeout)
            if session.dead or time.monotonic() >= deadline:
                raise Unsupported("SMT solver timed out during Houdini init check")
            if res == "unsat":
                next_alive.append((c, fn))
        alive = next_alive
        while alive:
            if session.dead or time.monotonic() >= deadline:
                raise Unsupported("SMT solver timed out during Houdini")
            session.push()
            for expr in base_exprs:
                session.assert_expr(expr)
            for _, fn in alive:
                session.assert_expr(fn(enc.state))
            keep = []
            for c, fn in alive:
                res = _check(session, _not(fn(enc.next_state)), deadline, query_timeout)
                if session.dead or time.monotonic() >= deadline:
                    raise Unsupported("SMT solver timed out during Houdini step check")
                if res == "unsat":
                    keep.append((c, fn))
            session.pop()
            if len(keep) == len(alive):
                return [c for c, _ in keep]
            alive = keep
    return []


def _different(lhs: str, rhs: str) -> str:
    return _not(_apply("=", lhs, rhs))


def smt_probe_obligations(rtl: Model, gate: Model, matches, base=(), *, timeout: float = 600.0,
                          query_timeout: float = 15.0
                          ) -> tuple[list[str], dict[str, set[int]], list[str], dict[str, list[int]]]:
    """Check output and transition equalities and collect relevant model values."""
    deadline = time.monotonic() + timeout
    eq = encode_abs(rtl, gate, matches)
    base_exprs = [fn(eq.rtl.state) for fn in _prepare(base)]
    obligations = [(ob, _different(*eq.terms(ob))) for ob in eq.obligations.values()]
    failing: list[str] = []
    cex: dict[str, set[int]] = defaultdict(set)
    report: list[str] = []
    needed: dict[str, list[int]] = {}
    if not obligations:
        return failing, {}, report, needed
    state_paths = emit_lean.field_paths(emit_lean.state_names(rtl))
    with SmtSession() as session:
        _install(session, eq.encode(), deadline=deadline)
        session.push()
        for expr in base_exprs:
            session.assert_expr(expr)
        for ob, differs in obligations:
            session.push()
            session.assert_expr(differs)
            remaining = min(query_timeout, deadline - time.monotonic())
            if session.dead or remaining <= 0:
                raise Unsupported("SMT solver timed out during equivalence probes")
            result = session.check_sat(remaining)
            if session.dead:
                raise Unsupported("SMT solver timed out during equivalence probes")
            if result != "unsat":
                failing.append(ob.key)
                report.append(f"{ob.key}: {result}")
            if result == "sat":
                regs = eq.rtl_cone_states(ob)
                remaining = min(query_timeout, deadline - time.monotonic())
                names = {eq.rtl.state(reg): reg for reg in regs}
                if remaining > 0:
                    for name, value in session.get_values(list(names), remaining).items():
                        path = state_paths[names[name]]
                        cex[path].add(value)
            session.pop()
        session.pop()
        if not failing and base_exprs:
            for ob, differs in obligations:
                if _check(session, differs, deadline, min(2.0, query_timeout)) == "unsat":
                    needed[ob.key] = []
    return failing, dict(cex), report, needed


def _abstract_target(eq: _Equivalence, obligation: _Obligation, cuts: Sequence, prefix: str,
                     whole_words: set[str]) -> tuple[list[str], str] | None:
    """Re-encode the target with the same slices generalized in the Lean goal."""
    rtl = ModelSmtEncoder(eq.rtl.model, prefix + "r__")
    gate = ModelSmtEncoder(eq.gate.model, prefix + "g__")
    next_probe = ModelSmtEncoder(eq.rtl.model, prefix + "probe__")
    rtl.bindings.update({Ref("s", name): eq.rtl.state(name) for name in eq.rstates})
    words: dict[Ref, dict[int, str]] = defaultdict(dict)
    commands = []
    for cp in cuts:
        rref, gref = Ref("w", cp.rtl_node), Ref("w", cp.gate_node)
        variable = words[rref].get(cp.rtl_bit)
        if variable is None:
            variable = _symbol(f"{prefix}cut_{cp.index}")
            words[rref][cp.rtl_bit] = variable
            commands.append(_declare(variable, 1))
        value = _apply("bvnot", variable) if cp.inverted else variable
        if gate.bindings.setdefault(gref, value) != value:
            return None

    for ref, bits in words.items():
        width = rtl.widths[ref]
        if width == 1 or ref.name in whole_words:
            rtl.bindings[ref] = _fold("concat", [bits[k] for k in reversed(range(width))], "")
        else:
            # Lean generalizes Cells.sliceF bit 1 word as a term. Other uses
            # of the word keep their old value, including wider slices.
            rtl.slices.update({(ref, bit, 1): var for bit, var in bits.items()})

    gate_refs = _cone(gate.model, eq.gate_roots(obligation), gate.bindings)
    current_matches = [m for m in eq.matches.values() if Ref("s", m.field) in gate_refs]
    rtl_roots = {_match_ref(m) for m in current_matches}
    if obligation.match is None:
        rtl_roots.update(_roots(obligation.rtl_bus))
        probe_refs: set[Ref] = set()
    else:
        probe_refs = _cone(rtl.model, [_match_ref(obligation.match)])
        rtl_roots.update(_next_ref(eq.rstates[ref.name]) for ref in probe_refs if ref.space == "s")
    rtl_refs = _cone(rtl.model, rtl_roots, rtl.bindings)
    commands += rtl._nodes(n for n in rtl.model.nodes if Ref("w", n.name) in rtl_refs)
    for m in current_matches:
        ref = Ref("s", m.field)
        commands.append(_define(gate.ref(ref), 1, _match_expr(rtl, m)))
    commands += gate._nodes(n for n in gate.model.nodes if Ref("w", n.name) in gate_refs)

    if obligation.match is None:
        lhs, rhs = rtl.bus(obligation.rtl_bus)[0], gate.bus(obligation.gate_bus)[0]
    else:
        for ref in probe_refs:
            if ref.space == "s":
                v = eq.rstates[ref.name]
                commands.append(rtl._next(v))
                next_probe.bindings[ref] = rtl.next_state(v.name)
        commands += next_probe._nodes(n for n in rtl.model.nodes if Ref("w", n.name) in probe_refs)
        lhs = _match_expr(next_probe, obligation.match)
        rhs = gate.ref(_next_ref(eq.gstates[obligation.name]))
    if obligation.inverted:
        lhs = _apply("bvnot", lhs)
    return commands, _different(lhs, rhs)


def smt_verify_cutpoints(rtl: Model, gate: Model, matches, candidates, base=(), *,
                         target_cones: Mapping[str, Sequence[int]] | None = None,
                         word_groups: Sequence[WordCutpointGroup] | None = None,
                         query_timeout: float = 2.0, total_timeout: float = 120.0
                         ) -> tuple[list, dict[str, list[int]]]:
    """Confirm cutpoint equalities and check which ones can abstract each target.

    Each asserted cutpoint is a consequence of the invariant and the concrete
    circuit, by induction over the prior successful checks. Target checks
    create fresh variables for the generalized terms, inside their own scope.
    By default, complete sets of bits are considered together as word cuts.
    Pass the emitted word groups explicitly to use the same groups as Lean.
    """
    deadline = time.monotonic() + total_timeout
    eq = encode_abs(rtl, gate, matches)
    base_exprs = [fn(eq.rtl.state) for fn in _prepare(base)]
    confirmed: dict[int, object] = {}
    safe: dict[str, list[int]] = {}
    candidates = list(candidates)
    if not candidates:
        return [], {key: [] for key in target_cones or {}}

    with SmtSession() as session:
        _install(session, eq.encode())
        for expr in base_exprs:
            session.assert_expr(expr)
        serial = 0

        def verify(obligation: _Obligation, indices: list[int], whole_words: set[str]) -> bool:
            nonlocal serial
            if session.dead or time.monotonic() >= deadline:
                return False
            serial += 1
            cuts = [confirmed[k] for k in indices]
            abstract = _abstract_target(eq, obligation, cuts, f"_abs_{serial}__", whole_words)
            if abstract is None:
                return False
            commands, differs = abstract
            session.push()
            try:
                _install(session, commands)
                session.assert_expr(differs)
                remaining = min(query_timeout, deadline - time.monotonic())
                return remaining > 0 and session.check_sat(remaining) == "unsat"
            finally:
                session.pop()

        def groups(indices: list[int]) -> dict[str, set[int]]:
            if word_groups is not None:
                indices_set = set(indices)
                return {g.rtl_node: set(g.bit_cutpoints) for g in word_groups
                        if indices_set.issuperset(g.bit_cutpoints)}
            by_word: dict[str, dict[int, int]] = defaultdict(dict)
            for k in indices:
                cp = confirmed[k]
                if cp.rtl_width > 1:
                    by_word[cp.rtl_node][cp.rtl_bit] = k
            return {name: set(bits.values()) for name, bits in by_word.items()
                    if len(bits) == eq.rtl.widths[Ref("w", name)]}

        def select(ob: _Obligation, choices: list[int], *, group_words: bool) -> list[int]:
            if not choices:
                return []
            grouped = groups(choices) if group_words else {}
            if verify(ob, choices, set(grouped)):
                return choices
            keep: set[int] = set()
            # Try complete words first: individual bits of a whole-word use
            # cannot replace that use.
            for indices in grouped.values():
                trial = [k for k in choices if k in keep or k in indices]
                if verify(ob, trial, set(groups(trial))):
                    keep.update(indices)
            for k in choices:
                if k not in keep:
                    trial = [index for index in choices if index in keep or index == k]
                    if verify(ob, trial, set(groups(trial)) if group_words else set()):
                        keep.add(k)
            return [k for k in choices if k in keep]

        by_gate: dict[Ref, int] = {}
        session.push()
        for cp in candidates:
            if session.dead or time.monotonic() >= deadline:
                break
            rref, gref = Ref("w", cp.rtl_node), Ref("w", cp.gate_node)
            if (eq.rtl.widths.get(rref) != cp.rtl_width or eq.gate.widths.get(gref) != 1
                    or not 0 <= cp.rtl_bit < cp.rtl_width):
                continue
            value = eq.rtl.piece(Piece(1, rref, cp.rtl_bit))
            if cp.inverted:
                value = _apply("bvnot", value)
            expr = _apply("=", eq.gate.ref(gref), value)
            if _check(session, _not(expr), deadline, query_timeout) == "unsat":
                if hasattr(cp, "deps"):
                    cone = _cone(gate, _refs(gate.node(gref.name)), by_gate)
                    deps = sorted(by_gate[ref] for ref in cone if ref in by_gate)
                    ob = _Obligation(f"cutpoint.{cp.index}", cp.gate_node,
                                     [Piece(1, rref, cp.rtl_bit)], [Piece(1, gref)],
                                     inverted=cp.inverted)
                    cp.deps = tuple(select(ob, deps, group_words=False))
                by_gate[gref] = cp.index
                confirmed[cp.index] = cp
                session.assert_expr(expr)
        # Abstracted targets must be proved with free cut terms and base alone.
        session.pop()

        for key, indices in (target_cones or {}).items():
            ob = eq.obligations.get(key)
            if ob is None:
                raise Unsupported(f"unknown SMT cutpoint target {key}")
            choices = list(dict.fromkeys(k for k in indices if k in confirmed))
            safe[key] = select(ob, choices, group_words=True)
    return list(confirmed.values()), safe
