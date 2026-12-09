"""Reuse Lean processes for elaboration, with a CLI fallback for source checks."""

from __future__ import annotations

import atexit
from collections.abc import Sequence
import json
import os
from pathlib import Path
from queue import Empty, SimpleQueue
import re
import subprocess
from tempfile import TemporaryFile
from threading import Condition, Lock, Thread
import time

from asiclib import tools

PRELOADED_IMPORTS = frozenset({
    "ASIClib", "ASIClib.Machine", "ASIClib.Protocol", "ASIClib.Refine",
    "ASIClib.Equiv", "ASIClib.Invariant", "ASIClib.Scenario", "ASIClib.Loop",
    "ASIClib.Expect", "ASIClib.Cells", "ASIClib.CellsBVAttr", "ASIClib.Audit",
    "ASIClib.Export", "Std.Tactic.BVDecide", "Init",
})

_COMMENT = re.compile(r"/-|-/|(?=--)")
_POOL_LIMIT = min(4, os.cpu_count() or 1)
_CONDITION = Condition()
# Extra `subprocess.Popen` creation flags for the Lean processes; the worker daemon sets
# CREATE_NO_WINDOW on Windows (it has no console, so each child would otherwise open one).
_popen_creationflags = 0


def _pool_limit() -> int:
    value = os.environ.get("ASICLIB_LEAN_WORKERS")
    if value is not None:
        try:
            limit = int(value.strip())
        except ValueError:
            return _POOL_LIMIT
        if limit >= 1:
            return limit
    return _POOL_LIMIT


def _executable(root: Path) -> Path:
    return root / ".lake" / "build" / "bin" / (
        "asiclib-worker.exe" if os.name == "nt" else "asiclib-worker")


def available(root: Path | None = None) -> bool:
    return (not os.environ.get("ASICLIB_NO_WORKER") and not tools.is_run_patched()
            and _executable(root or tools.lean_root()).is_file())


def split_imports(text: str, extra_covered: set[str] | frozenset[str] = frozenset()
                  ) -> tuple[str, list[str]]:
    """Extract header imports, keeping the body's original diagnostic line numbers."""
    lines = text.split("\n")
    covered = set(PRELOADED_IMPORTS | extra_covered)
    imports = []
    removed_lines: set[int] = set()
    comment_spans: list[tuple[int, int, int, int]] = []
    comment_start = (0, 0)
    depth = 0
    for index, line in enumerate(lines):
        parts = []
        start = 0
        for marker in _COMMENT.finditer(line):
            token = marker.group()
            if not depth:
                parts.append(line[start:marker.start()])
                if not token:  # Line comment; the zero-width match permits `--/` inside a block.
                    break
                if token == "-/":
                    parts.append(token)
            if token == "/-":
                if not depth:
                    parts.append(" ")
                    comment_start = (index, marker.start())
                depth += 1
            elif token == "-/" and depth:
                depth -= 1
                if not depth and comment_start[0] != index:
                    comment_spans.append((*comment_start, index, marker.end()))
            start = marker.end()
        else:
            if not depth:
                parts.append(line[start:])
        tokens = "".join(parts).split()
        if not tokens:
            continue
        if tokens[0] != "import" or len(tokens) == 1:
            break
        removed_lines.add(index)
        for module in tokens[1:]:
            if module not in covered:
                imports.append(module)
                covered.add(module)
    # If removing an import deletes a block-comment delimiter, remove the rest
    # of that comment too, keeping any code after its closing delimiter.
    for first, start, last, end in reversed(comment_spans):
        if first in removed_lines or last in removed_lines:
            lines[first] = lines[first][:start]
            lines[last] = lines[last][end:]
            for index in range(first + 1, last):
                lines[index] = ""
    for index in removed_lines:
        lines[index] = ""
    return "\n".join(lines), imports


class _Worker:
    def __init__(self, root: Path) -> None:
        self.root = root
        self.executable = _executable(root)
        self._lock = Lock()
        self._closed = False
        self._process: subprocess.Popen[str] | None = None
        self._jobs: SimpleQueue[dict | None] = SimpleQueue()
        self._results: SimpleQueue[dict | Exception] = SimpleQueue()
        self._thread = Thread(target=self._serve, daemon=True)
        self._thread.start()

    def _serve(self) -> None:
        try:
            lean_cmd, lean_path = tools.lean_env(self.root)
            env = tools._env()
            lean_bin = Path(lean_cmd[0]).parent
            env["PATH"] = os.pathsep.join((str(lean_bin), env.get("PATH", "")))
            if len(lean_cmd) == 1:
                env["LEAN_SYSROOT"] = str(lean_bin.parent)
                env["LEAN_PATH"] = lean_path
            else:
                build_lib = str(self.root / ".lake" / "build" / "lib" / "lean")
                env["LEAN_PATH"] = os.pathsep.join(filter(None, (build_lib, lean_path)))

            with TemporaryFile() as stderr:
                with self._lock:
                    if self._closed:
                        return
                    proc = self._process = subprocess.Popen(
                        [str(self.executable)], cwd=self.root, env=env, stdin=subprocess.PIPE,
                        stdout=subprocess.PIPE, stderr=stderr, text=True, encoding="utf-8",
                        errors="replace", **(
                            {"creationflags": _popen_creationflags} if _popen_creationflags else {}))
                with proc:
                    assert proc.stdin is not None and proc.stdout is not None

                    def read_response() -> dict:
                        line = proc.stdout.readline()
                        if not line:
                            stderr.seek(max(0, stderr.seek(0, os.SEEK_END) - 8192))
                            detail = stderr.read().decode("utf-8", errors="replace").strip()
                            raise OSError(f"{self.executable.name} closed stdout"
                                          + (f": {detail}" if detail else ""))
                        try:
                            response = json.loads(line)
                        except ValueError as exc:
                            raise OSError(f"Unexpected Lean worker output: {line.rstrip()}") from exc
                        if not isinstance(response, dict):
                            raise OSError(f"Invalid Lean worker response: {response!r}")
                        return response

                    try:
                        if read_response().get("ready") is not True:
                            raise OSError("Lean worker did not send its ready handshake")
                        while (job := self._jobs.get()) is not None:
                            proc.stdin.write(json.dumps(job, ensure_ascii=False) + "\n")
                            proc.stdin.flush()
                            response = read_response()
                            if not isinstance(response.get("ok"), bool):
                                raise OSError(f"Invalid Lean worker response: {response!r}")
                            self._results.put(response)
                    finally:
                        self.close()
        except Exception as exc:
            self._results.put(exc)

    def request(self, job: dict, deadline: float, timeout: float) -> dict:
        self._jobs.put(job)
        try:
            result = self._results.get(timeout=max(0.0, deadline - time.monotonic()))
        except Empty:
            raise subprocess.TimeoutExpired([str(self.executable)], timeout) from None
        if isinstance(result, Exception):
            raise result
        return result

    def is_alive(self) -> bool:
        with self._lock:
            return not self._closed and (
                self._process is None or self._process.poll() is None)

    def close(self) -> None:
        with self._lock:
            if self._closed:
                return
            self._closed = True
            if self._process is not None and self._process.poll() is None:
                self._process.kill()
            self._jobs.put(None)


class _Pool:
    def __init__(self) -> None:
        self.workers: set[_Worker] = set()
        self.idle: list[_Worker] = []


_pools: dict[Path, _Pool] = {}


def _via_daemon(root: Path, job: dict, timeout: float) -> dict | None:
    """The response from the opt-in persistent worker daemon (`asiclib worker start`), or
    None when it is not usable: absent, dead, wrong token, other build, any trouble. A job
    that timed out on the daemon raises `TimeoutExpired`, as in-process."""
    if os.environ.get("ASICLIB_NO_DAEMON"):
        return None
    try:
        from asiclib import worker_daemon
        return worker_daemon.request(root, job, timeout)
    except subprocess.TimeoutExpired:
        raise
    except Exception:  # the daemon is an optimisation, never a requirement
        return None


def _request(root: Path, job: dict, timeout: float) -> dict:
    response = _via_daemon(root, job, timeout)
    return response if response is not None else _request_local(root, job, timeout)


def _request_local(root: Path, job: dict, timeout: float) -> dict:
    """Run `job` on this process's own worker pool."""
    deadline = time.monotonic() + timeout
    with _CONDITION:
        pool = _pools.get(root)
        if pool is None:
            pool = _pools[root] = _Pool()
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise subprocess.TimeoutExpired([str(_executable(root))], timeout)
            if _pools.get(root) is not pool:
                raise OSError("Lean worker pool was shut down")
            while pool.idle:
                worker = pool.idle.pop()
                if worker.is_alive():
                    break
                worker.close()
                pool.workers.remove(worker)
            else:
                if len(pool.workers) >= _pool_limit():
                    _CONDITION.wait(remaining)
                    continue
                worker = _Worker(root)
                pool.workers.add(worker)
            break

    reusable = False
    try:
        result = worker.request(job, deadline, timeout)
        reusable = True
        return result
    finally:
        with _CONDITION:
            if reusable and _pools.get(root) is pool and worker.is_alive():
                pool.idle.append(worker)
            else:
                worker.close()
                pool.workers.discard(worker)
            _CONDITION.notify_all()


def shutdown_all() -> None:
    """Stop all workers and clear the pools."""
    with _CONDITION:
        for pool in _pools.values():
            for worker in pool.workers:
                worker.close()
        _pools.clear()
        _CONDITION.notify_all()


atexit.register(shutdown_all)


def _output_path(path: Path | None) -> str | None:
    if path is None:
        return None
    path = path.resolve()
    path.parent.mkdir(parents=True, exist_ok=True)
    return str(path)


def check(source_path: Path, source_text: str, *, module_name: str | None = None,
          warning_as_error: bool = False, olean_out: Path | None = None,
          extra_search_paths: Sequence[Path] = (), timeout: float = 3600.0,
          root: Path | None = None, raise_on_timeout: bool = True) -> tuple[bool, str]:
    root = (root or tools.lean_root()).resolve()
    source_path = source_path.resolve()
    output_path = _output_path(olean_out)
    search_paths = [path.resolve() for path in extra_search_paths]
    try:
        source, imports = split_imports(source_text)
        if available(root) and not imports:
            response = _request(root, {
                "op": "check", "file": str(source_path), "source": source,
                "module_name": module_name or source_path.stem,
                "warning_as_error": warning_as_error, "olean_out": output_path,
                "extra_imports": [], "extra_search_paths": list(map(str, search_paths)),
            }, timeout)
            return response["ok"], response.get("output", "")

        if not source_path.is_file() or source_path.read_text(encoding="utf-8") != source_text:
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_text(source_text, encoding="utf-8")
        command, lean_path = tools.lean_env(root)
        if output_path is not None or search_paths:
            source_root = next((path for path in search_paths if source_path.is_relative_to(path)),
                               source_path.parent)
            command += ["-R", source_root]
        if warning_as_error:
            command.append("-DwarningAsError=true")
        if output_path is not None:
            command += ["-o", output_path]
        env = {"LEAN_PATH": os.pathsep.join(filter(None, [*map(str, search_paths), lean_path]))}
        result = tools.run([*command, source_path], root, timeout=timeout, env_overrides=env)
        return result.returncode == 0, result.stdout
    except subprocess.TimeoutExpired as exc:
        if raise_on_timeout:
            raise
        return False, tools.timeout_log(exc)


def check_chain(steps: Sequence[dict], *, timeout: float = 3600.0,
                root: Path | None = None) -> tuple[bool, int, list[str]] | None:
    if not available(root):
        return None
    root = (root or tools.lean_root()).resolve()
    covered: set[str] = set()
    prepared = []
    extra_imports = []
    for step in steps:
        source, imports = split_imports(step["source"], covered)
        extra_imports.extend(imports)
        covered.update(imports)
        output = step.get("olean_out")
        prepared.append({**step, "source": source,
                         "olean_out": _output_path(Path(output)) if output else None})
        covered.add(step["module_name"])
    if extra_imports:
        return None
    response = _request(root, {"op": "check_chain", "steps": prepared,
                               "extra_imports": []}, timeout)
    if "outputs" not in response:
        return False, 0, [response.get("output", "Lean worker returned no chain outputs")]
    return response["ok"], response["failed_step"], response["outputs"]


def check_fanout(base: dict, children: Sequence[dict], *, timeout: float = 3600.0,
                 root: Path | None = None) -> tuple[bool, str, list[tuple[bool, str]]] | None:
    """Elaborate `base` in-memory and evaluate each independent `child` against it."""
    if not available(root):
        return None
    root = (root or tools.lean_root()).resolve()
    base_src, base_imports = split_imports(base["source"])
    if base_imports:
        return None
    base_covered = {base["module_name"]}
    prepared_children = []
    for child in children:
        src, imports = split_imports(child["source"], base_covered)
        if imports:
            return None
        out = child.get("olean_out")
        prepared_children.append({
            **child,
            "source": src,
            "olean_out": _output_path(Path(out)) if out else None,
        })
    base_out = base.get("olean_out")
    prepared_base = {
        **base,
        "source": base_src,
        "olean_out": _output_path(Path(base_out)) if base_out else None,
    }
    response = _request(root, {
        "op": "check_fanout",
        "base": prepared_base,
        "children": prepared_children,
    }, timeout)
    if "results" not in response:
        return False, response.get("output", "Lean worker returned no fanout results"), []
    return (
        bool(response.get("base_ok", False)),
        response.get("base_output", ""),
        [(bool(r.get("ok", False)), r.get("output", "")) for r in response["results"]],
    )


def eval_str(source_path: Path, source_text: str, fn_name: str, input_text: str, *,
             module_name: str = "ASIClibDiffTest", timeout: float = 900.0,
             root: Path | None = None) -> tuple[bool, str, str] | None:
    if not available(root):
        return None
    root = (root or tools.lean_root()).resolve()
    source, imports = split_imports(source_text)
    if imports:
        return None
    response = _request(root, {
        "op": "eval_str", "file": str(source_path.resolve()), "source": source,
        "module_name": module_name, "fn_name": fn_name, "input": input_text,
        "extra_imports": [],
    }, timeout)
    return response["ok"], response.get("result", ""), response.get("output", "")
