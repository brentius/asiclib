"""An opt-in persistent Lean worker daemon (`asiclib worker start|stop|status`).

`lean_worker` keeps a warm `asiclib-worker` pool, but only inside one Python
process, so every CLI invocation pays the cold start (loading the ASIClib
`.olean` files). The daemon hosts that same pool in a detached background
process and serves the *same job dicts* over localhost TCP:

* it binds `127.0.0.1` on an ephemeral port and demands a random token (compared
  in constant time) on every request; a request is one JSON line each way;
* a per-root state file (pid, port, token, root, toolchain, build fingerprint)
  under `$ASICLIB_STATE_DIR` or `~/.asiclib` (mode 0600 where the OS has modes)
  tells clients where it is;
* clients (`lean_worker._request`) use it only when the state file exists, the
  process is alive, the token is accepted and the build fingerprint equals the
  current repo's; anything else falls back silently to the in-process pool, so
  the daemon is never required for correctness. `ASICLIB_NO_DAEMON=1` opts out.

The fingerprint is a SHA-256 over `lean-toolchain`, the worker executable and
every `.olean` and shared library under `.lake/build/lib`: whatever `lake build`
changes. A running daemon whose fingerprint no longer matches is simply ignored
(and replaced by `worker start`), because its workers hold the old files.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import socket
import socketserver
import subprocess
import sys
from threading import Event, Lock, Thread
import time

from asiclib import lean_worker
from asiclib.errors import ASIClibError

DEFAULT_IDLE_TIMEOUT = 1800.0
_MAX_LINE = 256 * 1024 * 1024  # one request or response line (Lean sources can be large)
_SLACK = 15.0  # seconds the client waits beyond a job's own timeout for the daemon to answer
_FP_TTL = 5.0
_PROTOCOL = 1


# ---------------------------------------------------------------------------
# State file and fingerprint


def state_dir() -> Path:
    override = os.environ.get("ASICLIB_STATE_DIR")
    return Path(override).expanduser() if override else Path.home() / ".asiclib"


def _key(root: Path) -> str:
    return hashlib.sha256(str(root).encode("utf-8", "replace")).hexdigest()[:12]


def state_path(root: Path) -> Path:
    return state_dir() / f"worker-{_key(root)}.json"


def log_path(root: Path) -> Path:
    return state_dir() / f"worker-{_key(root)}.log"


def read_state(root: Path) -> dict | None:
    try:
        state = json.loads(state_path(root).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    required = {"pid": int, "port": int, "token": str, "fingerprint": str, "root": str}
    if not isinstance(state, dict) or any(not isinstance(state.get(k), t) for k, t in required.items()):
        return None
    return state


def _write_state(root: Path, state: dict) -> None:
    path = state_path(root)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + f".{os.getpid()}.tmp")
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as handle:
        handle.write(json.dumps(state, indent=2) + "\n")
    try:
        os.chmod(tmp, 0o600)
    except OSError:
        pass
    os.replace(tmp, path)


def _remove_state(root: Path, token: str | None = None) -> None:
    """Delete the state file, but only if it still describes `token` (when given)."""
    if token is not None:
        state = read_state(root)
        if state is not None and state["token"] != token:
            return
    try:
        state_path(root).unlink()
    except OSError:
        pass


def _hash_file(h, path: Path) -> None:
    try:
        with open(path, "rb") as handle:
            while chunk := handle.read(1 << 20):
                h.update(chunk)
    except OSError:
        h.update(b"<unreadable>")


def fingerprint(root: Path) -> str:
    """Hash of everything a rebuilt Lean library changes for the worker."""
    root = Path(root)
    h = hashlib.sha256(b"asiclib-worker-fingerprint-1\0")
    try:
        h.update((root / "lean-toolchain").read_bytes())
    except OSError:
        h.update(b"<no toolchain>")
    exe = lean_worker._executable(root)
    h.update(b"\0exe\0")
    _hash_file(h, exe)
    lib = root / ".lake" / "build" / "lib"
    for dirpath, dirnames, filenames in os.walk(lib):
        dirnames.sort()
        for name in sorted(filenames):
            if name.endswith((".olean", ".dll", ".so", ".dylib")):
                path = Path(dirpath) / name
                h.update(b"\0" + path.relative_to(lib).as_posix().encode() + b"\0")
                _hash_file(h, path)
    return h.hexdigest()


_fp_cache: dict[Path, tuple[float, str]] = {}


def current_fingerprint(root: Path) -> str:
    """`fingerprint`, cached for a few seconds inside a client process."""
    now = time.monotonic()
    cached = _fp_cache.get(root)
    if cached is not None and now - cached[0] < _FP_TTL:
        return cached[1]
    value = fingerprint(root)
    _fp_cache[root] = (now, value)
    return value


def pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    if os.name == "nt":
        import ctypes
        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel.OpenProcess.restype = ctypes.c_void_p
        handle = kernel.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not handle:
            return ctypes.get_last_error() == 5  # access denied: it exists
        code = ctypes.c_ulong()
        ok = kernel.GetExitCodeProcess(ctypes.c_void_p(handle), ctypes.byref(code))
        kernel.CloseHandle(ctypes.c_void_p(handle))
        return bool(ok) and code.value == 259  # STILL_ACTIVE
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    # An exited daemon this process started stays a zombie (and `kill(pid, 0)`
    # succeeds on it) until reaped: reap it if it is our child...
    try:
        reaped, _ = os.waitpid(pid, os.WNOHANG)
        if reaped == pid:
            return False
    except ChildProcessError:
        pass  # not our child
    except OSError:
        pass
    # ...and treat any other zombie as gone.
    try:
        with open(f"/proc/{pid}/stat", encoding="ascii", errors="replace") as stat:
            state = stat.read().rsplit(")", 1)[1].split()[0]
        return state not in ("Z", "X")
    except (OSError, IndexError):
        return True


# ---------------------------------------------------------------------------
# Wire format: one JSON line each way


def _exchange(port: int, message: dict, *, connect_timeout: float = 5.0,
              read_timeout: float | None = 30.0) -> dict:
    """Send one request line, return the parsed response line. `OSError` for
    connection trouble, `TimeoutError` when no response arrives in `read_timeout`."""
    sock = socket.create_connection(("127.0.0.1", port), timeout=connect_timeout)
    with sock:
        sock.settimeout(read_timeout)
        sock.sendall((json.dumps(message, ensure_ascii=False) + "\n").encode("utf-8"))
        chunks = []
        size = 0
        while True:
            chunk = sock.recv(1 << 20)
            if not chunk:
                raise ConnectionError("daemon closed the connection without a response")
            chunks.append(chunk)
            size += len(chunk)
            if b"\n" in chunk:
                break
            if size > _MAX_LINE:
                raise ConnectionError("daemon response too large")
    response = json.loads(b"".join(chunks).decode("utf-8"))
    if not isinstance(response, dict):
        raise ConnectionError("malformed daemon response")
    return response


def ping(state: dict, timeout: float = 5.0) -> dict | None:
    """The daemon's status dict if it is alive and accepts the state's token."""
    try:
        response = _exchange(state["port"], {"v": _PROTOCOL, "token": state["token"], "op": "ping"},
                             connect_timeout=timeout, read_timeout=timeout)
    except (OSError, ValueError):
        return None
    return response if response.get("ok") is True else None


# ---------------------------------------------------------------------------
# Client side


# State signatures (token, port) whose token the daemon rejected: do not retry them.
_rejected: set[tuple[str, int]] = set()


def _usable_state(root: Path) -> dict | None:
    state = read_state(root)
    if state is None:
        return None
    if not pid_alive(state["pid"]):
        _remove_state(root, state["token"])  # stale file of a dead daemon
        return None
    if (state["token"], state["port"]) in _rejected or state["root"] != str(root):
        return None
    if state["fingerprint"] != current_fingerprint(root):
        return None
    return state


def request(root: Path, job: dict, timeout: float) -> dict | None:
    """Run `job` on the daemon and return the worker's response dict, or None
    when the daemon is not usable (the caller then runs it in-process).
    Raises `subprocess.TimeoutExpired` when the job itself timed out."""
    if os.environ.get("ASICLIB_NO_DAEMON"):
        return None
    state = _usable_state(root)
    if state is None:
        return None
    message = {"v": _PROTOCOL, "token": state["token"], "op": "request", "root": str(root),
               "fingerprint": state["fingerprint"], "job": job, "timeout": timeout}
    try:
        response = _exchange(state["port"], message, read_timeout=timeout + _SLACK)
    except TimeoutError:
        raise subprocess.TimeoutExpired([str(lean_worker._executable(root))], timeout) from None
    except socket.timeout:  # pre-3.10 alias, kept harmless
        raise subprocess.TimeoutExpired([str(lean_worker._executable(root))], timeout) from None
    except (OSError, ValueError):
        # Refused or reset: a dead daemon. Drop its state file when the process is gone.
        if not pid_alive(state["pid"]):
            _remove_state(root, state["token"])
        return None
    error = response.get("error")
    if isinstance(error, dict):
        kind = error.get("type")
        if kind == "timeout":
            raise subprocess.TimeoutExpired([str(lean_worker._executable(root))], timeout)
        if kind == "auth":
            _rejected.add((state["token"], state["port"]))
        return None  # fingerprint/root mismatch, worker trouble, daemon bug: run it ourselves
    result = response.get("response")
    return result if isinstance(result, dict) else None


# ---------------------------------------------------------------------------
# Server side


class _Context:
    def __init__(self, root: Path, token: str, fp: str, idle_timeout: float) -> None:
        self.root = root
        self.token = token
        self.fingerprint = fp
        self.idle_timeout = idle_timeout
        self.started = time.time()
        self.lock = Lock()
        self.active = 0
        self.served = 0
        self.last_activity = time.monotonic()
        self.warm = Event()
        self.server: socketserver.BaseServer | None = None

    def touch(self, delta: int = 0) -> None:
        with self.lock:
            self.active += delta
            self.last_activity = time.monotonic()

    def info(self) -> dict:
        pool = lean_worker._pools.get(self.root)
        with self.lock:
            idle = time.monotonic() - self.last_activity if not self.active else 0.0
            return {"ok": True, "pid": os.getpid(), "root": str(self.root),
                    "fingerprint": self.fingerprint, "started": self.started,
                    "uptime": time.time() - self.started, "active": self.active, "served": self.served,
                    "idle_seconds": idle, "idle_timeout": self.idle_timeout,
                    "workers": len(pool.workers) if pool else 0,
                    "idle_workers": len(pool.idle) if pool else 0,
                    "worker_limit": lean_worker._pool_limit(), "warm": self.warm.is_set()}


class _Server(socketserver.ThreadingTCPServer):
    daemon_threads = True
    allow_reuse_address = False
    request_queue_size = 64
    ctx: _Context


class _Handler(socketserver.StreamRequestHandler):
    server: _Server

    def _reply(self, payload: dict) -> None:
        try:
            self.wfile.write((json.dumps(payload, ensure_ascii=False) + "\n").encode("utf-8"))
            self.wfile.flush()
        except OSError:
            pass  # the client went away

    def handle(self) -> None:
        ctx = self.server.ctx
        self.request.settimeout(60.0)  # reading the request line
        try:
            line = self.rfile.readline(_MAX_LINE + 1)
            if len(line) > _MAX_LINE:
                return self._reply({"error": {"type": "protocol", "message": "request too large"}})
            req = json.loads(line.decode("utf-8"))
        except (OSError, ValueError):
            return
        if not isinstance(req, dict) or not hmac.compare_digest(
                str(req.get("token", "")).encode(), ctx.token.encode()):
            return self._reply({"error": {"type": "auth", "message": "bad token"}})
        self.request.settimeout(None)
        op = req.get("op")
        if op == "ping":
            return self._reply(ctx.info())
        if op == "shutdown":
            self._reply({"ok": True})
            Thread(target=lambda: ctx.server and ctx.server.shutdown(), daemon=True).start()
            return
        if op != "request":
            return self._reply({"error": {"type": "protocol", "message": f"unknown op {op!r}"}})
        if req.get("fingerprint") != ctx.fingerprint:
            return self._reply({"error": {"type": "fingerprint", "message": "build fingerprint mismatch"}})
        if req.get("root") != str(ctx.root):
            return self._reply({"error": {"type": "root", "message": "different Lean root"}})
        job, timeout = req.get("job"), req.get("timeout")
        if not isinstance(job, dict) or not isinstance(timeout, (int, float)) or timeout <= 0:
            return self._reply({"error": {"type": "protocol", "message": "malformed request"}})
        ctx.touch(+1)
        try:
            result = lean_worker._request_local(ctx.root, job, float(timeout))
        except subprocess.TimeoutExpired:
            return self._reply({"error": {"type": "timeout", "message": f"timed out after {timeout:g} s"}})
        except OSError as exc:
            return self._reply({"error": {"type": "os", "message": str(exc)}})
        except Exception as exc:  # a daemon bug: the client retries in-process
            return self._reply({"error": {"type": "internal", "message": f"{type(exc).__name__}: {exc}"}})
        finally:
            with ctx.lock:
                ctx.served += 1
            ctx.touch(-1)
        self._reply({"response": result})


def serve(root: Path, *, workers: int | None, idle_timeout: float, nonce: str = "",
          prewarm: int | None = None) -> None:
    """Run the daemon in this process until shutdown or idle timeout."""
    os.environ["ASICLIB_NO_DAEMON"] = "1"  # never recurse into ourselves
    if workers:
        os.environ["ASICLIB_LEAN_WORKERS"] = str(workers)
    if os.name == "nt":
        lean_worker._popen_creationflags = 0x08000000  # CREATE_NO_WINDOW: no console flashes
    root = Path(root).resolve()
    ctx = _Context(root, secrets.token_hex(32), fingerprint(root), idle_timeout)
    server = _Server(("127.0.0.1", 0), _Handler)
    server.ctx = ctx
    ctx.server = server
    state = {"v": _PROTOCOL, "pid": os.getpid(), "port": server.server_address[1], "token": ctx.token,
             "root": str(root), "toolchain": _toolchain(root), "fingerprint": ctx.fingerprint,
             "started": ctx.started, "workers": lean_worker._pool_limit(),
             "idle_timeout": idle_timeout, "nonce": nonce}
    _write_state(root, state)

    def warm() -> None:
        count = prewarm if prewarm is not None else min(2, lean_worker._pool_limit())
        threads = [Thread(target=_ping_worker, args=(root,), daemon=True) for _ in range(count)]
        ctx.touch(+1)  # warming is activity: the idle clock starts afterwards
        try:
            for thread in threads:
                thread.start()
            for thread in threads:
                thread.join()
        finally:
            ctx.touch(-1)
            ctx.warm.set()

    def watchdog() -> None:
        if idle_timeout <= 0:
            return
        interval = max(0.05, min(5.0, idle_timeout / 4))
        while True:
            time.sleep(interval)
            with ctx.lock:
                expired = not ctx.active and time.monotonic() - ctx.last_activity >= idle_timeout
            if expired:
                server.shutdown()
                return

    Thread(target=warm, daemon=True).start()
    Thread(target=watchdog, daemon=True).start()
    try:
        server.serve_forever(poll_interval=0.2)
    finally:
        _remove_state(root, ctx.token)
        server.server_close()
        lean_worker.shutdown_all()


def _ping_worker(root: Path) -> None:
    try:
        lean_worker._request_local(root, {"op": "ping"}, 600.0)
    except Exception:
        pass  # a failed warm-up only means a cold first request


def _toolchain(root: Path) -> str:
    try:
        return (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError:
        return ""


# ---------------------------------------------------------------------------
# Control: start / stop / status


def status(root: Path | None = None) -> dict:
    """What is known about the daemon for `root`: `running`, `stale`, `current`, details."""
    from asiclib import tools
    root = (root or tools.lean_root()).resolve()
    out: dict = {"running": False, "root": str(root), "state_file": str(state_path(root))}
    state = read_state(root)
    if state is None:
        return out
    info = ping(state) if pid_alive(state["pid"]) else None
    if info is None:
        out["stale"] = True
        return out
    out.update(info)
    out.update(running=True, port=state["port"], toolchain=state.get("toolchain", ""),
               current=state["fingerprint"] == fingerprint(root))
    return out


def start(root: Path | None = None, *, workers: int | None = None,
          idle_timeout: float = DEFAULT_IDLE_TIMEOUT, wait: float = 120.0) -> tuple[dict, bool]:
    """Start the daemon (or find the current one running). Returns (status, started_now)."""
    from asiclib import tools
    root = (root or tools.lean_root()).resolve()
    if not lean_worker.available(root):
        raise ASIClibError(
            f"no Lean worker to keep warm: {lean_worker._executable(root)} is missing "
            "(run `lake build`), or ASICLIB_NO_WORKER is set")
    current = status(root)
    if current["running"] and current["current"]:
        return current, False
    if current["running"] or current.get("stale"):
        stop(root)
    state_dir().mkdir(parents=True, exist_ok=True)
    nonce = secrets.token_hex(8)
    command = [sys.executable, "-m", "asiclib.worker_daemon", "serve", "--root", str(root),
               "--idle-timeout", str(idle_timeout), "--nonce", nonce]
    if workers:
        command += ["--workers", str(workers)]
    env = dict(os.environ)
    package_parent = str(Path(__file__).resolve().parent.parent)
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [package_parent, env.get("PYTHONPATH", "")]))
    env["PYTHONUNBUFFERED"] = "1"
    kwargs: dict = {}
    if os.name == "nt":
        kwargs["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP | subprocess.DETACHED_PROCESS
    else:
        kwargs["start_new_session"] = True
    log = log_path(root)
    with open(log, "ab") as logfile:
        proc = subprocess.Popen(command, cwd=str(root), env=env, stdin=subprocess.DEVNULL,
                                stdout=logfile, stderr=logfile, close_fds=True, **kwargs)
    deadline = time.monotonic() + wait
    ready = False
    while time.monotonic() < deadline:
        state = read_state(root)
        if state is not None and state.get("nonce") == nonce:
            info = ping(state)
            if info is not None:
                ready = True
                if info["warm"]:
                    break
        elif proc.poll() is not None:
            break
        time.sleep(0.1)
    if not ready:
        tail = ""
        try:
            tail = log.read_text(encoding="utf-8", errors="replace")[-2000:].strip()
        except OSError:
            pass
        raise ASIClibError("the worker daemon did not start" + (f":\n{tail}" if tail else ""))
    return status(root), True


def stop(root: Path | None = None, *, wait: float = 20.0) -> bool:
    """Stop the daemon for `root` and remove its state file. False if none was running."""
    from asiclib import tools
    root = (root or tools.lean_root()).resolve()
    state = read_state(root)
    if state is None:
        return False
    pid = state["pid"]
    alive = pid_alive(pid)
    if alive:
        try:
            _exchange(state["port"], {"v": _PROTOCOL, "token": state["token"], "op": "shutdown"},
                      connect_timeout=5.0, read_timeout=5.0)
        except (OSError, ValueError):
            pass
        deadline = time.monotonic() + wait
        while time.monotonic() < deadline and pid_alive(pid) and ping(state, 1.0) is not None:
            time.sleep(0.1)
        if pid_alive(pid) and ping(state, 1.0) is not None:
            _terminate(pid)  # unresponsive: its Lean workers see EOF on their pipes and exit
        # It stops answering before it finishes shutting its pool down: wait for
        # the process itself, so "stopped" means gone.
        while time.monotonic() < deadline and pid_alive(pid):
            time.sleep(0.05)
        if pid_alive(pid):
            _terminate(pid)
            killed = time.monotonic() + 5.0
            while time.monotonic() < killed and pid_alive(pid):
                time.sleep(0.05)
    _remove_state(root, state["token"])
    return alive


def _terminate(pid: int) -> None:
    try:
        if os.name == "nt":
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(pid)], capture_output=True, timeout=30)
        else:
            import signal
            os.kill(pid, signal.SIGTERM)
    except (OSError, subprocess.SubprocessError):
        pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="python -m asiclib.worker_daemon")
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("serve")
    p.add_argument("--root", required=True)
    p.add_argument("--workers", type=int)
    p.add_argument("--idle-timeout", type=float, default=DEFAULT_IDLE_TIMEOUT)
    p.add_argument("--nonce", default="")
    p.add_argument("--prewarm", type=int)
    args = parser.parse_args(argv)
    serve(Path(args.root), workers=args.workers, idle_timeout=args.idle_timeout, nonce=args.nonce,
          prewarm=args.prewarm)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
