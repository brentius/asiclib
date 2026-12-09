"""The opt-in persistent Lean worker daemon: lifecycle, identical results, fallbacks."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import subprocess
import sys
from threading import Thread
import time

import pytest

from asiclib import lean_worker, tools, worker_daemon

ROOT = None
try:
    ROOT = tools.lean_root().resolve()
except Exception:  # no Lean project: the Lean-backed tests skip
    pass

needs_lean = pytest.mark.skipif(
    ROOT is None or tools.find("lake") is None or not lean_worker.available(ROOT),
    reason="needs a built asiclib-worker (lake build)")

GOOD = "import ASIClib\n\ntheorem t : (3 : Nat) + 4 = 7 := by decide\n#eval 1 + 1\n"
BAD = "import ASIClib\n\ntheorem t : (3 : Nat) + 4 = 8 := by decide\n"


@pytest.fixture(scope="module")
def state_env(tmp_path_factory):
    """A private state dir, with the conftest's opt-out removed for this module."""
    mp = pytest.MonkeyPatch()
    mp.setenv("ASICLIB_STATE_DIR", str(tmp_path_factory.mktemp("asiclib-state")))
    mp.delenv("ASICLIB_NO_DAEMON", raising=False)
    yield
    if ROOT is not None:
        try:
            worker_daemon.stop(ROOT)
        except Exception:
            pass
    lean_worker.shutdown_all()
    mp.undo()


@pytest.fixture
def clean(state_env):
    worker_daemon._rejected.clear()
    worker_daemon._fp_cache.clear()
    yield
    worker_daemon._rejected.clear()
    worker_daemon._fp_cache.clear()
    lean_worker.shutdown_all()


@pytest.fixture
def daemon(state_env):
    """A running current daemon (other tests in this module may have stopped the previous one)."""
    info, _ = worker_daemon.start(ROOT, workers=2, idle_timeout=600)
    assert info["running"] and info["current"]
    return info


@contextmanager
def edited_state(**changes):
    """Temporarily rewrite fields of the daemon's state file."""
    path = worker_daemon.state_path(ROOT)
    original = path.read_text(encoding="utf-8")
    path.write_text(json.dumps({**json.loads(original), **changes}), encoding="utf-8")
    worker_daemon._rejected.clear()
    try:
        yield
    finally:
        path.write_text(original, encoding="utf-8")
        worker_daemon._rejected.clear()


def served() -> int:
    return worker_daemon.status(ROOT)["served"]


def check(tmp_path, text=GOOD, **kwargs):
    return lean_worker.check(tmp_path / "T.lean", text, module_name="T", timeout=300, root=ROOT, **kwargs)


# ---------------------------------------------------------------------------
# Tool-free


def test_fingerprint_tracks_build_outputs(tmp_path):
    root = tmp_path / "proj"
    lib = root / ".lake" / "build" / "lib" / "lean"
    lib.mkdir(parents=True)
    exe = lean_worker._executable(root)
    exe.parent.mkdir(parents=True)
    (root / "lean-toolchain").write_text("leanprover/lean4:v1\n")
    exe.write_bytes(b"worker v1")
    (lib / "A.olean").write_bytes(b"a1")
    first = worker_daemon.fingerprint(root)
    assert first == worker_daemon.fingerprint(root)
    (lib / "A.ilean").write_bytes(b"ignored")  # not loaded by the worker
    (lib / "A.trace").write_bytes(b"ignored")
    assert worker_daemon.fingerprint(root) == first
    (lib / "A.olean").write_bytes(b"a2")
    second = worker_daemon.fingerprint(root)
    assert second != first
    exe.write_bytes(b"worker v2")
    third = worker_daemon.fingerprint(root)
    assert third not in (first, second)
    (root / "lean-toolchain").write_text("leanprover/lean4:v2\n")
    assert worker_daemon.fingerprint(root) not in (first, second, third)


def test_state_dir_and_files_are_per_root(tmp_path, monkeypatch):
    monkeypatch.setenv("ASICLIB_STATE_DIR", str(tmp_path))
    a, b = tmp_path / "a", tmp_path / "b"
    assert worker_daemon.state_path(a) != worker_daemon.state_path(b)
    assert worker_daemon.state_path(a).parent == tmp_path
    assert worker_daemon.read_state(a) is None


def test_no_daemon_env_and_missing_state_mean_in_process(tmp_path, monkeypatch):
    monkeypatch.setenv("ASICLIB_STATE_DIR", str(tmp_path))
    monkeypatch.delenv("ASICLIB_NO_DAEMON", raising=False)
    assert worker_daemon.request(tmp_path / "root", {"op": "ping"}, 5) is None
    monkeypatch.setenv("ASICLIB_NO_DAEMON", "1")
    assert lean_worker._via_daemon(tmp_path / "root", {"op": "ping"}, 5) is None


def test_stale_state_file_of_a_dead_process_is_removed(tmp_path, monkeypatch):
    monkeypatch.setenv("ASICLIB_STATE_DIR", str(tmp_path))
    monkeypatch.delenv("ASICLIB_NO_DAEMON", raising=False)
    root = tmp_path / "root"
    dead = subprocess.Popen([sys.executable, "-c", "pass"])
    dead.wait()
    state = {"pid": dead.pid, "port": 1, "token": "t", "fingerprint": "f", "root": str(root)}
    worker_daemon.state_path(root).write_text(json.dumps(state), encoding="utf-8")
    assert not worker_daemon.pid_alive(dead.pid)
    assert worker_daemon.request(root, {"op": "ping"}, 5) is None
    assert not worker_daemon.state_path(root).exists()


def test_malformed_state_file_is_ignored(tmp_path, monkeypatch):
    monkeypatch.setenv("ASICLIB_STATE_DIR", str(tmp_path))
    root = tmp_path / "root"
    worker_daemon.state_path(root).write_text("{not json", encoding="utf-8")
    assert worker_daemon.read_state(root) is None
    worker_daemon.state_path(root).write_text(json.dumps({"pid": "x"}), encoding="utf-8")
    assert worker_daemon.read_state(root) is None
    assert worker_daemon.pid_alive(os.getpid())


# ---------------------------------------------------------------------------
# With a built worker


@needs_lean
def test_lifecycle_start_status_stop(clean):
    worker_daemon.stop(ROOT)  # start from nothing
    info, started = worker_daemon.start(ROOT, workers=1, idle_timeout=600)
    assert started and info["running"] and info["current"] and info["port"] > 0
    assert info["worker_limit"] == 1 and info["warm"]
    state = worker_daemon.read_state(ROOT)
    assert state["pid"] == info["pid"] and state["root"] == str(ROOT) and len(state["token"]) >= 32
    assert state["toolchain"] == (ROOT / "lean-toolchain").read_text().strip()
    if os.name != "nt":
        assert (worker_daemon.state_path(ROOT).stat().st_mode & 0o077) == 0
    again, started_again = worker_daemon.start(ROOT, workers=1, idle_timeout=600)
    assert not started_again and again["pid"] == info["pid"]
    assert worker_daemon.stop(ROOT) is True
    gone = worker_daemon.status(ROOT)
    assert not gone["running"] and not worker_daemon.state_path(ROOT).exists()
    assert not worker_daemon.pid_alive(info["pid"])
    assert worker_daemon.stop(ROOT) is False


@needs_lean
def test_daemon_results_match_in_process(daemon, clean, tmp_path, monkeypatch):
    before = served()
    via_daemon = {name: check(tmp_path, text) for name, text in (("good", GOOD), ("bad", BAD))}
    assert served() == before + 2
    monkeypatch.setenv("ASICLIB_NO_DAEMON", "1")
    in_process = {name: check(tmp_path, text) for name, text in (("good", GOOD), ("bad", BAD))}
    assert served() == before + 2  # the opt-out really bypassed the daemon
    assert via_daemon == in_process
    assert via_daemon["good"][0] is True and via_daemon["bad"][0] is False
    assert "2" in via_daemon["good"][1] and "T.lean" in via_daemon["bad"][1]


@needs_lean
def test_daemon_forwards_every_op_identically(daemon, clean, tmp_path, monkeypatch):
    base = {"source": "def base : Nat := 5\n", "module_name": "FanBase"}
    children = [{"source": "#eval base + 1\n", "module_name": "FanA"},
                {"source": "theorem x : base = 6 := by decide\n", "module_name": "FanB"}]
    chain = [{"source": "def c1 : Nat := 2\n", "module_name": "C1", "file": str(tmp_path / "C1.lean")},
             {"source": "#eval c1 + 1\n", "module_name": "C2", "file": str(tmp_path / "C2.lean")}]
    ev_src = "def shout (s : String) : String := s ++ \"!\"\n"

    def run_all():
        return (lean_worker.check_fanout({**base, "file": str(tmp_path / "F.lean")},
                                         [{**c, "file": str(tmp_path / f"{c['module_name']}.lean")}
                                          for c in children], root=ROOT, timeout=300),
                lean_worker.check_chain(chain, root=ROOT, timeout=300),
                lean_worker.eval_str(tmp_path / "E.lean", ev_src, "shout", "hi", root=ROOT, timeout=300))

    before = served()
    remote = run_all()
    assert served() == before + 3
    monkeypatch.setenv("ASICLIB_NO_DAEMON", "1")
    local = run_all()
    assert remote == local
    assert remote[2] is not None and remote[2][1] == "hi!"


@needs_lean
def test_fallback_when_daemon_process_is_gone(clean, tmp_path):
    worker_daemon.stop(ROOT)  # start from nothing
    info, _ = worker_daemon.start(ROOT, workers=1, idle_timeout=600)
    state = worker_daemon.read_state(ROOT)
    worker_daemon._terminate(info["pid"])
    deadline = time.monotonic() + 20
    while worker_daemon.pid_alive(info["pid"]) and time.monotonic() < deadline:
        time.sleep(0.1)
    assert not worker_daemon.pid_alive(info["pid"])
    worker_daemon.state_path(ROOT).write_text(json.dumps(state), encoding="utf-8")  # a killed daemon leaves it
    assert check(tmp_path) == (True, "2\n")  # silently in-process
    assert not worker_daemon.state_path(ROOT).exists()  # and the stale file is gone


@needs_lean
def test_fallback_on_wrong_token(daemon, clean, tmp_path):
    before = served()
    with edited_state(token="0" * 64):
        assert check(tmp_path) == (True, "2\n")
        assert worker_daemon._rejected  # remembered: later calls skip the connect
    assert served() == before
    assert check(tmp_path) == (True, "2\n")
    assert served() == before + 1  # the real token works again


@needs_lean
def test_fallback_on_fingerprint_mismatch(daemon, clean, tmp_path):
    before = served()
    with edited_state(fingerprint="deadbeef"):
        assert check(tmp_path) == (True, "2\n")
    assert served() == before
    # The daemon also rejects a request whose fingerprint is not its own.
    state = worker_daemon.read_state(ROOT)
    reply = worker_daemon._exchange(state["port"], {
        "v": 1, "token": state["token"], "op": "request", "root": str(ROOT),
        "fingerprint": "other", "job": {"op": "ping"}, "timeout": 5})
    assert reply["error"]["type"] == "fingerprint"


@needs_lean
def test_fallback_when_repo_fingerprint_changes(daemon, clean, tmp_path, monkeypatch):
    before = served()
    monkeypatch.setattr(worker_daemon, "fingerprint", lambda root: "rebuilt")
    worker_daemon._fp_cache.clear()
    assert check(tmp_path) == (True, "2\n")
    assert served() == before


@needs_lean
def test_fallback_on_port_with_nothing_listening(daemon, clean, tmp_path):
    import socket
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        free = s.getsockname()[1]
    with edited_state(port=free):
        assert check(tmp_path) == (True, "2\n")


@needs_lean
def test_wire_protocol_rejects_bad_requests(daemon, clean):
    state = worker_daemon.read_state(ROOT)
    port = state["port"]
    assert worker_daemon._exchange(port, {"token": "nope", "op": "ping"})["error"]["type"] == "auth"
    assert worker_daemon._exchange(port, {"op": "ping"})["error"]["type"] == "auth"
    assert worker_daemon._exchange(port, {"token": state["token"], "op": "frobnicate"})["error"]["type"] == "protocol"
    bad = worker_daemon._exchange(port, {"token": state["token"], "op": "request", "root": str(ROOT),
                                         "fingerprint": state["fingerprint"], "job": "x", "timeout": 5})
    assert bad["error"]["type"] == "protocol"
    other = worker_daemon._exchange(port, {"token": state["token"], "op": "request", "root": "elsewhere",
                                           "fingerprint": state["fingerprint"], "job": {}, "timeout": 5})
    assert other["error"]["type"] == "root"
    import socket
    with socket.create_connection(("127.0.0.1", port), timeout=5) as raw:  # garbage, then close
        raw.sendall(b"not json at all\n")
    assert worker_daemon.ping(state) is not None  # the daemon survived


@needs_lean
def test_concurrent_clients(daemon, clean, tmp_path):
    before = served()
    results = {}

    def client(index: int) -> None:
        text = f"import ASIClib\n\ntheorem t{index} : ({index} : Nat) + 1 = {index + 1} := by decide\n#eval {index}\n"
        results[index] = lean_worker.check(tmp_path / f"C{index}.lean", text, module_name=f"C{index}",
                                           timeout=300, root=ROOT)

    threads = [Thread(target=client, args=(i,)) for i in range(5)]  # more clients than workers
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout=300)
    assert results == {i: (True, f"{i}\n") for i in range(5)}
    assert served() == before + 5
    assert worker_daemon.status(ROOT)["workers"] <= 2


@needs_lean
def test_concurrent_cli_processes(daemon, clean, tmp_path):
    script = ("import sys; from pathlib import Path; from asiclib import lean_worker; "
              "ok, out = lean_worker.check(Path(sys.argv[1]), 'import ASIClib\\n#eval 40 + 2\\n', "
              "module_name='P', timeout=300); print(ok, out.strip())")
    env = {**os.environ, "PYTHONPATH": str(Path(worker_daemon.__file__).resolve().parent.parent)}
    before = served()
    procs = [subprocess.Popen([sys.executable, "-c", script, str(tmp_path / f"P{i}.lean")], env=env,
                              stdout=subprocess.PIPE, text=True) for i in range(3)]
    outputs = [p.communicate(timeout=300)[0].strip() for p in procs]
    assert outputs == ["True 42"] * 3
    assert served() == before + 3


@needs_lean
def test_request_timeout_is_honoured(daemon, clean, tmp_path):
    slow = "import ASIClib\n\n#eval IO.sleep 30000\n"
    before = served()
    t0 = time.monotonic()
    with pytest.raises(subprocess.TimeoutExpired):
        lean_worker.check(tmp_path / "Slow.lean", slow, module_name="Slow", timeout=1.5, root=ROOT)
    assert time.monotonic() - t0 < 20
    ok, log = lean_worker.check(tmp_path / "Slow.lean", slow, module_name="Slow", timeout=1.5, root=ROOT,
                                raise_on_timeout=False)
    assert not ok and "timed out" in log
    assert check(tmp_path) == (True, "2\n")  # the daemon is still healthy
    assert served() == before + 3  # all three went through it


@needs_lean
def test_idle_timeout_makes_the_daemon_exit(clean):
    worker_daemon.stop(ROOT)  # start from nothing
    info, started = worker_daemon.start(ROOT, workers=1, idle_timeout=3)
    assert started
    deadline = time.monotonic() + 60
    while worker_daemon.pid_alive(info["pid"]) and time.monotonic() < deadline:
        time.sleep(0.2)
    assert not worker_daemon.pid_alive(info["pid"])
    assert worker_daemon.read_state(ROOT) is None  # it removed its own state file
    assert not worker_daemon.status(ROOT)["running"]


@needs_lean
def test_start_replaces_a_stale_build_daemon(clean, monkeypatch):
    worker_daemon.stop(ROOT)  # start from nothing
    first, _ = worker_daemon.start(ROOT, workers=1, idle_timeout=600)
    path = worker_daemon.state_path(ROOT)
    path.write_text(json.dumps({**json.loads(path.read_text()), "fingerprint": "old build"}), encoding="utf-8")
    # A daemon whose fingerprint differs from the repo's is "not current": start replaces it.
    assert worker_daemon.status(ROOT)["current"] is False
    second, started = worker_daemon.start(ROOT, workers=1, idle_timeout=600)
    assert started and second["pid"] != first["pid"] and second["current"]
    assert not worker_daemon.pid_alive(first["pid"])
    worker_daemon.stop(ROOT)
