"""Test-suite defaults.

A developer's running `asiclib worker` daemon must never serve (or be mistaken for) a
test's Lean jobs: results are identical either way, but the tests should exercise the
in-process pool. `test_worker_daemon.py` removes this on purpose, with its own state dir.

Under pytest-xdist every worker process keeps its own warm Lean pool (up to 4
`asiclib-worker`s each), so `-n auto` on a many-core machine can start several
dozen Lean processes and exhaust memory. Split the cores between the xdist
workers instead, unless `ASICLIB_LEAN_WORKERS` is set explicitly.
"""

import os

os.environ.setdefault("ASICLIB_NO_DAEMON", "1")

_xdist_workers = int(os.environ.get("PYTEST_XDIST_WORKER_COUNT", "1") or 1)
if _xdist_workers > 1:
    os.environ.setdefault("ASICLIB_LEAN_WORKERS", str(max(1, (os.cpu_count() or 1) // _xdist_workers)))
