"""Compile independent Lean equivalence lemmas in parallel."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import time

from asiclib import lean_worker, tools


def _knob(name: str, default: int) -> int:
    try:
        return int(os.environ.get(f"ASICLIB_{name}", default))
    except ValueError:
        return default


PROOF_WORKERS = _knob("PROOF_WORKERS", max(1, min(4, os.cpu_count() or 1)))
SHARD_ABOVE = _knob("SHARD_ABOVE", 2)

def should_shard(num_groups: int, workers: int | None = None) -> bool:
    return (PROOF_WORKERS if workers is None else workers) > 1 and num_groups >= SHARD_ABOVE


def run_sharded_lean(prefix: str, base_text: str, shards: list[tuple[str, str]], final_text: str,
                     work: Path, timeout: float = 7200, workers: int | None = None
                     ) -> tuple[bool, float, str]:
    """Compile the shared model, independent proof modules, then their assembly."""
    t0 = time.monotonic()
    work = Path(work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    root = tools.lean_root()

    base_name = f"{prefix}Base"
    if shards:
        first_line = shards[0][1].lstrip().splitlines()[0] if shards[0][1].strip() else ""
        if first_line.startswith("import "):
            base_name = first_line.removeprefix("import ").strip()
    run_dir = work / base_name
    run_dir.mkdir(parents=True, exist_ok=True)

    def compile_module(target_dir: Path, name: str, text: str, *, olean: bool,
                       budget: float | None = None) -> tuple[bool, str]:
        source = target_dir / f"{name}.lean"
        try:
            source.write_text(text, encoding="utf-8")
            remaining = timeout - (time.monotonic() - t0) if budget is None else budget
            if remaining <= 0:
                return False, f"{source.name}: Lean proof timeout budget exhausted"
            return lean_worker.check(
                source, text, module_name=name, warning_as_error=True,
                olean_out=(target_dir / f"{name}.olean") if olean else None,
                extra_search_paths=[run_dir], timeout=remaining, root=root, raise_on_timeout=True)
        except subprocess.TimeoutExpired as exc:
            return False, f"{source.name}: {tools.timeout_log(exc)}"
        except OSError as exc:
            return False, f"{source.name}: {exc}"

    ok, base_log = compile_module(run_dir, base_name, base_text, olean=True, budget=timeout)
    if not ok:
        return False, time.monotonic() - t0, base_log

    def compile_shard(shard: tuple[str, str]) -> tuple[bool, str]:
        name, text = shard
        return compile_module(run_dir, name, text, olean=True)

    eff_workers = PROOF_WORKERS if workers is None else workers
    with ThreadPoolExecutor(max_workers=max(1, eff_workers)) as executor:
        results = list(executor.map(compile_shard, shards))
    logs = [base_log, *(log for _, log in results)]
    ok = all(passed for passed, _ in results)
    if ok:
        ok, final_log = compile_module(work, prefix, final_text, olean=False)
        logs.append(final_log)
    return ok, time.monotonic() - t0, "\n".join(log for log in logs if log)
