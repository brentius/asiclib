"""Locate and run the external tools (Yosys, Icarus Verilog, Lake).

Search order for each tool: an `ASICLIB_<TOOL>` environment variable, `PATH`,
then an OSS CAD Suite under `$ASICLIB_OSS_CAD` or `~/tools/oss-cad-suite`
(Lake: `~/.elan/bin`). On Windows the OSS CAD Suite also needs its `lib`
directory on `PATH`, which `run` adds.

`lean_root` finds the Lean project that `lake env lean` runs in: an installed
package is not next to the Lean sources, so `ASICLIB_LEAN_ROOT` names it.
"""

from __future__ import annotations

from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import os
from pathlib import Path
import shutil
import subprocess
import sys
from threading import Lock

from asiclib.errors import ASIClibError

TOOLS = ("yosys", "iverilog", "vvp", "lake")


def _cad_roots(override: str | None) -> list[Path]:
    roots = []
    if override:
        roots.append(Path(override))
    roots.append(Path.home() / "tools" / "oss-cad-suite")
    return roots


def find(tool: str) -> Path | None:
    return _find(tool, os.environ.get(f"ASICLIB_{tool.upper()}"),
                 os.environ.get("ASICLIB_OSS_CAD"), os.environ.get("PATH"))


@lru_cache(maxsize=128)
def _find(tool: str, override: str | None, cad_root: str | None,
          path: str | None) -> Path | None:
    if override:
        return Path(override)
    found = shutil.which(tool, path=path)
    if found:
        return Path(found)
    candidates = [root / "bin" for root in _cad_roots(cad_root)]
    if tool == "lake":
        candidates = [Path.home() / ".elan" / "bin"]
    for directory in candidates:
        for name in (tool, f"{tool}.exe"):
            if (directory / name).is_file():
                return directory / name
    return None


def require(tool: str) -> Path:
    path = find(tool)
    if path is None:
        raise ASIClibError(f"{tool} not found: put it on PATH or set ASICLIB_{tool.upper()}")
    return path


def lean_root() -> Path:
    """The Lean project to run `lake env lean` in: `$ASICLIB_LEAN_ROOT`, else the
    source checkout. An installed package has no Lean sources next to it, so it
    needs the variable."""
    override = os.environ.get("ASICLIB_LEAN_ROOT")
    if override:
        root = Path(override).expanduser().resolve()
        if not (root / "lakefile.toml").is_file():
            raise ASIClibError(
                f"ASICLIB_LEAN_ROOT={override!r} is not a Lean project: no lakefile.toml in {root}")
        return root
    checkout = Path(__file__).resolve().parents[2]
    if (checkout / "lakefile.toml").is_file():
        return checkout
    raise ASIClibError(
        "the ASIClib Lean library was not found. Set ASICLIB_LEAN_ROOT to an ASIClib "
        "checkout (git clone https://github.com/brentius/asiclib.git), or to your own Lean "
        "project whose lakefile requires ASIClib. The variable is the directory that "
        "contains lakefile.toml.")


def spaceless(path: str | Path) -> str:
    """`path` with no spaces, for tools that split their arguments on spaces
    (iverilog's `-I`): the Windows 8.3 short form when it has spaces."""
    text = str(path)
    if " " not in text or os.name != "nt":
        return text
    import ctypes
    buf = ctypes.create_unicode_buffer(32768)
    n = ctypes.windll.kernel32.GetShortPathNameW(str(Path(text).resolve()), buf, len(buf))
    if n == 0 or " " in buf.value:
        raise ASIClibError(f"path {text!r} has spaces and no short form; iverilog cannot take it")
    return buf.value


def _env() -> dict[str, str]:
    env = dict(os.environ)
    extra = []
    for root in _cad_roots(env.get("ASICLIB_OSS_CAD")):
        if (root / "bin").is_dir():
            extra += [str(root / "bin"), str(root / "lib")]
    if extra:
        env["PATH"] = os.pathsep.join(extra + [env.get("PATH", "")])
    return env


def run(command: list[str | Path], cwd: str | Path, timeout: float = 900,
        input: str | None = None, *, env_overrides: dict[str, str] | None = None
        ) -> subprocess.CompletedProcess:
    """Run a tool, capturing stdout and stderr together; `input` is its stdin."""
    return subprocess.run([str(c) for c in command], cwd=cwd, text=True, encoding="utf-8",
                          errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=timeout, env=_env() | (env_overrides or {}), input=input)


_ORIG_RUN = run


def is_run_patched() -> bool:
    return run is not _ORIG_RUN


_LEAN_ENV_CACHE: dict[Path, tuple[Path, str]] = {}
_LEAN_ENV_LOCK = Lock()


def lean_env(root: Path | None = None) -> tuple[list[str | Path], str]:
    """Resolve Lean and Lake's import path once per project."""
    root = (root or lean_root()).resolve()
    lake = require("lake")
    if not is_run_patched():
        with _LEAN_ENV_LOCK:
            cached = _LEAN_ENV_CACHE.get(root)
            if cached is None:
                probe = ("import os, shutil; print(shutil.which('lean') or ''); "
                         "print(os.environ.get('LEAN_PATH', ''))")
                try:
                    result = run([lake, "env", sys.executable, "-c", probe], root, timeout=60)
                except (OSError, subprocess.TimeoutExpired):
                    pass
                else:
                    lines = result.stdout.splitlines()
                    if result.returncode == 0 and len(lines) >= 2 and lines[0]:
                        lean = Path(lines[0])
                        if lean.is_file():
                            cached = _LEAN_ENV_CACHE[root] = (lean, lines[1])
            if cached is not None:
                return [cached[0]], cached[1]
    return [lake, "env", "lean"], os.environ.get("LEAN_PATH", "")


def timeout_log(exc: subprocess.TimeoutExpired) -> str:
    """Include any combined tool output already captured before the timeout."""
    output = exc.stdout or ""
    if isinstance(output, bytes):
        output = output.decode("utf-8", errors="replace")
    return str(exc) + ("\n" + output if output else "")


def version(tool: str) -> str | None:
    return _version(tool, find(tool))


@lru_cache(maxsize=128)
def _version(tool: str, path: Path | None) -> str | None:
    if path is None:
        return None
    flag = {"iverilog": "-V", "vvp": "-V"}.get(tool, "--version")
    try:
        result = run([path, flag], Path.cwd(), timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    lines = result.stdout.strip().splitlines()
    return lines[0] if lines else ""


def versions(names: Iterable[str]) -> dict[str, str | None]:
    names = list(dict.fromkeys(names))
    with ThreadPoolExecutor() as executor:
        return dict(zip(names, executor.map(version, names)))
