"""Locate and run the external tools (Yosys, Icarus Verilog, Lake).

Search order for each tool: an `ASICLIB_<TOOL>` environment variable, `PATH`,
then an OSS CAD Suite under `$ASICLIB_OSS_CAD` or `~/tools/oss-cad-suite`
(Lake: `~/.elan/bin`). On Windows the OSS CAD Suite also needs its `lib`
directory on `PATH`, which `run` adds.
"""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess

from asiclib.errors import ASIClibError

TOOLS = ("yosys", "iverilog", "vvp", "lake")


def _cad_roots() -> list[Path]:
    roots = []
    if os.environ.get("ASICLIB_OSS_CAD"):
        roots.append(Path(os.environ["ASICLIB_OSS_CAD"]))
    roots.append(Path.home() / "tools" / "oss-cad-suite")
    return roots


def find(tool: str) -> Path | None:
    override = os.environ.get(f"ASICLIB_{tool.upper()}")
    if override:
        return Path(override)
    found = shutil.which(tool)
    if found:
        return Path(found)
    candidates = [root / "bin" for root in _cad_roots()]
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
    for root in _cad_roots():
        if (root / "bin").is_dir():
            extra += [str(root / "bin"), str(root / "lib")]
    if extra:
        env["PATH"] = os.pathsep.join(extra + [env.get("PATH", "")])
    return env


def run(command: list[str | Path], cwd: str | Path, timeout: float = 900,
        input: str | None = None) -> subprocess.CompletedProcess:
    """Run a tool, capturing stdout and stderr together; `input` is its stdin."""
    return subprocess.run([str(c) for c in command], cwd=cwd, text=True, encoding="utf-8",
                          errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=timeout, env=_env(), input=input)


def version(tool: str) -> str | None:
    path = find(tool)
    if path is None:
        return None
    flag = {"iverilog": "-V", "vvp": "-V"}.get(tool, "--version")
    try:
        result = run([path, flag], Path.cwd(), timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    lines = result.stdout.strip().splitlines()
    return lines[0] if lines else ""
