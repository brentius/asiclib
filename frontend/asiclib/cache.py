"""Content-addressed storage for successful `asiclib check` steps."""

from __future__ import annotations

from datetime import datetime, timezone
from functools import lru_cache
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
from tempfile import NamedTemporaryFile

from asiclib import config, smt_cec, tools, yosys
from asiclib.errors import ASIClibError

SCHEMA = 1
TOOL_NAMES = ("yosys", "iverilog", "lake", "pono", "vvp", "btormc", "yosys-abc", "bitwuzla", "z3", "yices-smt2")
_ENTRY_NAME = re.compile(r"[0-9a-f]{64}\.json")
_STEP_FIELDS = {"name", "status", "summary", "seconds", "log", "axioms", "details"}
_CONFIG_SKIPS = {
    "difftest": "not supported with declared blackboxes",
    "reset": "no [reset] declared",
    "prove": "the design has no embedded assertions",
    "covers": "the design has no embedded covers",
    "safety": "no memories out of their address range, unique cases or FSMs to check",
    "interfaces": "no [interfaces] declared",
    "cuts": "no [cuts] declared",
    "netlist": "no [netlist] declared",
    "equiv": "no [check] equiv designs",
    "spec": "no [spec] declared",
}


def _canonical(value) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def _digest(value) -> str:
    return hashlib.sha256(_canonical(value)).hexdigest()


def _file_digest(path: Path) -> str:
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def _fingerprint(root: Path, paths) -> str:
    return _digest([(p.relative_to(root).as_posix(), _file_digest(p)) for p in sorted(set(paths))])


@lru_cache(maxsize=1)
def _frontend_digest() -> str:
    # Imported code belongs to this process even if its source is edited later.
    root = Path(__file__).parent
    return _fingerprint(root, root.rglob("*.py"))


def _lean_context() -> dict:
    root = tools.lean_root().resolve()
    manifest = root / "lake-manifest.json"
    files = [root / "lakefile.toml", *root.glob("lean-toolchain"), *root.glob("lake-manifest.json")]
    files += list((root / "lean").rglob("*.lean"))
    manifest_data = json.loads(manifest.read_bytes()) if manifest.is_file() else {}
    packages = root / manifest_data.get("packagesDir", ".lake/packages")
    dependencies = [root / pkg["dir"] for pkg in manifest_data.get("packages", []) if pkg.get("type") == "path"]
    search = [root / p for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    # Lean imports built modules, and the worker can also link them into its executable.
    # Include the built project and dependencies, even when their sources did not change.
    def dependency_files(path: Path):
        return (p for p in path.rglob("*") if p.is_file() and (
            p.suffix in {".lean", ".olean", ".dll", ".so", ".dylib"}
            or p.name in {"asiclib-worker", "asiclib-worker.exe", "lakefile.toml", "lake-manifest.json", "lean-toolchain"}
        ))

    files.extend(dependency_files(root / ".lake" / "build"))
    external = {str(p.resolve()): _fingerprint(p, dependency_files(p)) for p in (packages, *dependencies, *search)}
    return {"root": str(root), "files": _fingerprint(root, files), "dependencies": external}


# Reuse the input digester's tokenizer. Match unsupported directives separately so a
# macro include or a runtime file read cannot silently become an untracked input.
_RTL_DEPENDENCY = re.compile(yosys._VERILOG_INCLUDE.pattern +
                             r"|(`include\b|\$(?:readmem[bh]|fopen|fread|system)\b)", re.DOTALL)


def _rtl_dependencies(design: config.Design, work: Path, workdirs: tuple[str, ...]) -> dict[str, str]:
    """Also track gate-list headers and include candidates seen by independent frontends."""
    pending = set(design.sources + design.netlist)
    search = [*design.include_dirs, *(source.parent for source in pending), *(work / d for d in workdirs)]
    files: dict[str, str] = {}
    while pending:
        path = pending.pop().resolve()
        if str(path) in files:
            continue
        data = path.read_bytes()
        files[str(path)] = hashlib.sha256(data).hexdigest()
        for match in _RTL_DEPENDENCY.finditer(data.decode("utf-8", errors="replace")):
            filename, dynamic = match.groups()
            if dynamic:
                raise ASIClibError(f"untracked RTL file access in {path}: {dynamic}")
            if filename:
                headers = {p.resolve() for d in (path.parent, *search) if (p := d / filename).is_file()}
                if not headers:
                    raise ASIClibError(f"unresolved RTL include in {path}: {filename}")
                pending.update(headers)
    return files


def context(design: config.Design, design_path: str | Path, work: Path, inputs_sha256: str,
            asiclib_version: str, versions: dict[str, str | None]) -> dict:
    """Fingerprint the common inputs; the `equiv` step adds its other designs separately."""
    solver = smt_cec.find_smt_solver()
    elaboration = work / "yosys" / "design.json"
    return {
        "inputs_sha256": inputs_sha256,  # includes sources and every effective design section
        "check": design.check | {"equiv": [str(p) for p in design.check.get("equiv", [])]},
        "asiclib": asiclib_version,
        "frontend": _frontend_digest(),
        "design_path": str(Path(design_path).resolve()),
        "workdir": str(work),
        "rtl_dependencies": _rtl_dependencies(design, work, (
            "yosys", "difftest", "rtl_equiv", "interfaces/yosys", "cuts/comp", "netlist",
        )),
        "elaboration": _file_digest(elaboration) if elaboration.is_file() else None,
        "tools": versions,
        # In particular, some solver builds return a help banner for --version.
        "executables": {name: (str(p.resolve()), _file_digest(p)) if (p := tools.find(name)) else None
                        for name in TOOL_NAMES},
        "smt_solver": (solver[0], str(solver[1]), _file_digest(solver[1])) if solver is not None else None,
        "lean": _lean_context(),
        "python": sys.version,
        "environment": {key: value for key, value in os.environ.items() if key.startswith("ASICLIB_") or key in {
            "ELAN_HOME", "ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SYSROOT", "PATH",
            "IVERILOG_ICONFIG", "IVERILOG_VPI_MODULE_PATH", "YOSYS_DATDIR",
        }},
    }


def revision_inputs(design: config.Design, work: Path) -> list:
    inputs = []
    for path in design.check.get("equiv", []):
        other = config.load(path)
        scratch = work / "equiv" / path.stem
        inputs.append((yosys.inputs_digest(other, path), _rtl_dependencies(other, scratch, ("b",)),
                       _rtl_dependencies(design, scratch, ("a",))))
    return inputs


def reusable(name: str, status: str, summary: str) -> bool:
    return status == "PASS" or (status == "SKIP" and summary == _CONFIG_SKIPS.get(name))


def _valid_step(step: dict, name: str) -> bool:
    return (
        set(step) == _STEP_FIELDS and step["name"] == name
        and isinstance(step["summary"], str) and isinstance(step["log"], str)
        and reusable(name, step["status"], step["summary"])
        and type(step["seconds"]) in (int, float) and 0 <= step["seconds"] and math.isfinite(step["seconds"])
        and (step["axioms"] is None or (isinstance(step["axioms"], list)
                                       and all(isinstance(ax, str) for ax in step["axioms"])))
        and (step["details"] is None or isinstance(step["details"], dict))
    )


def directory(workdir: str | Path, override: str | Path | None = None) -> Path:
    return Path(override if override is not None else Path(workdir) / "cache").absolute()


class ResultCache:
    def __init__(self, path: Path):
        self.path = path

    @staticmethod
    def key(common: dict, name: str, extra=None) -> str:
        return _digest({"schema": SCHEMA, "inputs": common, "step": name, "extra": extra})

    def read(self, key: str, name: str) -> dict | None:
        try:
            stored = json.loads((self.path / f"{key}.json").read_bytes())
            record = stored["record"]
            if (record["schema"] == SCHEMA and record["key"] == key
                    and record["name"] == name and stored["checksum"] == _digest(record)
                    and _valid_step(record["step"], name)):
                return record["step"]
        except (OSError, ValueError, KeyError, TypeError, OverflowError, RecursionError):
            pass
        return None

    def write(self, key: str, name: str, step: dict, started: str) -> None:
        if not _valid_step(step, name):
            return
        record = {"schema": SCHEMA, "key": key, "name": name, "step": step, "started": started,
                  "stored_at": datetime.now(timezone.utc).isoformat()}
        temp = None
        try:
            data = _canonical({"record": record, "checksum": _digest(record)}) + b"\n"
            self.path.mkdir(parents=True, exist_ok=True)
            with NamedTemporaryFile(dir=self.path, prefix=".entry-", suffix=".tmp", delete=False) as file:
                temp = Path(file.name)
                file.write(data)
            os.replace(temp, self.path / f"{key}.json")
        except (OSError, ValueError, TypeError, RecursionError):
            pass  # Local cache storage is optional.
        finally:
            if temp is not None:
                try:
                    temp.unlink(missing_ok=True)
                except OSError:
                    pass

    def entries(self):
        return (p for p in self.path.glob("*.json") if _ENTRY_NAME.fullmatch(p.name) and p.is_file())

    def clear(self) -> int:
        count = 0
        for path in self.entries():
            path.unlink(missing_ok=True)
            count += 1
        return count
