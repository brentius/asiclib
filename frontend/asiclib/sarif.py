"""SARIF 2.1.0 output for `asiclib check --sarif PATH` (GitHub Code Scanning).

`to_sarif(report, design)` is pure: it maps a `check.Report` to a SARIF log dict.
Only findings become results; a clean report gives an empty `results` list.

* every FAIL or ERROR step is a `level: error` result, rule `asiclib/<step>`;
* dead and unwitnessed assertions (vacuity), covers not reached within their bound,
  and the report's warnings (for example unreset registers) are `warning` or `note`
  results under their own rules;
* locations come from `file:line.col` origin strings (Yosys `src` attributes, as in
  `ir._where`) or `file:line:col` diagnostics found in the step's structured details,
  summary and log, resolved against the design's source files; a finding with no
  parseable origin falls back to the step's natural file (the spec for `spec`, the
  netlist for `netlist`), then the design's top module source, then `design.toml`;
* artifact URIs are relative to the repository root with `uriBaseId` `%SRCROOT%`
  (the root is the enclosing git checkout, else the common ancestor of the design
  and its sources); a path that cannot be placed inside it gets no location, so a
  SARIF file never carries a local absolute path;
* `properties` carry `vcd_path`/`testbench_path`/`artifact_warnings` when present,
  as repo-relative paths where possible.

Structured fields it reads from `Step.details` when `check.py` provides them, each
optional because every one has a text-parsing fallback: `failing_assertions`
(list of origin strings or `{"name", "origin"}` for the assertions violated),
`dead_assertions` / `unwitnessed_assertions` (same shape) and `vacuity` (summary text).
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re

from asiclib import __version__

SCHEMA = "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/master/Schemata/sarif-schema-2.1.0.json"
INFORMATION_URI = "https://github.com/brentius/asiclib"
SRCROOT = "%SRCROOT%"

# Cap per-result locations and per-step result counts so one broken design cannot
# produce a multi-megabyte SARIF (GitHub rejects very large uploads).
_MAX_LOCATIONS = 5
_MAX_INVENTORY_RESULTS = 200

_STEP_RULES: dict[str, tuple[str, str]] = {
    "inventory": ("Unsupported construct",
                  "The elaborated design contains a cell or construct ASIClib does not model."),
    "model": ("Model construction failed", "The Lean model representation could not be built."),
    "difftest": ("Model disagrees with the simulator",
                 "The generated model and iverilog disagree on random stimulus (untrusted evidence)."),
    "rtl_equiv": ("Model not equivalent to RTL",
                  "The Lean definitions are not proved equivalent to independently elaborated RTL."),
    "reset": ("Reset check failed",
              "A register bit the reset should pin did not reach its constant, or its Lean proof failed."),
    "prove": ("Assertion not proved",
              "An embedded assertion fails, could not be proved within the timeout, is vacuous, "
              "or its certificate did not re-prove in Lean."),
    "covers": ("Cover search failed", "A bounded cover search could not run (untrusted witnesses)."),
    "interfaces": ("Interface protocol check failed",
                   "A declared [interfaces] protocol assertion is not proved."),
    "cuts": ("Composed model differs from the flat model",
             "The composed (cut) model was not proved equal to the flat model."),
    "netlist": ("RTL not equivalent to the gate-level netlist",
                "The RTL was not proved equal to its gate-level netlist."),
    "equiv": ("Revisions not equivalent", "Two revisions of the design were not proved equal."),
    "spec": ("Spec theorem not proved", "The [spec] Lean theorem does not check against the current RTL."),
}
_EXTRA_RULES: dict[str, tuple[str, str, str]] = {
    "dead-assertion": ("Dead assertion", "An assertion can never be enabled under the model's assumptions, "
                       "so it holds vacuously and checks nothing.", "warning"),
    "unwitnessed-assertion": ("Unwitnessed assertion", "No trace enabling this assertion was found within "
                              "the bound; it may pass vacuously.", "note"),
    "unreached-cover": ("Cover not reached", "No witness reached this cover within the search bound: possibly "
                        "dead logic or an over-strong assumption (a bounded search proves nothing).", "warning"),
    "unreset-registers": ("Registers without reset or initial value",
                          "These registers start at the model's power-on 0, while silicon powers them up "
                          "to an arbitrary value.", "warning"),
    "warning": ("ASIClib warning", "A non-failing observation from the check run.", "note"),
}
_RULE_IDS = [f"asiclib/{name}" for name in (*_STEP_RULES, *_EXTRA_RULES)]


def _rules() -> list[dict]:
    rules = []
    for name, (title, text) in _STEP_RULES.items():
        rules.append({"id": f"asiclib/{name}", "name": "".join(p.title() for p in name.split("_")),
                      "shortDescription": {"text": title}, "fullDescription": {"text": text},
                      "defaultConfiguration": {"level": "error"}, "helpUri": f"{INFORMATION_URI}#{name}"})
    for name, (title, text, level) in _EXTRA_RULES.items():
        rules.append({"id": f"asiclib/{name}", "name": "".join(p.title() for p in name.split("-")),
                      "shortDescription": {"text": title}, "fullDescription": {"text": text},
                      "defaultConfiguration": {"level": level}, "helpUri": f"{INFORMATION_URI}#{name}"})
    return rules


# ---------------------------------------------------------------------------
# Locations

_FILE = r"((?:[A-Za-z]:)?[^\s:()|,;'\"<>]+?\.[A-Za-z][A-Za-z0-9]*)"
_SRC = re.compile(_FILE + r":(\d+)\.(\d+)(?:-(\d+)\.(\d+))?")  # Yosys src: file.v:12.5-14.20
_DIAG = re.compile(_FILE + r":(\d+)(?::(\d+))?(?![\w.$])")     # file.lean:12:4 / iverilog file.v:12:
_SOURCE_EXTENSIONS = {".v", ".sv", ".vh", ".svh", ".lean", ".toml", ".vhd", ".vhdl"}


def _is_source_name(name: str) -> bool:
    return Path(name.replace("\\", "/")).suffix.lower() in _SOURCE_EXTENSIONS


def parse_origins(text: str) -> list[tuple[str, int, int | None, int | None, int | None]]:
    """`(file, line, column, end_line, end_column)` for each `file:line.col[-line.col]` (Yosys) or
    `file:line[:col]` (compiler diagnostic) in `text`, in order, without duplicates."""
    found: list[tuple[str, int, int | None, int | None, int | None]] = []
    spans: list[tuple[int, int]] = []
    for match in _SRC.finditer(text):
        if not _is_source_name(match.group(1)):
            continue
        end_line = int(match.group(4)) if match.group(4) else None
        end_col = int(match.group(5)) if match.group(5) else None
        found.append((match.group(1), int(match.group(2)), int(match.group(3)), end_line, end_col))
        spans.append(match.span())
    for match in _DIAG.finditer(text):
        if any(a <= match.start() < b for a, b in spans) or not _is_source_name(match.group(1)):
            continue
        found.append((match.group(1), int(match.group(2)), int(match.group(3)) if match.group(3) else None,
                      None, None))
    unique = list(dict.fromkeys(found))
    return unique


class _Paths:
    """Resolves the file names in origins to repo-relative URIs."""

    def __init__(self, design, design_path: Path | None, repo_root: Path | None) -> None:
        self.design = design
        self.design_path = design_path
        files = [Path(p) for p in getattr(design, "sources", [])]
        files += [Path(p) for p in getattr(design, "netlist", [])]
        spec = getattr(design, "spec", None)
        if spec is not None:
            files.append(Path(spec.file))
        self.files = [self._abs(p) for p in files]
        self.root = (Path(repo_root).resolve() if repo_root is not None
                     else self._default_root())
        self._top: tuple[Path, int] | None = None
        self._top_done = False

    def _abs(self, path: Path) -> Path:
        if not path.is_absolute():
            base = Path(getattr(self.design, "root", None) or ".")
            path = base / path
        return path.resolve()

    def _default_root(self) -> Path:
        start = self.design_path.parent if self.design_path else Path(getattr(self.design, "root", "."))
        start = start.resolve()
        for candidate in (start, *start.parents):
            if (candidate / ".git").exists():
                return candidate
        paths = [start, *(p.parent for p in self.files)]
        try:
            return Path(os.path.commonpath([str(p) for p in paths]))
        except ValueError:  # different drives
            return start

    def relative(self, path: Path) -> str | None:
        try:
            return path.resolve().relative_to(self.root).as_posix()
        except ValueError:
            return None

    def resolve(self, name: str) -> Path | None:
        """The real file `name` (as written in an origin) refers to, if it can be found."""
        norm = name.replace("\\", "/")
        candidate = Path(norm)
        if candidate.is_absolute():
            return candidate.resolve() if candidate.is_file() else None
        parts = candidate.parts
        for known in self.files:
            if known.parts[-len(parts):] == parts:
                return known
        base = Path(getattr(self.design, "root", None) or ".")
        for directory in (base, self.root, *getattr(self.design, "include_dirs", [])):
            if (Path(directory) / candidate).is_file():
                return (Path(directory) / candidate).resolve()
        return None

    def uri(self, path: Path | None) -> str | None:
        return self.relative(path) if path is not None else None

    def top_source(self) -> tuple[Path, int] | None:
        """The design's top module source and the line of its `module` keyword."""
        if not self._top_done:
            self._top_done = True
            top = getattr(self.design, "top", "")
            pattern = re.compile(rf"^\s*(?:module|macromodule)\s+{re.escape(top)}\b", re.M)
            for path in self.files:
                if path.suffix.lower() not in (".v", ".sv", ".vh", ".svh"):
                    continue
                try:
                    text = path.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                match = pattern.search(text)
                if match:
                    self._top = (path, text.count("\n", 0, match.start()) + 1)
                    break
            if self._top is None:
                first = next((p for p in self.files if p.suffix.lower() in (".v", ".sv")), None)
                if first is not None:
                    self._top = (first, 1)
        return self._top

    def location(self, path: Path | None, line: int | None = None, column: int | None = None,
                 end_line: int | None = None, end_column: int | None = None) -> dict | None:
        uri = self.uri(path)
        if uri is None:
            return None
        physical: dict = {"artifactLocation": {"uri": uri, "uriBaseId": SRCROOT}}
        if line:
            region: dict = {"startLine": max(1, line)}
            if column:
                region["startColumn"] = max(1, column)
            if end_line and end_line >= line:
                region["endLine"] = end_line
                if end_column:
                    region["endColumn"] = max(1, end_column)
            physical["region"] = region
        return {"physicalLocation": physical}

    def locations(self, *texts: str) -> list[dict]:
        out: list[dict] = []
        seen = set()
        for text in texts:
            for name, line, col, end_line, end_col in parse_origins(text):
                path = self.resolve(name)
                loc = self.location(path, line, col, end_line, end_col)
                key = json.dumps(loc, sort_keys=True)
                if loc is not None and key not in seen:
                    seen.add(key)
                    out.append(loc)
                if len(out) >= _MAX_LOCATIONS:
                    return out
        return out

    def fallback(self, step_name: str = "") -> list[dict]:
        """The step's natural file, then the top module, then design.toml."""
        spec = getattr(self.design, "spec", None)
        netlist = getattr(self.design, "netlist", [])
        candidates: list[tuple[Path, int | None]] = []
        if step_name == "spec" and spec is not None:
            candidates.append((self._abs(Path(spec.file)), 1))
        if step_name == "netlist" and netlist:
            candidates.append((self._abs(Path(netlist[0])), 1))
        top = self.top_source()
        if top is not None:
            candidates.append(top)
        if self.design_path is not None:
            candidates.append((self.design_path, 1))
        for path, line in candidates:
            loc = self.location(path, line)
            if loc is not None:
                return [loc]
        return []


# ---------------------------------------------------------------------------
# Results


def _origin_texts(items) -> list[str]:
    texts = []
    for item in items or []:
        if isinstance(item, dict):
            item = item.get("origin") or item.get("name") or ""
        if isinstance(item, str) and item:
            texts.append(item)
    return texts


_VACUITY = re.compile(r"(constant-0 assertion enables|unreachable assertion enables[^:;]*"
                      r"|unwitnessed assertion enables):\s*([^;\n]*)")
_UNRESET = re.compile(r"register\(s\).*(?:power-on|arbitrary value)|power up to an arbitrary", re.S)
_COVER_WARNING = re.compile(r"^cover (\S+) \((.*)\) not reached within (\d+) cycles")


_COUNTS = re.compile(r"\s*\(\d+ assertions?(?: under \d+ assumptions?)?\)\s*$")


def _split_origins(text: str) -> list[str]:
    """`"$assert a (f.v:1.1-1.9), $assert b (f.v:2.1-2.9)"` into its entries."""
    text = _COUNTS.sub("", text)
    parts = re.split(r",\s+(?=\$|\S+ \S+ \()", text.strip())
    return [p.strip() for p in parts if p.strip()]


def _vacuity_lists(step) -> tuple[list[str], list[str]]:
    details = step.details or {}
    dead = _origin_texts(details.get("dead_assertions"))
    unwitnessed = _origin_texts(details.get("unwitnessed_assertions"))
    if not dead and not unwitnessed:
        for blob in (details.get("vacuity") or "", step.summary or ""):
            for kind, names in _VACUITY.findall(blob):
                (unwitnessed if kind.startswith("unwitnessed") else dead).extend(_split_origins(names))
            if dead or unwitnessed:
                break
    return list(dict.fromkeys(dead)), list(dict.fromkeys(unwitnessed))


def _artifact_props(paths: _Paths, details: dict) -> dict:
    props: dict = {}
    for key in ("vcd_path", "testbench_path"):
        value = details.get(key)
        if value:
            path = Path(value)
            rel = paths.relative(path) if path.is_absolute() else path.as_posix()
            props[key] = rel if rel is not None else path.name  # never an absolute path outside the repo
    if details.get("artifact_warnings"):
        props["artifact_warnings"] = list(details["artifact_warnings"])
    return props


class _Builder:
    def __init__(self, paths: _Paths) -> None:
        self.paths = paths
        self.results: list[dict] = []

    def add(self, rule: str, level: str, text: str, locations: list[dict], properties: dict | None = None) -> None:
        rule_id = f"asiclib/{rule}"
        first = locations[0]["physicalLocation"] if locations else {}
        uri = first.get("artifactLocation", {}).get("uri", "")
        line = first.get("region", {}).get("startLine", 0)
        digest = hashlib.sha256(f"{rule_id}\0{uri}\0{line}\0{text}".encode()).hexdigest()
        result: dict = {"ruleId": rule_id, "ruleIndex": _RULE_IDS.index(rule_id), "level": level,
                        "message": {"text": text or rule}, "locations": locations,
                        "partialFingerprints": {"asiclibResult/v1": digest}}
        if properties:
            result["properties"] = properties
        self.results.append(result)


def _failing_step(builder: _Builder, step, paths: _Paths) -> None:
    details = step.details or {}
    props = _artifact_props(paths, details)
    if step.name == "inventory" and step.log.strip():
        # One result per unsupported construct: the log lists each issue on its own line.
        for line in [ln.strip() for ln in step.log.splitlines() if ln.strip()][:_MAX_INVENTORY_RESULTS]:
            builder.add("inventory", "error", line, paths.locations(line) or paths.fallback("inventory"),
                        props or None)
        return
    named = _origin_texts(details.get("failing_assertions"))
    locations = paths.locations(*named) if named else []
    covers = details.get("covers") if step.name == "covers" else None
    if covers:
        locations = locations or paths.locations(*[c.get("origin") or "" for c in covers
                                                   if c.get("status") == "error"])
    locations = locations or paths.locations(step.summary or "", step.log or "")
    locations = locations or paths.fallback(step.name)
    props = {**props, "step": step.name, "status": step.status}
    if step.log.strip():
        props["log_tail"] = step.log.strip()[-1500:]
    builder.add(step.name, "error", f"{step.name} {step.status}: {step.summary}", locations, props)


def _vacuity_results(builder: _Builder, step, paths: _Paths) -> None:
    dead, unwitnessed = _vacuity_lists(step)
    for rule, level, origins, why in (
            ("dead-assertion", "warning", dead,
             "can never be enabled under the model's assumptions, so it passes vacuously"),
            ("unwitnessed-assertion", "note", unwitnessed,
             "was not enabled by any witness trace within the bound and may pass vacuously")):
        for origin in origins:
            builder.add(rule, level, f"Assertion {origin} {why}.",
                        paths.locations(origin) or paths.fallback(step.name), {"step": step.name})


def _cover_results(builder: _Builder, step, paths: _Paths) -> set[str]:
    """Unreached covers from the covers step's details; the names reported."""
    reported = set()
    for cover in (step.details or {}).get("covers") or []:
        if cover.get("status") != "unreached":
            continue
        name, origin, bound = cover.get("name", "?"), cover.get("origin") or "", cover.get("bound")
        text = f"Cover {name} was not reached within {bound} cycles (a bounded search: not a proof it is unreachable)."
        builder.add("unreached-cover", "warning", text, paths.locations(origin) or paths.fallback("covers"),
                    {"step": "covers", "cover": name})
        reported.add(name)
    return reported


def _warning_result(builder: _Builder, text: str, paths: _Paths, reported_covers: set[str]) -> None:
    cover = _COVER_WARNING.match(text)
    if cover:
        if cover.group(1) in reported_covers:
            return
        builder.add("unreached-cover", "warning", text,
                    paths.locations(cover.group(2)) or paths.fallback("covers"), {"cover": cover.group(1)})
    elif _UNRESET.search(text):
        builder.add("unreset-registers", "warning", text, paths.fallback())
    else:
        builder.add("warning", "note", text, paths.fallback())


def to_sarif(report, design, *, repo_root: str | Path | None = None) -> dict:
    """The SARIF 2.1.0 log for `report` (a `check.Report`) of `design` (a `config.Design`)."""
    design_path = Path(report.design).resolve() if getattr(report, "design", None) else None
    if design_path is not None and not design_path.is_file():
        design_path = None
    paths = _Paths(design, design_path, Path(repo_root) if repo_root is not None else None)
    builder = _Builder(paths)
    reported_covers: set[str] = set()
    for step in report.steps:
        if step.status in ("FAIL", "ERROR"):
            _failing_step(builder, step, paths)
        if step.name in ("prove", "interfaces"):
            _vacuity_results(builder, step, paths)
        if step.name == "covers":
            reported_covers |= _cover_results(builder, step, paths)
    for warning in report.warnings:
        _warning_result(builder, warning, paths, reported_covers)
    errored = any(s.status == "ERROR" for s in report.steps)
    run: dict = {
        "tool": {"driver": {"name": "ASIClib", "version": __version__, "semanticVersion": __version__,
                            "informationUri": INFORMATION_URI, "rules": _rules()}},
        "results": builder.results,
        "invocations": [{"executionSuccessful": not errored,
                         "commandLine": f"asiclib check {os.path.basename(str(report.design))}"}],
        "properties": {"top": report.top, "ok": report.ok, "source_sha256": report.digest,
                       "inputs_sha256": getattr(report, "inputs_digest", "")},
    }
    return {"version": "2.1.0", "$schema": SCHEMA, "runs": [run]}


def write(report, design, path: str | Path, *, repo_root: str | Path | None = None) -> Path:
    """Write the SARIF log of `report` to `path` (parent directories are created)."""
    out = Path(path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(to_sarif(report, design, repo_root=repo_root), indent=2) + "\n", encoding="utf-8")
    return out
