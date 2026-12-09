"""`asiclib check`: every step that applies to a design, one report.

The workflow for a design.toml:

1. **inventory**: the fixed Yosys recipe; is every cell kind modelled? If not,
   the report lists what is missing and stops. Declared `[blackboxes]` are
   modelled (outputs free, inputs observed); an undeclared one stops here.
2. **model**: build the model representation used by the Lean emitter.
3. **difftest**: the model against iverilog on random stimulus.
4. **rtl_equiv**: the Lean definitions against independently elaborated RTL.
5. **reset**: with the `[reset]` held active, every register bit whose next
   value is a constant reaches it within `[check] reset_cycles` cycles; each
   such constant is re-proved in Lean.
6. **prove**: the design's embedded `assert`s (IC3/PDR invariant, re-proved in
   Lean), when it has any.
7. **covers**: a bounded witness search for each embedded `cover` (through
   `[check] cover_bound` cycles, default 40). Witnesses and their VCDs are
   untrusted debug output; a cover not reached is a warning, not a failure.
8. **safety**: generic obligations nobody wrote (memory addresses in range,
   unique-case one-hot selects, FSM reachability and deadlock), configured by
   `[safety]`; see `asiclib.safety`.
9. **interfaces**: the declared `[interfaces]` protocols, through the same flow.
10. **cuts**: `composed_eq_flat`, when the design declares `[cuts]`.
11. **netlist**: RTL ≡ gate-level netlist, when it declares `[netlist]`.
12. **equiv**: revision ≡ revision, for each `[check] equiv` design.
13. **spec**: the Lean theorem declared in `[spec]`.

After inventory and model pass, steps run concurrently and appear in this order.

Each step is PASS (a theorem the Lean kernel checked, or agreement with the
simulator), FAIL (a counterexample, a disagreement or a failed proof), SKIP (it
does not apply, or `[check] skip`), or ERROR (the tool could not run it). The
report records the source hash, the hash of every input the result depends
on (`inputs_sha256`) and tool versions with every result. Warnings (registers
that start at the model's power-on 0 with neither a reset nor a Verilog
`initial` value) are reported without failing the check.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
import datetime
import errno
import json
import os
from pathlib import Path
from subprocess import TimeoutExpired
from threading import Lock
import time
import traceback

from asiclib import __version__, cache, config, tools
from asiclib.errors import ASIClibError

PASS, FAIL, SKIP, ERROR = "PASS", "FAIL", "SKIP", "ERROR"


@dataclass
class Step:
    name: str
    status: str
    summary: str
    seconds: float = 0.0
    log: str = ""
    axioms: list[str] | None = None
    details: dict | None = None  # extra structured fields merged into the step's JSON entry


@dataclass
class Report:
    design: str
    top: str
    digest: str = ""
    steps: list[Step] = field(default_factory=list)
    tools: dict[str, str | None] = field(default_factory=dict)
    started: str = ""
    inputs_digest: str = ""
    warnings: list[str] = field(default_factory=list)
    cache_enabled: bool = False

    @property
    def ok(self) -> bool:
        return all(s.status in (PASS, SKIP) for s in self.steps)

    def to_json(self) -> dict:
        steps = []
        for s in self.steps:
            entry = {"name": s.name, "status": s.status, "summary": s.summary,
                     "seconds": round(s.seconds, 2), "log": s.log[-20000:]}
            if s.axioms is not None:
                entry["axioms"] = s.axioms
            if s.details:
                entry.update(s.details)
            steps.append(entry)
        return {"asiclib": __version__, "design": self.design, "top": self.top, "source_sha256": self.digest,
                "inputs_sha256": self.inputs_digest, "started": self.started, "ok": self.ok,
                "tools": self.tools, "warnings": list(self.warnings), "cache_enabled": self.cache_enabled,
                "steps": steps}

    def render(self) -> str:
        lines = [f"asiclib check {self.design}: {self.top} (sources sha256 {self.digest[:16]}...)"]
        for s in self.steps:
            lines.append(f"  {s.status:5} {s.name:10} {s.summary}" + (f"  [{s.seconds:.1f} s]" if s.seconds else ""))
        lines += [f"  warning: {w}" for w in self.warnings]
        lines.append("ALL PASS" if self.ok else "NOT ALL PASS")
        return "\n".join(lines)

    def markdown(self) -> str:
        lines = [f"# ASIClib report: `{self.top}`", "",
                 f"- design: `{self.design}`", f"- sources sha256: `{self.digest}`"]
        if self.inputs_digest:
            lines.append(f"- inputs sha256: `{self.inputs_digest}`")
        lines.append(f"- result cache: {'enabled' if self.cache_enabled else 'disabled'}")
        lines += [f"- asiclib {__version__}, started {self.started}"]
        lines += [f"- {t}: {v or 'not found'}" for t, v in self.tools.items()]
        lines += ["", f"**{'All steps pass' if self.ok else 'Not all steps pass'}.**", "",
                  "| Step | Status | Result | Time |", "|---|---|---|---|"]
        for s in self.steps:
            elapsed = f"{s.seconds:.1f} s" if not (s.details or {}).get("cached") else "cached"
            lines.append(f"| {s.name} | {s.status} | {s.summary.replace('|', '/')} | {elapsed} |")
        if self.warnings:
            lines += ["", "## Warnings", ""]
            lines += [f"- {w}" for w in self.warnings]
        audited = [s for s in self.steps if s.axioms is not None]
        if audited:
            lines += ["", "## Proof axioms", ""]
            for s in audited:
                ax = ", ".join(f"`{a}`" for a in s.axioms) if s.axioms else "none (pure kernel)"
                lines.append(f"- **{s.name}**: {ax}")
        for s in self.steps:
            if s.status in (FAIL, ERROR) and s.log:
                lines += ["", f"## {s.name}: {s.status}", ""]
                d = s.details or {}
                lines += [f"- {label}: `{d[k]}`" for k, label in
                          (("vcd_path", "waveform"), ("testbench_path", "replay testbench")) if d.get(k)]
                lines += [f"- artifact warning: {w}" for w in d.get("artifact_warnings", [])]
                lines += ["```text", s.log[-6000:].strip(), "```"]
        return "\n".join(lines) + "\n"


def _first_line(text: str) -> str:
    return text.strip().splitlines()[0] if text.strip() else ""


def run(design_path: str | Path, workdir: str | Path, only: list[str] | None = None,
        echo=None, *, no_cache: bool = False, cache_dir: str | Path | None = None) -> Report:
    """Run every applicable step on `design_path`; `workdir` keeps the tools' files."""
    work = Path(workdir).resolve()
    work.mkdir(parents=True, exist_ok=True)
    # The tools use fixed filenames. Even an uncached run must cooperate so
    # another run cannot read or cache its intermediate files by accident.
    with (work / "check.lock").open("a+b") as lock:
        if os.name == "nt":
            import msvcrt
            lock.seek(0)
            while True:
                try:
                    msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
                    break
                except OSError as exc:
                    if exc.errno != errno.EACCES:
                        raise
                    time.sleep(0.1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX)
        return _run(design_path, work, only, echo, no_cache, cache_dir)


def _run(design_path: str | Path, work: Path, only, echo, no_cache, cache_dir) -> Report:
    design = config.load(design_path)
    opts = design.check
    skip = set(opts.get("skip", []))
    cache_enabled = not no_cache and opts.get("cache", True)
    report_tools = ("yosys", "iverilog", "lake", "pono")
    versions = tools.versions(cache.TOOL_NAMES if cache_enabled else report_tools)
    report = Report(str(design_path), design.top,
                    started=datetime.datetime.now().isoformat(timespec="seconds"),
                    tools={name: versions.get(name) for name in report_tools}, cache_enabled=cache_enabled)
    echo_lock = Lock()

    def say(message: str) -> None:
        if echo is not None:
            with echo_lock:
                echo(message)

    def step(name: str, fn) -> Step:
        if only and name not in only and name not in ("inventory", "model"):
            s = Step(name, SKIP, "not selected")
        elif name in skip:
            s = Step(name, SKIP, "[check] skip")
        else:
            say(f"... {name}")
            t0 = time.monotonic()
            try:
                s = fn()
            except ASIClibError as exc:
                s = Step(name, ERROR, _first_line(str(exc)), log=str(exc))
            except TimeoutExpired as exc:
                s = Step(name, ERROR, f"tool timed out after {exc.timeout:g} seconds",
                         log=tools.timeout_log(exc))
            except Exception as exc:  # a tool crash or a bug: report it, keep going
                s = Step(name, ERROR, f"{type(exc).__name__}: {_first_line(str(exc))}",
                         log=traceback.format_exc())
            s.seconds = s.seconds or time.monotonic() - t0
        say(f"  {s.status:5} {name:10} {s.summary}")
        return s

    from asiclib import ir, yosys
    from asiclib.inventory import inventory
    from asiclib.yosys import elaborate
    state: dict = {}
    warn_lock = Lock()

    def warn(messages: list[str]) -> None:
        with warn_lock:
            report.warnings.extend(m for m in messages if m not in report.warnings)

    def has_blackboxes() -> bool:
        model = state.get("model")
        return bool(design.blackboxes or (model is not None and model.blackboxes))

    def unreset_warnings(model) -> list[str]:
        """Registers that start at the model's power-on 0 with neither a reset
        (the `reset` step's untrusted analysis, when `[reset]` is declared) nor
        a Verilog `initial` value. A warning, never a failure."""
        from asiclib import reset_check
        if not design.reset:
            return reset_check.unreset_init_warnings(model)
        try:
            reset = reset_check.find_reset(model, design)
            analysis = reset_check.analyse(model, reset, design.reset_active_low,
                                           opts.get("reset_cycles", 2))
        except Exception:  # the reset step reports a bad [reset] port or analysis failure
            return []
        return reset_check.unreset_init_warnings(model, analysis)

    def do_inventory() -> Step:
        net = elaborate(replace(design, cuts=[]), work / "yosys")
        state["net"] = net
        report.digest = net.digest
        digest_fn = getattr(yosys, "inputs_digest", None)
        if digest_fn is not None:
            try:
                report.inputs_digest = digest_fn(design, design_path)
            except (OSError, ASIClibError) as exc:  # a missing input: its own step reports it
                warn([f"inputs_sha256 not computed: {_first_line(str(exc))}"])
        inv = inventory(net, design)
        (work / "inventory.txt").write_text(inv.render() + "\n", encoding="utf-8")
        if inv.issues:
            return Step("inventory", FAIL, f"{len(inv.issues)} constructs not modelled: {inv.issues[0]}",
                        log="\n".join(inv.issues_with_origins()))
        m = inv.modules[0]
        bbs = inv.declared_blackboxes
        extra = ""
        if bbs:
            n = sum(bbs.values())
            extra = (f", {n} declared blackbox instance{'s' if n != 1 else ''}: "
                     + ", ".join(f"{k} x{v}" for k, v in bbs.items()))
        return Step("inventory", PASS, f"every cell kind modelled ({m.register_bits} register bits, "
                                       f"{len(m.memories)} memories{extra})")

    def do_model() -> Step:
        model = ir.build(state["net"], design)
        state["model"] = model
        warn(unreset_warnings(model))
        return Step("model", PASS, f"{len(model.inputs)} inputs, {len(model.states)} registers, "
                                   f"{len(model.memories)} memories, {len(model.nodes)} nodes")

    def do_difftest() -> Step:
        if has_blackboxes():
            return Step("difftest", SKIP, "not supported with declared blackboxes")
        from asiclib import difftest
        r = difftest.difftest(design, state["model"], opts.get("cycles", 500), opts.get("seed", 1),
                              work / "difftest", opts.get("reset_cycles", 2))
        return Step("difftest", PASS if r.ok else FAIL, r.render().splitlines()[0], log=r.render(),
                    details=artifacts(r))

    def do_rtl_equiv() -> Step:
        from asiclib import rtl_equiv
        r = rtl_equiv.prove(design, state["model"], work / "rtl_equiv", opts.get("timeout", 600))
        if r.status == "skipped":
            return Step("rtl_equiv", SKIP, r.summary, r.seconds, r.log)
        return Step("rtl_equiv", PASS if r.ok else FAIL, r.summary, r.seconds, r.log)

    def do_reset() -> Step:
        if not design.reset:
            return Step("reset", SKIP, "no [reset] declared")
        from asiclib import reset_check
        r = reset_check.prove(state["model"], design, work / "reset", opts.get("reset_cycles", 2))
        axioms = r.axioms if (r.ok and r.analysis.reset_bits) else None
        return Step("reset", PASS if r.ok else FAIL, r.summary(), r.seconds,
                    "" if r.ok else r.render(), axioms=axioms)

    def artifacts(r) -> dict | None:
        """Untrusted debug artifacts (waveform, replay testbench) of a failed result."""
        out = {k: getattr(r, k, None) for k in ("vcd_path", "testbench_path")}
        out = {k: v for k, v in out.items() if v}
        if getattr(r, "artifact_warnings", None):
            out["artifact_warnings"] = list(r.artifact_warnings)
        # proof diagnostics: which assertions failed (and where), and the
        # per-assertion non-vacuity audit's dead / unwitnessed assertions
        for key in ("failing_assertions", "dead_assertions", "unwitnessed_assertions"):
            if getattr(r, key, None):
                out[key] = list(getattr(r, key))
        if getattr(r, "fail_cycle", None) is not None:
            out["fail_cycle"] = r.fail_cycle
        if getattr(r, "vacuity", ""):
            out["vacuity"] = r.vacuity
        return out or None

    def proof_step(name: str, model, rtl_design=None) -> Step:
        from asiclib import invariant
        r = invariant.prove(model, work / name, opts.get("timeout", 600), design=rtl_design)
        n = len(model.asserts())
        a = len(model.assumes())
        what = f"{n} assertions" + (f" under {a} assumptions" if a else "")
        summary = {"proved": f"PROVED on every cycle: {what} (invariant from {r.engine}, re-proved in Lean)",
                   "refuted": f"REFUTED: an assertion fails ({what}); counterexample in the log",
                   "unknown": f"UNKNOWN: no invariant or counterexample within the timeout ({what})",
                   "vacuous": f"VACUOUS: {r.vacuity or 'assertions are vacuously satisfied'} ({what})",
                   "lean-failed": "LEAN FAILED: the invariant did not re-prove (a bug: please report)"}[r.status]
        return Step(name, PASS if r.ok else (ERROR if r.status == "unknown" else FAIL),
                    summary, log=r.log, axioms=r.axioms if r.ok else None, details=artifacts(r))

    def do_prove() -> Step:
        model = state["model"]
        if not model.asserts():
            return Step("prove", SKIP, "the design has no embedded assertions")
        return proof_step("prove", model, design)

    def do_covers() -> Step:
        """Bounded search for a witness of each embedded cover. Witnesses are
        untrusted debug output; a cover not reached within the bound is a
        warning (possibly dead logic or an over-strong assumption), not a failure."""
        model = state["model"]
        if not any(c.flavor == "cover" for c in model.checks):
            return Step("covers", SKIP, "the design has no embedded covers")
        from asiclib import cover
        bound = opts.get("cover_bound", cover.DEFAULT_BOUND)
        results = cover.run(model, work / "covers", bound)
        log = "\n".join(r.render() for r in results)
        details = {"covers": [r.as_dict() for r in results]}
        reached = sum(r.status == "reached" for r in results)
        errors = [r for r in results if r.status == "error"]
        unreached = [r for r in results if r.status == "unreached"]
        if errors:
            return Step("covers", ERROR, f"{len(errors)} of {len(results)} cover searches failed: "
                        f"{_first_line(errors[0].error or '')}", log=log, details=details)
        return Step("covers", PASS, f"{reached} of {len(results)} covers reached within {bound} cycles "
                    f"(untrusted witnesses{'; unreached covers are warnings' if unreached else ''})",
                    log=log, details=details)

    def do_safety() -> Step:
        """Generic obligations nobody wrote (memory address range, unique-case
        one-hot selects, FSM reachability and deadlock), on the flat model."""
        from asiclib import safety
        r = safety.run(state["model"], work / "safety", netlist=state["net"], design=design)
        status = {"PASS": PASS, "SKIP": SKIP, "FAIL": FAIL, "ERROR": ERROR}[r.status]
        return Step("safety", status, r.summary(), r.seconds, (r.render() + "\n" + r.log).strip(),
                    details={"safety": r.as_dict()})

    def do_interfaces() -> Step:
        if not design.interfaces:
            return Step("interfaces", SKIP, "no [interfaces] declared")
        from asiclib import protocols
        wrapped = protocols.wrap(design, state["net"], design.interfaces, work / "interfaces")
        model = ir.build(elaborate(wrapped, work / "interfaces" / "yosys"), wrapped)
        if not model.asserts():
            return Step("interfaces", SKIP, "the declared roles only supply assumptions")
        s = proof_step("interfaces", model, wrapped)
        names = ", ".join(f"{i.name} ({i.protocol} {i.role})" for i in design.interfaces)
        s.summary = f"{names}: {s.summary}"
        return s

    def do_cuts() -> Step:
        if not design.cuts:
            return Step("cuts", SKIP, "no [cuts] declared")
        from asiclib import cuts
        r = cuts.prove(design, work / "cuts", flat_net=state["net"])
        return Step("cuts", PASS if r.ok else FAIL, _first_line(r.render()), r.seconds, r.log,
                    axioms=r.axioms if r.ok else None)

    def do_netlist() -> Step:
        if not design.netlist:
            return Step("netlist", SKIP, "no [netlist] declared")
        from asiclib import netlist_eq
        matches, r = netlist_eq.prove(design, work / "netlist")
        return Step("netlist", PASS if r.ok else FAIL,
                    f"{len(matches)} flops matched; " + _first_line(r.render()), r.seconds,
                    "\n\n".join(part for part in (r.notes, r.log) if part),
                    axioms=r.axioms if r.ok else None)

    def do_equiv() -> Step:
        others = opts.get("equiv", [])
        if not others:
            return Step("equiv", SKIP, "no [check] equiv designs")
        from asiclib import revision
        results = []
        for other in others:
            r = revision.prove(design, config.load(other), work / "equiv" / Path(other).stem,
                               Path(design_path).stem, Path(other).stem)
            results.append(r)
        ok = all(r.ok for r in results)
        axioms = sorted({ax for r in results for ax in r.axioms}) if ok else None
        return Step("equiv", PASS if ok else FAIL, "; ".join(_first_line(r.render()) for r in results),
                    log="\n\n".join(r.render() for r in results), axioms=axioms)

    def do_spec() -> Step:
        if not design.spec:
            return Step("spec", SKIP, "no [spec] declared")
        from asiclib import spec_check
        r = spec_check.prove(state["model"], design, work / "spec", opts.get("timeout", 600))
        return Step("spec", PASS if r.ok else FAIL, f"{r.theorem}: {r.summary}", r.seconds,
                    r.log, axioms=r.axioms if r.ok else None)

    for name, fn in (("inventory", do_inventory), ("model", do_model)):
        result = step(name, fn)
        report.steps.append(result)
        if result.status != PASS:
            return report
    post_model = (("difftest", do_difftest), ("rtl_equiv", do_rtl_equiv),
                  ("reset", do_reset), ("prove", do_prove), ("covers", do_covers),
                  ("safety", do_safety), ("interfaces", do_interfaces),
                  ("cuts", do_cuts), ("netlist", do_netlist), ("equiv", do_equiv), ("spec", do_spec))

    def cache_context(inputs_digest: str) -> dict | None:
        try:
            return cache.context(design, design_path, work, inputs_digest, __version__, versions)
        except (OSError, ASIClibError, ValueError):
            return None  # Run normally unless all cache inputs are known.

    def equiv_inputs() -> list | None:
        try:
            return cache.revision_inputs(design, work)
        except (OSError, ASIClibError, ValueError):
            return None  # The equiv step will report the bad input itself.

    common = cache_context(report.inputs_digest) if cache_enabled and report.inputs_digest else None
    result_cache = cache.ResultCache(cache.directory(work, cache_dir)) if common is not None else None
    revisions = equiv_inputs() if result_cache is not None and (not only or "equiv" in only) else None

    def post_step(name: str, fn) -> tuple[Step, str | None]:
        if (result_cache is None or (only and name not in only) or name in skip
                or (name == "equiv" and revisions is None)):
            return step(name, fn), None
        key = result_cache.key(common, name, revisions if name == "equiv" else None)
        hit = result_cache.read(key, name)
        if hit is not None:
            result = Step(**hit)
            result.details = (result.details or {}) | {"cached": True, "cache_key": key,
                                                        "cached_seconds": round(result.seconds, 2)}
            result.seconds = 0.0
            say(f"  {result.status:5} {name:10} {result.summary}  [cached]")
            return result, None
        result = step(name, fn)
        return result, key if cache.reusable(name, result.status, result.summary) else None

    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        futures = [pool.submit(post_step, name, fn) for name, fn in post_model]
        completed = [future.result() for future in futures]
    for result, key in completed:
        report.steps.append(result)
        if result.name == "covers":
            warn([f"cover {r['name']} ({r['origin']}) not reached within {r['bound']} cycles"
                  for r in (result.details or {}).get("covers", []) if r["status"] == "unreached"])
        if result.name == "safety":
            found = (result.details or {}).get("safety", {})
            warn([f"safety: {o['name']}: {o['status']}" + (f" ({o['origin']})" if o.get("origin") else "")
                  for kind in ("memory", "pmux", "fsm_reach", "fsm_deadlock")
                  for o in found.get(kind, []) if o.get("warning")])
    writes = [(result, key) for result, key in completed if key is not None]
    if writes:
        try:
            current = yosys.inputs_digest(design, design_path)
        except (OSError, ASIClibError, ValueError):
            current = ""
        # Keep the original result for this invocation, but do not publish an
        # entry if the inputs changed while the tools were reading them.
        if current == report.inputs_digest and cache_context(current) == common:
            for result, key in writes:
                if result.name != "equiv" or equiv_inputs() == revisions:
                    result_cache.write(key, result.name, asdict(result), report.started)
    return report


def write(report: Report, out: Path) -> tuple[Path, Path]:
    out.mkdir(parents=True, exist_ok=True)
    j, m = out / "report.json", out / "report.md"
    j.write_text(json.dumps(report.to_json(), indent=2) + "\n", encoding="utf-8")
    m.write_text(report.markdown(), encoding="utf-8")
    return j, m
