"""`asiclib check`: every step that applies to a design, one report.

The workflow for a design.toml:

1. **inventory**: the fixed Yosys recipe; is every cell kind modelled? If not,
   the report lists what is missing and stops.
2. **model**: build the model representation used by the Lean emitter.
3. **difftest**: the model against iverilog on random stimulus.
4. **rtl_equiv**: the Lean definitions against independently elaborated RTL.
5. **reset**: with the `[reset]` held active, every register bit whose next
   value is a constant reaches it within `[check] reset_cycles` cycles; each
   such constant is re-proved in Lean.
6. **prove**: the design's embedded `assert`s (IC3 invariant, re-proved in Lean),
   when it has any.
7. **interfaces**: the declared `[interfaces]` protocols, through the same flow.
8. **cuts**: `composed_eq_flat`, when the design declares `[cuts]`.
9. **netlist**: RTL ≡ gate-level netlist, when it declares `[netlist]`.
10. **equiv**: revision ≡ revision, for each `[check] equiv` design.
11. **spec**: the Lean theorem declared in `[spec]`.

After inventory and model pass, steps run concurrently and appear in this order.

Each step is PASS (a theorem the Lean kernel checked, or agreement with the
simulator), FAIL (a counterexample, a disagreement or a failed proof), SKIP (it
does not apply, or `[check] skip`), or ERROR (the tool could not run it). The
report records the source hash and tool versions with every result.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
import datetime
import json
import os
from pathlib import Path
from subprocess import TimeoutExpired
from threading import Lock
import time
import traceback

from asiclib import __version__, config, tools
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


@dataclass
class Report:
    design: str
    top: str
    digest: str = ""
    steps: list[Step] = field(default_factory=list)
    tools: dict[str, str | None] = field(default_factory=dict)
    started: str = ""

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
            steps.append(entry)
        return {"asiclib": __version__, "design": self.design, "top": self.top, "source_sha256": self.digest,
                "started": self.started, "ok": self.ok, "tools": self.tools, "steps": steps}

    def render(self) -> str:
        lines = [f"asiclib check {self.design}: {self.top} (sources sha256 {self.digest[:16]}...)"]
        for s in self.steps:
            lines.append(f"  {s.status:5} {s.name:10} {s.summary}" + (f"  [{s.seconds:.1f} s]" if s.seconds else ""))
        lines.append("ALL PASS" if self.ok else "NOT ALL PASS")
        return "\n".join(lines)

    def markdown(self) -> str:
        lines = [f"# ASIClib report: `{self.top}`", "",
                 f"- design: `{self.design}`", f"- sources sha256: `{self.digest}`",
                 f"- asiclib {__version__}, started {self.started}"]
        lines += [f"- {t}: {v or 'not found'}" for t, v in self.tools.items()]
        lines += ["", f"**{'All steps pass' if self.ok else 'Not all steps pass'}.**", "",
                  "| Step | Status | Result | Time |", "|---|---|---|---|"]
        for s in self.steps:
            lines.append(f"| {s.name} | {s.status} | {s.summary.replace('|', '/')} | {s.seconds:.1f} s |")
        audited = [s for s in self.steps if s.axioms is not None]
        if audited:
            lines += ["", "## Proof axioms", ""]
            for s in audited:
                ax = ", ".join(f"`{a}`" for a in s.axioms) if s.axioms else "none (pure kernel)"
                lines.append(f"- **{s.name}**: {ax}")
        for s in self.steps:
            if s.status in (FAIL, ERROR) and s.log:
                lines += ["", f"## {s.name}: {s.status}", "", "```text", s.log[-6000:].strip(), "```"]
        return "\n".join(lines) + "\n"


def _first_line(text: str) -> str:
    return text.strip().splitlines()[0] if text.strip() else ""


def run(design_path: str | Path, workdir: str | Path, only: list[str] | None = None,
        echo=None) -> Report:
    """Run every applicable step on `design_path`; `workdir` keeps the tools' files."""
    work = Path(workdir).resolve()
    work.mkdir(parents=True, exist_ok=True)
    design = config.load(design_path)
    opts = design.check
    skip = set(opts.get("skip", []))
    report = Report(str(design_path), design.top,
                    started=datetime.datetime.now().isoformat(timespec="seconds"),
                    tools=tools.versions(("yosys", "iverilog", "lake", "pono")))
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

    from asiclib import ir
    from asiclib.inventory import inventory
    from asiclib.yosys import elaborate
    state: dict = {}

    def do_inventory() -> Step:
        net = elaborate(replace(design, cuts=[]), work / "yosys")
        state["net"] = net
        report.digest = net.digest
        inv = inventory(net, design)
        (work / "inventory.txt").write_text(inv.render() + "\n", encoding="utf-8")
        if inv.issues:
            return Step("inventory", FAIL, f"{len(inv.issues)} constructs not modelled: {inv.issues[0]}",
                        log="\n".join(inv.issues))
        m = inv.modules[0]
        return Step("inventory", PASS, f"every cell kind modelled ({m.register_bits} register bits, "
                                       f"{len(m.memories)} memories)")

    def do_model() -> Step:
        model = ir.build(state["net"], design)
        state["model"] = model
        return Step("model", PASS, f"{len(model.inputs)} inputs, {len(model.states)} registers, "
                                   f"{len(model.memories)} memories, {len(model.nodes)} nodes")

    def do_difftest() -> Step:
        from asiclib import difftest
        r = difftest.difftest(design, state["model"], opts.get("cycles", 500), opts.get("seed", 1),
                              work / "difftest", opts.get("reset_cycles", 2))
        return Step("difftest", PASS if r.ok else FAIL, r.render().splitlines()[0], log=r.render())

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

    def proof_step(name: str, model) -> Step:
        from asiclib import invariant
        r = invariant.prove(model, work / name, opts.get("timeout", 600))
        n = len(model.asserts())
        a = len(model.assumes())
        what = f"{n} assertions" + (f" under {a} assumptions" if a else "")
        summary = {"proved": f"PROVED on every cycle: {what} (invariant from {r.engine}, re-proved in Lean)",
                   "refuted": f"REFUTED: an assertion fails ({what}); counterexample in the log",
                   "unknown": f"UNKNOWN: no invariant or counterexample within the timeout ({what})",
                   "vacuous": f"VACUOUS: {r.vacuity or 'assertions are vacuously satisfied'} ({what})",
                   "lean-failed": "LEAN FAILED: the invariant did not re-prove (a bug: please report)"}[r.status]
        return Step(name, PASS if r.ok else (ERROR if r.status == "unknown" else FAIL),
                    summary, log=r.log, axioms=r.axioms if r.ok else None)

    def do_prove() -> Step:
        model = state["model"]
        if not model.asserts():
            return Step("prove", SKIP, "the design has no embedded assertions")
        return proof_step("prove", model)

    def do_interfaces() -> Step:
        if not design.interfaces:
            return Step("interfaces", SKIP, "no [interfaces] declared")
        from asiclib import protocols
        wrapped = protocols.wrap(design, state["net"], design.interfaces, work / "interfaces")
        model = ir.build(elaborate(wrapped, work / "interfaces" / "yosys"), wrapped)
        if not model.asserts():
            return Step("interfaces", SKIP, "the declared roles only supply assumptions")
        s = proof_step("interfaces", model)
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
                  ("reset", do_reset), ("prove", do_prove), ("interfaces", do_interfaces),
                  ("cuts", do_cuts), ("netlist", do_netlist), ("equiv", do_equiv), ("spec", do_spec))
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        futures = [pool.submit(step, name, fn) for name, fn in post_model]
        report.steps.extend(future.result() for future in futures)
    return report


def write(report: Report, out: Path) -> tuple[Path, Path]:
    out.mkdir(parents=True, exist_ok=True)
    j, m = out / "report.json", out / "report.md"
    j.write_text(json.dumps(report.to_json(), indent=2) + "\n", encoding="utf-8")
    m.write_text(report.markdown(), encoding="utf-8")
    return j, m
