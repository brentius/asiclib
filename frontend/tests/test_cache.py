"""Incremental checks reuse only results with the same verification inputs."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from subprocess import TimeoutExpired
from time import monotonic, sleep
from types import SimpleNamespace

import pytest

from asiclib import (
    check, cover, cuts, difftest, invariant, netlist_eq, protocols, reset_check,
    revision, rtl_equiv, safety, spec_check, tools, yosys,
)
from asiclib.cli import main
from asiclib.netlist import Netlist


@pytest.fixture
def project(tmp_path, monkeypatch):
    files = {
        "design.toml": '''[design]
top = "t"
sources = ["t.v"]
[reset]
port = "a"
[check]
equiv = ["other.toml"]
[cuts]
modules = ["child"]
[netlist]
sources = ["net.v"]
liberty = ["cells.lib"]
[spec]
file = "Spec.lean"
theorem = "Spec.ok"
[interfaces.out]
protocol = "valid_ready"
role = "source"
valid = "q"
ready = "a"
data = ["q"]
''',
        "other.toml": '[design]\ntop = "t"\nsources = ["other.v"]\n',
        "t.v": '`include "header.vh"\nmodule t(input a, output q); assign q = a; endmodule\n',
        "header.vh": "// header\n",
        "other.v": "// comparison RTL\n",
        "net.v": "// gate netlist\n",
        "cells.lib": "/* liberty */\n",
        "Spec.lean": "-- specification\n",
        "lakefile.toml": 'name = "asiclib"\n',
        "lake-manifest.json": '{"packages": []}\n',
        "lean-toolchain": "leanprover/lean4:v4.35.0\n",
        "lean/ASIClib.lean": "-- library\n",
    }
    (tmp_path / "lean").mkdir()
    for name, contents in files.items():
        (tmp_path / name).write_text(contents, encoding="utf-8")

    data = {"modules": {"t": {
        "ports": {"a": {"direction": "input", "bits": [2]},
                  "q": {"direction": "output", "bits": [2]}},
        "cells": {c: {"type": f"${c}", "connections": {"EN": ["1"], "A": [2]}}
                  for c in ("assert", "cover")},
    }}}
    monkeypatch.setattr(yosys, "elaborate", lambda *_: Netlist.from_json(data, top="t"))
    monkeypatch.setattr(tools, "find", lambda _: None)
    monkeypatch.setattr(tools, "version", lambda name: f"{name} test version")
    monkeypatch.setattr(tools, "lean_root", lambda: tmp_path)

    result = SimpleNamespace(ok=True, status="proved", render=lambda: "proved\nfull output",
                             summary="proved", seconds=1.25, log="full output", notes="notes",
                             theorem="Spec.ok", axioms=["propext"])
    calls = []

    def fake(name, value):
        def run(*args, **kwargs):
            calls.append(name)
            return value
        return run

    monkeypatch.setattr(difftest, "difftest", fake("difftest", result))
    monkeypatch.setattr(rtl_equiv, "prove", fake("rtl_equiv", result))
    monkeypatch.setattr(reset_check, "prove", fake("reset", SimpleNamespace(
        ok=True, analysis=SimpleNamespace(reset_bits=1), axioms=[], seconds=0.5, summary=lambda: "reset proved")))
    monkeypatch.setattr(invariant, "prove", fake("invariant", SimpleNamespace(
        ok=True, status="proved", engine="pdr", vacuity=None, log="invariant log", axioms=["Quot.sound"])))
    monkeypatch.setattr(cover, "run", fake("covers", [cover.CoverResult("one", "t.v:1", "unreached", 40)]))
    monkeypatch.setattr(safety, "run", fake("safety", SimpleNamespace(
        status="PASS", seconds=0.75, log="", summary=lambda: "1 of 1 obligations proved",
        render=lambda: "SAFETY PASS", as_dict=lambda: {"status": "PASS", "memory": []})))
    monkeypatch.setattr(protocols, "wrap", lambda design, *_: design)
    monkeypatch.setattr(cuts, "prove", fake("cuts", result))
    monkeypatch.setattr(netlist_eq, "prove", fake("netlist", ([], result)))
    monkeypatch.setattr(revision, "prove", fake("equiv", result))
    monkeypatch.setattr(spec_check, "prove", fake("spec", result))
    return SimpleNamespace(root=tmp_path, design=tmp_path / "design.toml", work=tmp_path / ".asiclib", calls=calls)


def test_all_post_model_pass_steps_hit(project):
    cold = check.run(project.design, project.work).to_json()
    assert all(step["status"] == "PASS" for step in cold["steps"]), cold
    project.calls.clear()
    warm = check.run(project.design, project.work).to_json()
    assert warm["cache_enabled"] is True
    assert project.calls == []
    assert warm["warnings"] == cold["warnings"] == ["cover one (t.v:1) not reached within 40 cycles"]
    assert all("cached" not in step for step in warm["steps"][:2])
    for original, hit in zip(cold["steps"][2:], warm["steps"][2:], strict=True):
        assert hit["cached"] is True
        assert len(hit["cache_key"]) == 64
        assert hit["cached_seconds"] == original["seconds"]
        assert hit["seconds"] == 0
        assert {k: v for k, v in hit.items() if k not in {"cached", "cached_seconds", "cache_key"}} == {
            **original, "seconds": 0,
        }


@pytest.mark.parametrize(("name", "extra", "step"), [
    ("t.v", "\n// RTL changed", "difftest"),
    ("header.vh", "\n// include changed", "difftest"),
    ("design.toml", "\n# config changed", "difftest"),
    ("design.toml", "\ncycles = 12", "difftest"),
    ("cells.lib", "\n/* liberty changed */", "netlist"),
    ("net.v", "\n// gates changed", "netlist"),
    ("other.v", "\n// comparison changed", "equiv"),
    ("Spec.lean", "\n-- spec changed", "spec"),
    ("lean/ASIClib.lean", "\n-- library changed", "spec"),
    ("lean-toolchain", "\n", "spec"),
    ("lakefile.toml", "\n# package changed", "spec"),
    ("lake-manifest.json", "\n", "spec"),
])
def test_changed_file_misses(project, name, extra, step):
    assert check.run(project.design, project.work, [step]).ok
    target = project.root / name
    original = target.read_text(encoding="utf-8")
    if extra == "\ncycles = 12":
        original = original.replace("[check]", "[check]" + extra)
    else:
        original += extra
    target.write_text(original, encoding="utf-8")
    project.calls.clear()
    report = check.run(project.design, project.work, [step]).to_json()
    assert report["ok"]
    assert project.calls == [step]
    assert all("cached" not in s for s in report["steps"])


def test_tool_version_change_misses(project, monkeypatch):
    assert check.run(project.design, project.work, ["prove"]).ok
    monkeypatch.setattr(tools, "version", lambda name: f"{name} test version" if name != "yosys-abc" else "new ABC")
    project.calls.clear()
    assert check.run(project.design, project.work, ["prove"]).ok
    assert project.calls == ["invariant"]


def test_replaced_binary_with_same_version_misses(project, monkeypatch):
    executable = project.root / "pono.exe"
    executable.write_bytes(b"first installed version")
    monkeypatch.setattr(tools, "find", lambda name: executable if name == "pono" else None)
    assert check.run(project.design, project.work, ["prove"]).ok
    executable.write_bytes(b"replacement build")
    project.calls.clear()
    assert check.run(project.design, project.work, ["prove"]).ok
    assert project.calls == ["invariant"]


def test_runtime_file_dependency_disables_reuse(project):
    with (project.root / "t.v").open("a", encoding="utf-8") as f:
        f.write('\ninitial $readmemh("data.mem", mem);\n')
    for _ in range(2):
        assert check.run(project.design, project.work, ["difftest"]).ok
    assert project.calls == ["difftest", "difftest"]


def test_shared_workdir_does_not_run_the_same_step_concurrently(project, monkeypatch):
    original = difftest.difftest

    def slow(*args):
        sleep(0.2)
        return original(*args)

    monkeypatch.setattr(difftest, "difftest", slow)
    with ThreadPoolExecutor(max_workers=2) as pool:
        runs = [pool.submit(check.run, project.design, project.work, ["difftest"]) for _ in range(2)]
    assert all(run.result().ok for run in runs)
    assert project.calls == ["difftest"]


def test_input_edit_during_proof_prevents_cache_write(project, monkeypatch):
    original = difftest.difftest

    def edit(*args):
        with (project.root / "t.v").open("a", encoding="utf-8") as f:
            f.write("\n// edited during check\n")
        return original(*args)

    monkeypatch.setattr(difftest, "difftest", edit)
    assert check.run(project.design, project.work, ["difftest"]).ok
    assert not list((project.work / "cache").glob("*.json"))


def test_tool_dependent_skip_is_retried(project, monkeypatch):
    def skipped(*args):
        project.calls.append("rtl_equiv")
        return SimpleNamespace(status="skipped", summary="unavailable exporter", seconds=0.1, log="")

    monkeypatch.setattr(rtl_equiv, "prove", skipped)
    for _ in range(2):
        report = check.run(project.design, project.work, ["rtl_equiv"]).to_json()
        assert report["steps"][3]["status"] == "SKIP"
        assert "cached" not in report["steps"][3]
    assert project.calls == ["rtl_equiv", "rtl_equiv"]


@pytest.mark.parametrize("outcome", ["FAIL", "ERROR"])
def test_unsuccessful_steps_are_retried(project, monkeypatch, outcome):
    def fail(*args):
        project.calls.append("difftest")
        if outcome == "ERROR":
            raise TimeoutExpired("iverilog", 1)
        return SimpleNamespace(ok=False, render=lambda: "failed")

    monkeypatch.setattr(difftest, "difftest", fail)
    for _ in range(2):
        report = check.run(project.design, project.work, ["difftest"])
        assert report.steps[2].status == outcome
    assert project.calls == ["difftest", "difftest"]
    assert not list((project.work / "cache").glob("*.json"))


def test_no_cache_bypasses_reads_and_writes(project, capsys):
    args = ["check", str(project.design), "--only", "difftest", "--json", "--no-cache"]
    assert main(args) == 0
    assert not (project.work / "cache").exists()
    assert json.loads(capsys.readouterr().out)["cache_enabled"] is False
    assert check.run(project.design, project.work, ["difftest"]).ok
    [entry] = (project.work / "cache").glob("*.json")
    before = entry.read_bytes()
    assert main(args) == 0
    assert entry.read_bytes() == before
    assert project.calls == ["difftest"] * 3


def test_config_can_disable_cache(project):
    text = project.design.read_text(encoding="utf-8").replace("[check]", "[check]\ncache = false")
    project.design.write_text(text, encoding="utf-8")
    for _ in range(2):
        report = check.run(project.design, project.work, ["difftest"]).to_json()
        assert report["cache_enabled"] is False
    assert project.calls == ["difftest", "difftest"]
    assert not (project.work / "cache").exists()


def test_corrupt_entry_is_replaced_and_cli_can_clear_it(project, capsys):
    custom = project.root / "reused"
    assert check.run(project.design, project.work, ["difftest"], cache_dir=custom).ok
    [entry] = custom.glob("*.json")
    entry.write_text('{"broken":', encoding="utf-8")
    assert check.run(project.design, project.work, ["difftest"], cache_dir=custom).ok
    assert project.calls == ["difftest", "difftest"]
    assert json.loads(entry.read_text(encoding="utf-8"))
    assert main(["cache", "info", "--cache-dir", str(custom)]) == 0
    assert "1 entries" in capsys.readouterr().out
    assert main(["cache", "clear", "--cache-dir", str(custom)]) == 0
    assert not list(custom.glob("*.json"))
    assert main(["cache", "clear", "--workdir", str(project.work)]) == 0


def test_rr_arbiter_full_check_warm_reuses_all_results(tmp_path):
    names = ("yosys", "iverilog", "vvp", "lake", "pono")
    missing = [name for name in names if tools.find(name) is None]
    if missing:
        pytest.skip(f"missing tools: {', '.join(missing)}")
    design = Path(__file__).resolve().parents[2] / "examples" / "rr_arbiter" / "design.toml"
    start = monotonic()
    cold = check.run(design, tmp_path).to_json()
    cold_seconds = monotonic() - start
    start = monotonic()
    warm = check.run(design, tmp_path).to_json()
    warm_seconds = monotonic() - start
    print(f"rr_arbiter check: cold {cold_seconds:.3f} s, warm {warm_seconds:.3f} s")
    assert cold["ok"], cold
    assert warm["ok"], warm
    assert all(step.get("cached") for step in warm["steps"][2:]), warm
    assert warm_seconds < cold_seconds * 0.75
