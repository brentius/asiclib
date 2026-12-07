"""The CI-facing check contract, exercised without external tools."""

import json
from subprocess import TimeoutExpired

import pytest

from asiclib import invariant, netlist_eq, rtl_equiv, spec_check, tools, yosys
from asiclib.cli import main
from asiclib.netlist import Netlist


@pytest.fixture
def design_file(tmp_path):
    (tmp_path / "t.v").write_text("module t(input a, output q); assign q = a; endmodule\n",
                                  encoding="utf-8")
    path = tmp_path / "design.toml"
    path.write_text('[design]\ntop = "t"\nsources = ["t.v"]\n', encoding="utf-8")
    return path


@pytest.fixture
def net(monkeypatch):
    data = {"modules": {"t": {"ports": {
        "a": {"direction": "input", "bits": [2]},
        "q": {"direction": "output", "bits": [2]},
    }}}}
    netlist = Netlist.from_json(data, top="t", digest="a" * 64)
    monkeypatch.setattr(yosys, "elaborate", lambda *_: netlist)
    monkeypatch.setattr(tools, "version", lambda name: "Yosys test" if name == "yosys" else None)
    return data


def test_check_json_report_and_step_selection(design_file, net, tmp_path, capsys):
    with design_file.open("a", encoding="utf-8") as f:
        f.write('\n[check]\nskip = ["reset"]\n')
    out = tmp_path / "reports"
    assert main(["check", str(design_file), "--only", "reset", "--only", "netlist",
                 "--report", str(out), "--json"]) == 0
    captured = capsys.readouterr()
    report = json.loads(captured.out)
    assert captured.err == ""
    assert report == json.loads((out / "report.json").read_text(encoding="utf-8"))
    assert report["ok"] is True
    assert report["design"] == str(design_file) and report["top"] == "t"
    assert report["asiclib"] and report["started"]
    assert report["source_sha256"] == "a" * 64
    assert report["tools"] == {"yosys": "Yosys test", "iverilog": None, "lake": None, "pono": None}
    steps = report["steps"]
    assert [(s["name"], s["status"]) for s in steps] == [
        ("inventory", "PASS"), ("model", "PASS"), ("difftest", "SKIP"),
        ("rtl_equiv", "SKIP"), ("reset", "SKIP"), ("prove", "SKIP"), ("interfaces", "SKIP"),
        ("cuts", "SKIP"), ("netlist", "SKIP"), ("equiv", "SKIP"), ("spec", "SKIP"),
    ]
    assert [steps[i]["summary"] for i in (2, 3, 4, 8, 10)] == [
        "not selected", "not selected", "[check] skip", "no [netlist] declared", "not selected",
    ]
    assert all(isinstance(s["summary"], str) and isinstance(s["log"], str)
               and isinstance(s["seconds"], (int, float)) for s in steps)
    assert (out / "report.md").is_file()
    assert (tmp_path / ".asiclib" / "inventory.txt").is_file()


def test_unsupported_cell_stops_at_inventory(design_file, net, monkeypatch, tmp_path, capsys):
    net["modules"]["t"]["cells"] = {"ff": {"type": "$dffsr"}}
    monkeypatch.setattr(yosys, "elaborate", lambda *_: Netlist.from_json(net, top="t"))
    work = tmp_path / "work"
    assert main(["check", str(design_file), "--json", "--workdir", str(work)]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report["ok"] is False
    assert [(s["name"], s["status"]) for s in report["steps"]] == [("inventory", "FAIL")]
    assert "$dffsr" in report["steps"][0]["log"]
    assert (work / "report" / "report.json").is_file()


def test_proof_timeout_reports_partial_output(design_file, net, monkeypatch, capsys):
    with design_file.open("a", encoding="utf-8") as f:
        f.write('\n[netlist]\nsources = ["t.v"]\nliberty = ["demo.lib"]\n')
    design_file.with_name("demo.lib").touch()

    def time_out(*args):
        raise TimeoutExpired(["lean", "GlCheck.lean"], 0.5, output=b"Lean proof progress\n")

    monkeypatch.setattr(netlist_eq, "prove", time_out)
    assert main(["check", str(design_file), "--only", "netlist", "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    step = next(s for s in report["steps"] if s["name"] == "netlist")
    assert report["ok"] is False
    assert step["status"] == "ERROR"
    assert "timed out" in step["summary"] and "0.5" in step["summary"]
    assert step["log"].splitlines()[-1] == "Lean proof progress"
    assert report["steps"][-2]["name"] == "equiv"
    assert report["steps"][-1]["name"] == "spec"
    out = design_file.parent / ".asiclib" / "report"
    assert report == json.loads((out / "report.json").read_text(encoding="utf-8"))
    assert "Lean proof progress" in (out / "report.md").read_text(encoding="utf-8")


@pytest.mark.parametrize(("config", "message"), [
    ('[reset]\nportt = "rst"\n', "unknown key 'portt'"),
    ('[netlist]\nsource = ["t.v"]\n', "unknown key 'source'"),
    ('[netlist]\nliberty = ["demo.lib"]\n', "needs both sources and liberty"),
    ('[check]\ncycles = 0\n', "cycles must be positive"),
    ('[check]\nreset_cycles = -1\n', "reset_cycles must be non-negative"),
    ('[check]\ntimeout = nan\n', "timeout must be finite and positive"),
    ('[check]\nseed = true\n', "seed has the wrong type"),
    ('[interfaces.banner]\nprotocol = []\n', "protocol must be one of"),
    ('[check]\nequiv = [1]\n', "equiv must be a list of non-empty strings"),
    ('[check]\nskip = ["inventory"]\n', "unknown steps"),
    ('[spec]\nfile = "t.v"\n', "needs `file` and `theorem`"),
    ('[spec]\nfile = "missing.lean"\ntheorem = "T.t"\n', "does not exist"),
    ('[spec]\nfile = "t.v"\ntheorem = "T.t"\nref_machine = "M"\n', "must appear together"),
    ('[spec]\nfile = "t.v"\ntheorem = "T.t"\npremise = "P"\n', "requires `ref_machine`"),
    ('[spec]\nfile = "t.v"\ntheorem = "T.t"\nref_machine = "M"\nref_init = "i"\nstatement = "True"\n',
     "mutually exclusive"),
])
def test_config_errors_exit_two(design_file, net, config, message, capsys):
    with design_file.open("a", encoding="utf-8") as f:
        f.write("\n" + config)
    out = design_file.parent / "reports"
    assert main(["check", str(design_file), "--only", "reset", "--report", str(out), "--json"]) == 2
    captured = capsys.readouterr()
    assert captured.out == ""
    assert message in captured.err
    assert not out.exists()


def test_invalid_step_exits_two(design_file, capsys):
    with pytest.raises(SystemExit) as err:
        main(["check", str(design_file), "--only", "inventory", "--json"])
    assert err.value.code == 2
    assert "invalid choice" in capsys.readouterr().err


def test_unwritable_report_location_exits_two(design_file, net, tmp_path, capsys):
    out = tmp_path / "existing-file"
    out.touch()
    assert main(["check", str(design_file), "--only", "reset", "--report", str(out), "--json"]) == 2
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "could not write check reports" in captured.err


def test_only_rtl_equiv_and_spec_with_axioms_in_report(design_file, net, monkeypatch, tmp_path, capsys):
    spec_file = tmp_path / "Spec.lean"
    spec_file.write_text("-- spec placeholder\n", encoding="utf-8")
    with design_file.open("a", encoding="utf-8") as f:
        f.write('\n[spec]\nfile = "Spec.lean"\ntheorem = "Spec.ok"\n')
    monkeypatch.setattr(
        rtl_equiv, "prove",
        lambda design, model, work, timeout=600: rtl_equiv.RtlEquivResult(
            True, "proved", 1, 0, False, False, 0.1, "1 outputs, 0 states"))
    monkeypatch.setattr(
        spec_check, "prove",
        lambda model, design, work, timeout=600: spec_check.SpecResult(
            True, "Spec.ok", ["Quot.sound", "propext"], False, 0.2, "pure kernel, axioms [Quot.sound, propext]"))
    out = tmp_path / "reports"
    assert main(["check", str(design_file), "--only", "rtl_equiv", "--only", "spec",
                 "--report", str(out), "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["ok"] is True
    by = {s["name"]: s for s in report["steps"]}
    assert by["rtl_equiv"]["status"] == "PASS"
    assert "axioms" not in by["rtl_equiv"]
    assert by["spec"]["status"] == "PASS"
    assert by["spec"]["axioms"] == ["Quot.sound", "propext"]
    assert "Proof axioms" in (out / "report.md").read_text(encoding="utf-8")


def test_vacuous_prove_fails_check(design_file, monkeypatch, tmp_path, capsys):
    data = {"modules": {"t": {
        "ports": {"a": {"direction": "input", "bits": [2]}, "q": {"direction": "output", "bits": [2]}},
        "cells": {"chk": {"type": "$assert", "connections": {"EN": ["0"], "A": ["0"]}}},
    }}}
    netlist = Netlist.from_json(data, top="t", digest="b" * 64)
    monkeypatch.setattr(yosys, "elaborate", lambda *_: netlist)
    monkeypatch.setattr(tools, "version", lambda *_: None)
    monkeypatch.setattr(
        invariant, "prove",
        lambda model, work, timeout=600: invariant.ProveResult(
            "vacuous", "mbic3", None, None, 0.1, "constant-0 enable", vacuity="constant-0 enable"))
    assert main(["check", str(design_file), "--only", "prove", "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report["ok"] is False
    step = next(s for s in report["steps"] if s["name"] == "prove")
    assert step["status"] == "FAIL"
    assert step["summary"].startswith("VACUOUS:")
