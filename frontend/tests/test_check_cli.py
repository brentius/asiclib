"""The CI-facing check contract, exercised without external tools."""

import json
from subprocess import TimeoutExpired
from types import SimpleNamespace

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
        ("rtl_equiv", "SKIP"), ("reset", "SKIP"), ("prove", "SKIP"), ("covers", "SKIP"), ("safety", "SKIP"),
        ("interfaces", "SKIP"), ("cuts", "SKIP"), ("netlist", "SKIP"), ("equiv", "SKIP"), ("spec", "SKIP"),
    ]
    assert [steps[i]["summary"] for i in (2, 3, 4, 10, 12)] == [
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
        lambda model, work, timeout=600, design=None: invariant.ProveResult(
            "vacuous", "mbic3", None, None, 0.1, "constant-0 enable", vacuity="constant-0 enable"))
    assert main(["check", str(design_file), "--only", "prove", "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report["ok"] is False
    step = next(s for s in report["steps"] if s["name"] == "prove")
    assert step["status"] == "FAIL"
    assert step["summary"].startswith("VACUOUS:")


def test_refuted_prove_reports_debug_artifacts(design_file, monkeypatch, tmp_path, capsys):
    data = {"modules": {"t": {
        "ports": {"a": {"direction": "input", "bits": [2]}, "q": {"direction": "output", "bits": [2]}},
        "cells": {"chk": {"type": "$assert", "connections": {"EN": ["1"], "A": [2]}}},
    }}}
    monkeypatch.setattr(yosys, "elaborate", lambda *_: Netlist.from_json(data, top="t", digest="b" * 64))
    monkeypatch.setattr(tools, "version", lambda *_: None)
    seen = {}

    def fake_prove(model, work, timeout=600, design=None):
        seen["design"] = design
        return invariant.ProveResult("refuted", "btormc", None, None, 0.1, "sat", vcd_path="w/cex.vcd",
                                     testbench_path="w/cex_tb.v", artifact_warnings=["replay note"])
    monkeypatch.setattr(invariant, "prove", fake_prove)
    out = tmp_path / "reports"
    assert main(["check", str(design_file), "--only", "prove", "--report", str(out), "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    step = next(s for s in report["steps"] if s["name"] == "prove")
    assert step["status"] == "FAIL"
    assert (step["vcd_path"], step["testbench_path"]) == ("w/cex.vcd", "w/cex_tb.v")
    assert step["artifact_warnings"] == ["replay note"]
    assert seen["design"] is not None and seen["design"].top == "t"
    md = (out / "report.md").read_text(encoding="utf-8")
    assert "waveform: `w/cex.vcd`" in md and "replay testbench: `w/cex_tb.v`" in md


def _bb_netlist(digest="c" * 64):
    """`t` instantiates the blackbox `bb`: `q = bb(a)`."""
    data = {"modules": {
        "t": {"ports": {"a": {"direction": "input", "bits": [2]},
                        "q": {"direction": "output", "bits": [3]}},
              "cells": {"u_bb": {"type": "bb", "connections": {"A": [2], "Y": [3]},
                                 "port_directions": {"A": "input", "Y": "output"}}}},
        "bb": {"attributes": {"blackbox": "00000000000000000000000000000001"},
               "ports": {"A": {"direction": "input", "bits": [2]},
                         "Y": {"direction": "output", "bits": [3]}}},
    }}
    return Netlist.from_json(data, top="t", digest=digest)


@pytest.fixture
def bb_design(design_file, monkeypatch):
    monkeypatch.setattr(yosys, "elaborate", lambda *_: _bb_netlist())
    monkeypatch.setattr(tools, "version", lambda *_: None)
    return design_file


def test_declared_blackbox_passes_inventory_and_runs_netlist(bb_design, monkeypatch, tmp_path, capsys):
    with bb_design.open("a", encoding="utf-8") as f:
        f.write('\n[blackboxes]\nmodules = ["bb"]\n'
                '\n[netlist]\nsources = ["t.v"]\nliberty = ["demo.lib"]\n')
    bb_design.with_name("demo.lib").touch()
    seen = {}

    def fake_netlist_prove(design, work):
        seen["blackboxes"] = list(design.blackboxes)
        r = SimpleNamespace(ok=True, render=lambda: "rtl_eq_netlist: PROVED", seconds=0.1,
                            notes="", log="", axioms=["propext"])
        return [], r

    monkeypatch.setattr(netlist_eq, "prove", fake_netlist_prove)
    out = tmp_path / "reports"
    assert main(["check", str(bb_design), "--report", str(out), "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["ok"] is True
    by = {s["name"]: s for s in report["steps"]}
    assert [s["name"] for s in report["steps"]] == [
        "inventory", "model", "difftest", "rtl_equiv", "reset", "prove", "covers", "safety", "interfaces",
        "cuts", "netlist", "equiv", "spec"]
    assert by["inventory"]["status"] == "PASS"
    assert "1 declared blackbox instance: bb x1" in by["inventory"]["summary"]
    assert by["model"]["status"] == "PASS"
    assert by["difftest"] == {**by["difftest"], "status": "SKIP",
                              "summary": "not supported with declared blackboxes"}
    assert by["rtl_equiv"]["status"] == "SKIP"
    assert by["netlist"]["status"] == "PASS" and by["netlist"]["axioms"] == ["propext"]
    assert seen["blackboxes"] == ["bb"]
    inventory_txt = (bb_design.parent / ".asiclib" / "inventory.txt").read_text(encoding="utf-8")
    assert "declared blackbox bb: x1" in inventory_txt


def test_undeclared_blackbox_still_fails_inventory(bb_design, capsys):
    assert main(["check", str(bb_design), "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report["ok"] is False
    assert [(s["name"], s["status"]) for s in report["steps"]] == [("inventory", "FAIL")]
    assert "blackbox bb x1: needs a declared contract" in report["steps"][0]["log"]


def test_inventory_json_lists_declared_blackboxes(design_file):
    from asiclib import config
    from asiclib.inventory import inventory
    design = config.load(design_file)
    design.blackboxes = ["bb"]
    inv = inventory(_bb_netlist(), design)
    assert inv.issues == []
    assert inv.declared_blackboxes == {"bb": 1}
    assert inv.to_json()["modules"][0]["declared_blackboxes"] == {"bb": 1}
    undeclared = inventory(_bb_netlist())
    assert undeclared.declared_blackboxes == {}
    assert any("needs a declared contract" in i for i in undeclared.issues)


def test_inputs_sha256_in_reports(design_file, net, monkeypatch, tmp_path, capsys):
    calls = []

    def fake_digest(design, design_path=None):
        calls.append(design_path)
        return "d" * 64

    monkeypatch.setattr(yosys, "inputs_digest", fake_digest, raising=False)
    out = tmp_path / "reports"
    assert main(["check", str(design_file), "--only", "reset", "--report", str(out), "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["inputs_sha256"] == "d" * 64
    assert report["source_sha256"] == "a" * 64
    assert calls and str(calls[0]) == str(design_file)
    assert f"- inputs sha256: `{'d' * 64}`" in (out / "report.md").read_text(encoding="utf-8")


def _dff_netlist(init: str | None):
    """`q <= d` on `clk`, with no reset; `init` is the Verilog initial value, if any."""
    q_attrs = {"init": init} if init is not None else {}
    data = {"modules": {"t": {
        "ports": {"clk": {"direction": "input", "bits": [2]}, "d": {"direction": "input", "bits": [3]},
                  "q": {"direction": "output", "bits": [4]}},
        "cells": {"ff": {"type": "$dff", "parameters": {"WIDTH": 1, "CLK_POLARITY": 1},
                         "connections": {"CLK": [2], "D": [3], "Q": [4]}}},
        "netnames": {"q": {"bits": [4], "attributes": q_attrs}},
    }}}
    return Netlist.from_json(data, top="t", digest="e" * 64)


@pytest.mark.parametrize("init", [None, "1"])
def test_unreset_init_warning_does_not_fail(design_file, monkeypatch, tmp_path, capsys, init):
    design_file.write_text('[design]\ntop = "t"\nsources = ["t.v"]\n\n[clock]\nport = "clk"\n',
                           encoding="utf-8")
    monkeypatch.setattr(yosys, "elaborate", lambda *_: _dff_netlist(init))
    monkeypatch.setattr(tools, "version", lambda *_: None)
    out = tmp_path / "reports"
    assert main(["check", str(design_file), "--only", "reset", "--report", str(out), "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["ok"] is True
    md = (out / "report.md").read_text(encoding="utf-8")
    if init is None:
        assert len(report["warnings"]) == 1
        warning = report["warnings"][0]
        assert "no [reset] declared and no Verilog initial value" in warning and warning.endswith(": q")
        assert "## Warnings" in md and warning in md
    else:
        assert report["warnings"] == []
        assert "## Warnings" not in md
