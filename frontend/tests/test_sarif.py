"""SARIF 2.1.0 output, from tool-free fake reports."""

import json
from pathlib import Path

import pytest

from asiclib import check, cli, config, sarif

DUT = """// header
// comment
module dut(input clk, input [3:0] a, output reg [3:0] q);
  always @(posedge clk) q <= a;
  assert property (q != 4'd15);
endmodule
"""

VCD_NAME = "cex.vcd"


@pytest.fixture
def design(tmp_path):
    (tmp_path / "rtl").mkdir()
    (tmp_path / "rtl" / "dut.v").write_text(DUT, encoding="utf-8")
    (tmp_path / "design.toml").write_text('[design]\ntop = "dut"\nsources = ["rtl/dut.v"]\n', encoding="utf-8")
    return config.load(tmp_path / "design.toml")


def report(tmp_path, *steps, warnings=()):
    return check.Report(str(tmp_path / "design.toml"), "dut", digest="ab" * 32, steps=list(steps),
                        warnings=list(warnings))


def run(tmp_path, design, rep):
    log = sarif.to_sarif(rep, design, repo_root=tmp_path)
    validate(log)
    return log, log["runs"][0]["results"]


def validate(log):
    """The fields SARIF 2.1.0 requires (and GitHub Code Scanning reads)."""
    json.dumps(log)  # serialisable
    assert log["version"] == "2.1.0"
    assert log["$schema"].endswith("sarif-schema-2.1.0.json")
    assert isinstance(log["runs"], list) and len(log["runs"]) == 1
    run = log["runs"][0]
    driver = run["tool"]["driver"]
    assert driver["name"] == "ASIClib" and driver["version"]
    ids = [rule["id"] for rule in driver["rules"]]
    assert len(ids) == len(set(ids))
    for rule in driver["rules"]:
        assert rule["shortDescription"]["text"] and rule["defaultConfiguration"]["level"] in (
            "error", "warning", "note")
    for result in run["results"]:
        assert result["level"] in ("error", "warning", "note")
        assert result["message"]["text"]
        assert driver["rules"][result["ruleIndex"]]["id"] == result["ruleId"] and result["ruleId"].startswith(
            "asiclib/")
        assert result["locations"], result
        for location in result["locations"]:
            physical = location["physicalLocation"]
            artifact = physical["artifactLocation"]
            assert artifact["uriBaseId"] == "%SRCROOT%"
            assert not artifact["uri"].startswith("/") and ":" not in artifact["uri"] and "\\" not in artifact["uri"]
            region = physical.get("region")
            if region:
                assert region["startLine"] >= 1 and region.get("startColumn", 1) >= 1
                assert region.get("endLine", region["startLine"]) >= region["startLine"]
        assert result["partialFingerprints"]


def where(result):
    physical = result["locations"][0]["physicalLocation"]
    return physical["artifactLocation"]["uri"], physical.get("region", {})


def test_clean_report_has_no_results(tmp_path, design):
    log, results = run(tmp_path, design, report(
        tmp_path, check.Step("inventory", check.PASS, "ok"), check.Step("prove", check.SKIP, "none")))
    assert results == []
    assert log["runs"][0]["invocations"][0]["executionSuccessful"] is True
    assert log["runs"][0]["properties"]["ok"] is True


def test_failed_assertion_uses_structured_origin(tmp_path, design):
    step = check.Step("prove", check.FAIL, "REFUTED: an assertion fails (1 assertions)",
                      log="counterexample\n", details={
                          "failing_assertions": [{"name": "a0", "origin": "$assert a0 (dut.v:5.3-5.40)"}],
                          "vcd_path": str(tmp_path / ".asiclib" / VCD_NAME),
                          "testbench_path": str(tmp_path / ".asiclib" / "cex_tb.v"),
                          "artifact_warnings": ["could not write replay"]})
    _, results = run(tmp_path, design, report(tmp_path, step))
    (result,) = results
    assert result["ruleId"] == "asiclib/prove" and result["level"] == "error"
    assert where(result) == ("rtl/dut.v", {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 40})
    props = result["properties"]
    assert props["vcd_path"] == ".asiclib/cex.vcd" and props["testbench_path"] == ".asiclib/cex_tb.v"
    assert props["artifact_warnings"] == ["could not write replay"]
    assert "REFUTED" in result["message"]["text"]


def test_failed_assertion_origin_parsed_from_the_log(tmp_path, design):
    step = check.Step("interfaces", check.FAIL, "axi (slave): REFUTED: an assertion fails",
                      log="failing: $assert $assert$dut.v:5$3 (dut.v:5.3-5.40)\ncycle 4\n")
    _, results = run(tmp_path, design, report(tmp_path, step))
    assert [(r["ruleId"], where(r)[0], where(r)[1]["startLine"]) for r in results] == [
        ("asiclib/interfaces", "rtl/dut.v", 5)]


def test_failure_without_origin_falls_back_to_the_top_module(tmp_path, design):
    step = check.Step("difftest", check.FAIL, "mismatch at cycle 3",
                      log="cycle 3 q: model 1 rtl 2", details={"vcd_path": str(tmp_path / "x.vcd")})
    _, results = run(tmp_path, design, report(tmp_path, step))
    (result,) = results
    assert result["ruleId"] == "asiclib/difftest"
    assert where(result) == ("rtl/dut.v", {"startLine": 3})  # the `module dut` line
    assert result["properties"]["vcd_path"] == "x.vcd"


def test_inventory_issues_are_one_result_each(tmp_path, design):
    log_text = "$dffsr: unknown internal cell\n$weird (dut.v:4.3-4.20): a construct\n2 clock domains"
    step = check.Step("inventory", check.FAIL, "3 constructs not modelled: $dffsr", log=log_text)
    _, results = run(tmp_path, design, report(tmp_path, step))
    assert [r["message"]["text"] for r in results] == log_text.splitlines()
    assert all(r["ruleId"] == "asiclib/inventory" and r["level"] == "error" for r in results)
    assert where(results[0]) == ("rtl/dut.v", {"startLine": 3})
    assert where(results[1]) == ("rtl/dut.v", {"startLine": 4, "startColumn": 3, "endLine": 4, "endColumn": 20})


def test_error_step_reads_compiler_diagnostics(tmp_path, design):
    step = check.Step("rtl_equiv", check.ERROR, "yosys failed", log="dut.v:4: syntax error, unexpected '<='")
    log, results = run(tmp_path, design, report(tmp_path, step))
    assert where(results[0]) == ("rtl/dut.v", {"startLine": 4})
    assert log["runs"][0]["invocations"][0]["executionSuccessful"] is False


def test_lean_diagnostics_in_spec_step(tmp_path, design):
    (tmp_path / "Spec.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
    (tmp_path / "design.toml").write_text(
        '[design]\ntop = "dut"\nsources = ["rtl/dut.v"]\n[spec]\nfile = "Spec.lean"\ntheorem = "t"\n',
        encoding="utf-8")
    spec_design = config.load(tmp_path / "design.toml")
    parsed = check.Step("spec", check.FAIL, "t: failed", log="Spec.lean:1:8: error: type mismatch")
    bare = check.Step("spec", check.FAIL, "t: failed", log="no position here")
    _, results = run(tmp_path, spec_design, report(tmp_path, parsed, bare))
    assert where(results[0]) == ("Spec.lean", {"startLine": 1, "startColumn": 8})
    assert where(results[1]) == ("Spec.lean", {"startLine": 1})  # spec step's own file


def test_dead_and_unwitnessed_assertions(tmp_path, design):
    vacuous = check.Step(
        "prove", check.FAIL,
        "VACUOUS: unreachable assertion enables under the model's assumptions: "
        "$assert a (dut.v:5.3-5.40), $assert b (dut.v:6.3-6.30) (2 assertions)")
    _, results = run(tmp_path, design, report(tmp_path, vacuous))
    dead = [r for r in results if r["ruleId"] == "asiclib/dead-assertion"]
    assert [r["level"] for r in dead] == ["warning"] * 2
    assert [where(r)[1]["startLine"] for r in dead] == [5, 6]
    assert all("(2 assertions)" not in r["message"]["text"] for r in dead)
    assert [r["ruleId"] for r in results if r["level"] == "error"] == ["asiclib/prove"]

    passing = check.Step("prove", check.PASS, "PROVED", details={
        "unwitnessed_assertions": ["$assert c (dut.v:5.3-5.40)"]})
    _, results = run(tmp_path, design, report(tmp_path, passing))
    (note,) = results
    assert note["ruleId"] == "asiclib/unwitnessed-assertion" and note["level"] == "note"
    assert where(note)[1]["startLine"] == 5


def test_unreached_covers_and_cover_warnings(tmp_path, design):
    covers = [{"name": "hit", "origin": "$cover h (dut.v:4.3-4.20)", "status": "reached", "bound": 40},
              {"name": "miss", "origin": "$cover m (dut.v:5.3-5.40)", "status": "unreached", "bound": 40}]
    step = check.Step("covers", check.PASS, "1 of 2 covers reached", details={"covers": covers})
    warnings = ["cover miss ($cover m (dut.v:5.3-5.40)) not reached within 40 cycles"]
    _, results = run(tmp_path, design, report(tmp_path, step, warnings=warnings))
    (result,) = results  # the cover and its matching warning are not reported twice
    assert result["ruleId"] == "asiclib/unreached-cover" and result["level"] == "warning"
    assert where(result)[1]["startLine"] == 5 and result["properties"]["cover"] == "miss"

    # Without the covers step's details (an older report) the warning text is parsed instead.
    _, results = run(tmp_path, design, report(tmp_path, warnings=warnings))
    assert [(r["ruleId"], where(r)[1]["startLine"]) for r in results] == [("asiclib/unreached-cover", 5)]


def test_errored_cover_search_is_an_error_located_at_the_cover(tmp_path, design):
    covers = [{"name": "m", "origin": "$cover m (dut.v:5.3-5.40)", "status": "error", "error": "solver died"}]
    step = check.Step("covers", check.ERROR, "1 of 1 cover searches failed: solver died", details={"covers": covers})
    _, results = run(tmp_path, design, report(tmp_path, step))
    assert [(r["ruleId"], r["level"], where(r)[1]["startLine"]) for r in results] == [
        ("asiclib/covers", "error", 5)]


def test_report_warnings(tmp_path, design):
    unreset = ("2 register(s) (8 bits) have no [reset] declared and no Verilog initial value; the model starts "
               "them at 0, while hardware powers up to an arbitrary value: q, r")
    _, results = run(tmp_path, design, report(tmp_path, warnings=[unreset, "inputs_sha256 not computed: x"]))
    assert [(r["ruleId"], r["level"]) for r in results] == [
        ("asiclib/unreset-registers", "warning"), ("asiclib/warning", "note")]
    assert results[0]["message"]["text"] == unreset
    assert where(results[0]) == ("rtl/dut.v", {"startLine": 3})


def test_no_absolute_or_foreign_paths_leak(tmp_path, design):
    outside = Path(tmp_path.anchor) / "elsewhere" / "other.v"
    step = check.Step("difftest", check.FAIL, f"bad {outside}:3.1-3.5",
                      log=f"{outside}:3.1-3.5 and C:\\Users\\someone\\foo.v:9:1 and /home/x/y.v:2.1",
                      details={"vcd_path": str(outside.parent / "a.vcd")})
    log, results = run(tmp_path, design, report(tmp_path, step))
    assert where(results[0]) == ("rtl/dut.v", {"startLine": 3})  # unresolvable origins are skipped
    assert results[0]["properties"]["vcd_path"] == "a.vcd"
    assert "someone" not in json.dumps([r["locations"] for r in results])
    assert "elsewhere" not in json.dumps([r["locations"] for r in results])


def test_default_repo_root_is_the_git_checkout(tmp_path, design):
    (tmp_path / ".git").mkdir()
    sub = tmp_path / "proj"
    (sub / "rtl").mkdir(parents=True)
    (sub / "rtl" / "dut.v").write_text(DUT, encoding="utf-8")
    (sub / "design.toml").write_text('[design]\ntop = "dut"\nsources = ["rtl/dut.v"]\n', encoding="utf-8")
    nested = config.load(sub / "design.toml")
    rep = check.Report(str(sub / "design.toml"), "dut",
                       steps=[check.Step("difftest", check.FAIL, "bad", log="dut.v:4.3-4.9")])
    log = sarif.to_sarif(rep, nested)  # no repo_root: the enclosing .git
    validate(log)
    assert where(log["runs"][0]["results"][0])[0] == "proj/rtl/dut.v"


def test_parse_origins_forms():
    text = ("$assert x (a/b.v:12.5-14.20) and c.sv:7:3 plus $assert$f.v:9$2 and plain.v:4: error, "
            "Spec.lean:2:1: error; not a file 1.5-2.3")
    assert sarif.parse_origins(text) == [
        ("a/b.v", 12, 5, 14, 20), ("c.sv", 7, 3, None, None), ("plain.v", 4, None, None, None),
        ("Spec.lean", 2, 1, None, None)]


def test_write_and_cli_flag(tmp_path, design, monkeypatch, capsys):
    step = check.Step("difftest", check.FAIL, "mismatch", log="dut.v:4.3-4.9")
    rep = report(tmp_path, step)
    out = sarif.write(rep, design, tmp_path / "nested" / "out.sarif", repo_root=tmp_path)
    assert json.loads(out.read_text(encoding="utf-8"))["runs"][0]["results"][0]["ruleId"] == "asiclib/difftest"

    monkeypatch.setattr(check, "run", lambda *a, **k: rep)
    target = tmp_path / "ci" / "asiclib.sarif"
    code = cli.main(["check", str(tmp_path / "design.toml"), "--sarif", str(target),
                     "--workdir", str(tmp_path / "work")])
    assert code == 1  # the verdict is the report's, not SARIF's
    data = json.loads(target.read_text(encoding="utf-8"))
    validate(data)
    assert data["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] \
        == "rtl/dut.v"
    assert "sarif:" in capsys.readouterr().out


def test_cli_without_flag_writes_no_sarif(tmp_path, design, monkeypatch):
    rep = report(tmp_path, check.Step("inventory", check.PASS, "ok"))
    monkeypatch.setattr(check, "run", lambda *a, **k: rep)
    assert cli.main(["check", str(tmp_path / "design.toml"), "--workdir", str(tmp_path / "work")]) == 0
    assert not list(tmp_path.rglob("*.sarif"))
