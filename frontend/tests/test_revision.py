"""Revision ≡ revision (M7): two codings of one design, matched by register name."""

from __future__ import annotations

from pathlib import Path

import pytest

from asiclib import config, revision, tools
from asiclib.errors import ASIClibError

REPO = Path(__file__).resolve().parents[2]
needs_tools = pytest.mark.skipif(
    any(tools.find(t) is None for t in ("yosys", "lake")), reason="needs yosys and lake")

UART = (REPO / "examples" / "uart_tx" / "rtl" / "uart_tx.v").read_text(encoding="utf-8")


def _design(tmp_path: Path, name: str, text: str) -> config.Design:
    tmp_path.mkdir(parents=True, exist_ok=True)
    src = tmp_path / f"{name}.v"
    src.write_text(text, encoding="utf-8")
    d = config.from_files("uart_tx", [str(src)])
    d.clock, d.reset = "clk", "rst_n"
    return d


@needs_tools
def test_recoded_counter_is_equal(tmp_path):
    assert "left - 4'd1" in UART or "left - 1" in UART
    b = UART.replace("left - 4'd1", "left + 4'hf").replace("left - 1", "left + 4'hf")
    assert b != UART
    result = revision.prove(_design(tmp_path / "a", "a", UART), _design(tmp_path / "b", "b", b), tmp_path / "w")
    assert result.ok, result.render()


@needs_tools
def test_changed_behaviour_fails(tmp_path):
    b = UART.replace("4'd10", "4'd9")
    assert b != UART
    result = revision.prove(_design(tmp_path / "a", "a", UART), _design(tmp_path / "b", "b", b), tmp_path / "w")
    assert not result.ok


@needs_tools
def test_renamed_register_is_unmatched(tmp_path):
    b = UART.replace("tick", "ticks")
    with pytest.raises(ASIClibError, match="no counterpart"):
        revision.prove(_design(tmp_path / "a", "a", UART), _design(tmp_path / "b", "b", b), tmp_path / "w")
