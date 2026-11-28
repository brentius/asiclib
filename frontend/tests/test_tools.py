"""Resolution of the Lean checkout that `lake env lean` runs in."""

from pathlib import Path

import pytest

from asiclib import tools
from asiclib.errors import ASIClibError

CHECKOUT = Path(__file__).resolve().parents[2]


def test_lean_root_is_the_checkout(monkeypatch):
    monkeypatch.delenv("ASICLIB_LEAN_ROOT", raising=False)
    assert tools.lean_root() == CHECKOUT


def test_lean_root_environment_override(monkeypatch, tmp_path):
    (tmp_path / "lakefile.toml").write_text('name = "other"\n', encoding="utf-8")
    monkeypatch.setenv("ASICLIB_LEAN_ROOT", str(tmp_path))
    assert tools.lean_root() == tmp_path.resolve()


def test_lean_root_rejects_a_directory_without_lakefile(monkeypatch, tmp_path):
    monkeypatch.setenv("ASICLIB_LEAN_ROOT", str(tmp_path))
    with pytest.raises(ASIClibError, match="lakefile.toml"):
        tools.lean_root()


def test_lean_root_explains_an_installed_package(monkeypatch, tmp_path):
    monkeypatch.delenv("ASICLIB_LEAN_ROOT", raising=False)
    monkeypatch.setattr(tools, "__file__",
                        str(tmp_path / "site-packages" / "asiclib" / "tools.py"))
    with pytest.raises(ASIClibError, match="ASICLIB_LEAN_ROOT"):
        tools.lean_root()
