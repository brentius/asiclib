"""Restore the local ASIClib workspace and Git branches from this snapshot."""

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tempfile
from zipfile import BadZipFile, ZipFile


PAYLOAD = Path(__file__).resolve().parent
CHECKOUT = PAYLOAD.parent
PROJECTS = CHECKOUT.parent
WORKTREES = PROJECTS / f"{CHECKOUT.name}-worktrees"


def resolve_member(root: Path, name: str) -> Path:
    relative = PurePosixPath(name)
    if (
        relative.is_absolute()
        or not relative.parts
        or ".." in relative.parts
        or ".git" in {part.lower() for part in relative.parts}
        or "\\" in name
        or ":" in name
    ):
        raise ValueError(f"Unsafe archive path: {name}")
    target = root.joinpath(*relative.parts)
    resolved = target.resolve()
    if not resolved.is_relative_to(root.resolve()):
        raise ValueError(f"Archive path escapes {root}: {name}")

    # Windows also needs the extended path prefix for paths over MAX_PATH
    # when the machine has not opted into long Win32 paths.
    native = str(resolved)
    if os.name != "nt" or native.startswith("\\\\?\\"):
        return resolved
    if native.startswith("\\\\"):
        native = "UNC\\" + native[2:]
    return Path("\\\\?\\" + native)


def workspace_path(name: str) -> Path:
    section, relative = name.split("/", 1)
    if section == "checkout":
        return resolve_member(CHECKOUT, relative)
    if section == "worktrees":
        return resolve_member(WORKTREES, relative)
    raise ValueError(f"Unknown workspace section: {section}")


def restore_file(archive: ZipFile, entry: str, target: Path) -> None:
    if target.exists():
        with target.open("rb") as current, archive.open(entry) as saved:
            if hashlib.file_digest(current, "sha256").digest() == hashlib.file_digest(saved, "sha256").digest():
                return
        raise FileExistsError(f"Existing file differs from the snapshot: {target}")

    target.parent.mkdir(parents=True, exist_ok=True)
    with archive.open(entry) as source, target.open("xb") as destination:
        try:
            shutil.copyfileobj(source, destination, length=1024 * 1024)
        except (BadZipFile, OSError, ValueError):
            destination.close()
            target.unlink()
            raise


def verify_payload() -> list[Path]:
    parts = []
    for line in (PAYLOAD / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = resolve_member(PAYLOAD, name)
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
                raise ValueError(f"Checksum mismatch: {name}")
        if name.startswith("workspace.zip."):
            parts.append(path)
    if not parts:
        raise ValueError("Migration snapshot parts are missing.")
    return parts


def main() -> None:
    parts = verify_payload()
    with tempfile.TemporaryDirectory(prefix="asiclib-restore-") as temp:
        full = Path(temp) / "workspace.zip"
        with full.open("wb") as output:
            for part in parts:
                with part.open("rb") as data:
                    shutil.copyfileobj(data, output, length=1024 * 1024)

        with ZipFile(full) as archive:
            manifest = json.loads(archive.read("workspace.json"))
            for name in manifest["empty_directories"]:
                workspace_path(name).mkdir(parents=True, exist_ok=True)
            for name, digest in manifest["files"].items():
                restore_file(archive, f"objects/{digest}", workspace_path(name))
            print(f"Restored {len(manifest['files']):,} checkout and worktree files.")

    with ZipFile(PAYLOAD / "client-inputs.zip") as archive:
        for entry in archive.infolist():
            if not entry.is_dir():
                prefix, relative = entry.filename.split("/", 1)
                target = (
                    resolve_member(CHECKOUT, relative)
                    if prefix == "ASIClib"
                    else resolve_member(PROJECTS, entry.filename)
                )
                restore_file(archive, entry.filename, target)
        print(f"Restored {len(archive.infolist()):,} client archive entries.")

    subprocess.run(
        ["git", "fetch", str(PAYLOAD / "asiclib.bundle"), "refs/heads/*:refs/remotes/migration/*"],
        cwd=CHECKOUT,
        check=True,
    )
    print(f"Worktree file snapshots are in {WORKTREES}. Git branches are under migration/.")


if __name__ == "__main__":
    main()
