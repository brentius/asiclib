# Development setup

Clone the branch you plan to work on and run the setup from its repository root.
The commands below use Git and Python 3.11 or newer. Python 3.15 matches
the CI jobs.

## Windows x64

Install [Git for Windows](https://gitforwindows.org/) and
[Python](https://www.python.org/downloads/windows/) and make sure `git` and
`python` work in a new PowerShell window. Use a checkout path without spaces
for compatibility with Icarus Verilog on Windows.

```powershell
powershell.exe -NoProfile -ExecutionPolicy Bypass -File .\scripts\setup-dev.ps1
.\.venv\Scripts\asiclib.exe difftest examples/uart_tx/design.toml --cycles 20
.\.venv\Scripts\asiclib.exe prove examples/rr_arbiter/design.toml
.\.venv\Scripts\python.exe -m pytest -q -ra
```

The setup creates `.venv`, installs the editable package with the test and lint
extras, installs elan if needed, builds the Lean library and worker with the
version in `lean-toolchain`, and runs `asiclib doctor`. It can be run again.
On its first run, budget several GB of disk space for Lean and OSS CAD Suite.
The script downloads the [2026-10-22 OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build/releases/tag/2026-10-22)
used by CI when the suite is absent from `$HOME/tools/oss-cad-suite`.
Set `$env:ASICLIB_OSS_CAD` to use an existing suite at another location. To
reuse a downloaded copy of the pinned Windows archive, pass
`-CadArchive C:\path\to\oss-cad-suite-windows-x64-20261022.tgz` to the setup script.

To rebuild Lean in another PowerShell session, run
`& "$HOME\.elan\bin\lake.exe" build` from the repository root.

## Linux, WSL, or macOS

Install Git, Python with virtual environment support, and
[elan](https://lean-lang.org/install/manual/). Extract the OSS CAD Suite
archive for your platform from the [CI release](https://github.com/YosysHQ/oss-cad-suite-build/releases/tag/2026-10-22)
into `~/tools` so the executables land in `~/tools/oss-cad-suite/bin`.
For a different location, export `ASICLIB_OSS_CAD` with the suite's root path.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -e '.[test,lint]'
"$HOME/.elan/bin/lake" build
asiclib doctor
asiclib difftest examples/uart_tx/design.toml --cycles 20
asiclib prove examples/rr_arbiter/design.toml
python -m pytest -q -ra
```

CI splits the full suite across eight runners, balanced by `frontend/tests/durations.json`.
A test missing from that file still runs. Refresh the timings when shards drift apart:

```bash
python -m pytest -q -n auto --store-durations --durations-path frontend/tests/durations.json
```

## Client projects

The bundled examples and standard tests work from the ASIClib checkout. The
Metronome and ns_mu client configs use separate HDL checkouts or local build
artifacts. Their setup and expected input paths are in the
[Metronome notes](../clients/metronome/README.md) and
[ns_mu notes](../clients/ns_mu/README.md).
