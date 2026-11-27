"""`asiclib` command line.

    asiclib doctor                         tool versions
    asiclib elaborate design.toml -o net.json
    asiclib inventory design.toml [--json]
    asiclib inventory --top T a.v b.v      (no design.toml)
    asiclib gen design.toml                (M1: emit the Lean model)
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from asiclib import __version__, config, tools
from asiclib.errors import ASIClibError
from asiclib.inventory import inventory
from asiclib.yosys import elaborate


def _design(args) -> config.Design:
    if args.top:
        files = ([args.design] if args.design else []) + list(args.files)
        if not files:
            raise ASIClibError("--top needs Verilog files")
        return config.from_files(args.top, files, args.include or [])
    if not args.design:
        raise ASIClibError("give a design.toml, or --top with Verilog files")
    return config.load(args.design)


def _add_design_args(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("design", nargs="?", help="design.toml (or the first Verilog file with --top)")
    parser.add_argument("files", nargs="*", help="Verilog files (with --top)")
    parser.add_argument("--top", help="top module, to run without a design.toml")
    parser.add_argument("-I", "--include", action="append", help="include directory (with --top)")


def cmd_doctor(args) -> int:
    ok = True
    for tool in tools.TOOLS:
        found = tools.find(tool)
        text = tools.version(tool) if found else None
        print(f"{tool:9} {found or 'NOT FOUND'}" + (f"\n          {text}" if text else ""))
        ok &= found is not None
    return 0 if ok else 1


def cmd_elaborate(args) -> int:
    netlist = elaborate(_design(args), args.workdir)
    out = Path(args.output)
    out.write_text(json.dumps({
        "top": netlist.top, "source_sha256": netlist.digest, "script": netlist.script,
    }, indent=2) + "\n", encoding="utf-8")
    print(f"elaborated {netlist.top}: {len(netlist.modules)} modules; recipe and hash in {out}")
    return 0


def cmd_inventory(args) -> int:
    report = inventory(elaborate(_design(args), args.workdir))
    if args.json:
        print(json.dumps(report.to_json(), indent=2))
    else:
        print(report.render())
    return 0


def cmd_gen(args) -> int:
    raise ASIClibError("`gen` (the Lean model emitter) is milestone M1 and not implemented yet; "
                       "run `asiclib inventory` to see what it will need to support")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="asiclib", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--version", action="version", version=f"asiclib {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("doctor", help="check the external tools").set_defaults(func=cmd_doctor)

    p = sub.add_parser("elaborate", help="run the normalising Yosys recipe")
    _add_design_args(p)
    p.add_argument("-o", "--output", default="elaborated.json")
    p.add_argument("--workdir", help="keep Yosys's script and JSON here")
    p.set_defaults(func=cmd_elaborate)

    p = sub.add_parser("inventory", help="what the design is made of, against the supported subset")
    _add_design_args(p)
    p.add_argument("--json", action="store_true")
    p.add_argument("--workdir", help="keep Yosys's script and JSON here")
    p.set_defaults(func=cmd_inventory)

    p = sub.add_parser("gen", help="emit the Lean model (M1)")
    _add_design_args(p)
    p.set_defaults(func=cmd_gen)

    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except ASIClibError as exc:
        print(f"asiclib: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
