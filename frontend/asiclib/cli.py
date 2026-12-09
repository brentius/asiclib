"""`asiclib` command line.

    asiclib doctor                         tool versions
    asiclib check design.toml              every step that applies, one report (start here)
    asiclib elaborate design.toml -o net.json
    asiclib inventory design.toml [--json]
    asiclib inventory --top T a.v b.v      (no design.toml)
    asiclib gen design.toml -o M.lean      emit the Lean model (and M.manifest.json);
                                           with cuts also MCut.lean and MCutEq.lean
    asiclib cuts design.toml               prove the composed model equal to the flat one
    asiclib netlist design.toml            prove the RTL equal to its gate-level netlist
    asiclib equiv a.toml b.toml            prove two revisions (or views) of a design equal
    asiclib rtl-equiv design.toml          prove the Lean model equal to the elaborated RTL
    asiclib spec design.toml               check and audit the [spec] Lean theorem
    asiclib prove design.toml [-o MInv.lean]  prove the embedded assertions (IC3 + Lean)
    asiclib cover design.toml [--bound K]   search for witnesses for embedded covers
    asiclib safety design.toml             generic checks: memory addresses, unique cases, FSMs
    asiclib check design.toml --sarif out.sarif   also write SARIF 2.1.0 (GitHub Code Scanning)
    asiclib worker start|stop|status       opt-in persistent Lean worker (skips the cold start)
    asiclib difftest design.toml           the model against iverilog, random stimulus
"""

from __future__ import annotations

import argparse
import dataclasses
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


def cmd_init(args) -> int:
    from asiclib import scaffold
    path = scaffold.init(args.directory, top=args.top, sources=args.sources, clock=args.clock,
                         reset=args.reset, active_low=args.active_low, force=args.force)
    print(f"wrote {path}")
    return 0


def cmd_elaborate(args) -> int:
    netlist = elaborate(_design(args), args.workdir)
    out = Path(args.output)
    out.write_text(json.dumps({
        "top": netlist.top, "source_sha256": netlist.digest, "script": netlist.script,
    }, indent=2) + "\n", encoding="utf-8")
    print(f"elaborated {netlist.top}: {len(netlist.modules)} modules; recipe and hash in {out}")
    return 0


def cmd_inventory(args) -> int:
    design = _design(args)
    report = inventory(elaborate(design, args.workdir), design)
    if args.json:
        print(json.dumps(report.to_json(), indent=2))
    else:
        print(report.render())
    return 0


def _lean_module(path: Path, root: str | None) -> str:
    """The Lean module name of `path`: relative to `root`, or to the nearest `lean/` above it."""
    path = path.resolve()
    if root:
        base = Path(root).resolve()
    else:
        base = next((p for p in path.parents if p.name == "lean"), path.parent)
    try:
        rel = path.with_suffix("").relative_to(base)
    except ValueError as exc:
        raise ASIClibError(f"{path} is not under the Lean root {base} (set --lean-root)") from exc
    return ".".join(rel.parts)


def cmd_gen(args) -> int:
    from asiclib import cuts, emit_lean, ir
    design = _design(args)
    if design.cuts and not args.flat:
        flat, comp = cuts.build_both(design, args.name, args.workdir)
    else:
        flat, comp = ir.build(elaborate(dataclasses.replace(design, cuts=[]), args.workdir),
                              design, args.name), None
    model = flat
    out = Path(args.output or f"{model.name}.lean")
    man = out.with_suffix(".manifest.json")
    out.parent.mkdir(parents=True, exist_ok=True)
    fns = args.namespace or f"Gen.{model.name}"
    out.write_text(emit_lean.emit(model, fns, man.name), encoding="utf-8")
    man.write_text(emit_lean.manifest_json(model, fns, design.root), encoding="utf-8")
    print(f"generated {out} ({len(model.inputs)} inputs, {len(model.states)} registers, "
          f"{len(model.memories)} memories, {len(model.nodes)} nodes, "
          f"{len(model.xsites)} x-choices); manifest {man}")
    if comp is not None:
        fmod = _lean_module(out, args.lean_root)
        cout = out.with_name(out.stem + "Cut.lean")
        eout = out.with_name(out.stem + "CutEq.lean")
        g = cuts.generate(model, comp, fns, man.name, fmod, _lean_module(cout, args.lean_root))
        cout.write_text(g.comp_text, encoding="utf-8")
        eout.write_text(g.eq_text, encoding="utf-8")
        print(f"generated {cout} ({len(comp.instances)} cut instances of "
              f"{sorted({m.top for m in comp.submodels()})}) and {eout} (composed_eq_flat)")
    if design.netlist and not args.flat:
        from asiclib import netlist_eq
        rtl, rtl_net, gate, gate_net = netlist_eq.build_pair(design, args.name, args.workdir)
        gout = out.with_name(out.stem + "Netlist.lean")
        geout = out.with_name(out.stem + "NetlistEq.lean")
        cache: dict = {}
        matches = netlist_eq.match_flops(rtl, rtl_net, gate, gate_net, design, args.workdir, cache)
        g = netlist_eq.generate(rtl, rtl_net, gate, gate_net, fns, man.name,
                                _lean_module(out, args.lean_root), _lean_module(gout, args.lean_root),
                                matches, design=design, workdir=args.workdir, cache=cache)
        gout.write_text(g.comp_text, encoding="utf-8")
        geout.write_text(g.eq_text, encoding="utf-8")
        theorem = "rtl_eq_netlist" if netlist_eq.init_matches(rtl, gate, matches) else "rtl_eq_netlist_from"
        print(f"generated {gout} ({len(gate.states)} flops, {len(gate.nodes)} nodes) and {geout} "
              f"({theorem})")
    return 0


def cmd_equiv(args) -> int:
    from asiclib import revision
    da, db = config.load(args.a), config.load(args.b)
    if args.output:
        out = Path(args.output)
        a, b = revision.build_pair(da, db, args.workdir)
        ans = args.namespace or f"Gen.{a.name}"
        bout = out.with_name(out.stem + "RevB.lean")
        eout = out.with_name(out.stem + "RevEq.lean")
        g = revision.generate(a, b, ans, _lean_module(out, args.lean_root), _lean_module(bout, args.lean_root),
                              Path(args.a).stem, Path(args.b).stem)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(g.flat_text, encoding="utf-8")
        bout.write_text(g.comp_text, encoding="utf-8")
        eout.write_text(g.eq_text, encoding="utf-8")
        print(f"generated {out}, {bout} and {eout} (a_eq_b)")
        return 0
    result = revision.prove(da, db, args.workdir, Path(args.a).stem, Path(args.b).stem)
    print(result.render())
    return 0 if result.ok else 1


def cmd_netlist(args) -> int:
    from asiclib import netlist_eq
    matches, result = netlist_eq.prove(_design(args), args.workdir)
    inv = [m for m in matches if m.inverted]
    exprs = [m for m in matches if m.net is not None]
    print(f"matched {len(matches)} flops to RTL state ({len(matches) - len(exprs)} register bits, "
          f"{len(exprs)} RTL expressions, {len(inv)} stored inverted)")
    print(result.render())
    return 0 if result.ok else 1


def cmd_cuts(args) -> int:
    from asiclib import cuts
    result = cuts.prove(_design(args), args.workdir)
    print(result.render())
    return 0 if result.ok else 1


def cmd_rtl_equiv(args) -> int:
    from asiclib import ir, rtl_equiv
    design = _design(args)
    model = ir.build(elaborate(dataclasses.replace(design, cuts=[]), args.workdir), design)
    result = rtl_equiv.prove(design, model, args.workdir, args.timeout)
    print(result.render())
    return 0 if result.ok else 1


def cmd_spec(args) -> int:
    from asiclib import ir, spec_check
    design = config.load(args.design)
    if not design.spec:
        raise ASIClibError("design declares no [spec] section")
    model = ir.build(elaborate(dataclasses.replace(design, cuts=[]), args.workdir), design)
    result = spec_check.prove(model, design, args.workdir, args.timeout)
    print(result.render())
    return 0 if result.ok else 1


def _prove_cuts(args, design) -> int:
    """Each cut's assertions once, and the guarantee every instance gets."""
    from asiclib import cuts
    if not args.output:
        certs, result = cuts.check_contracts(design, args.workdir, args.timeout)
        for c in certs:
            print(f"cut {c.sub.top}: " + (c.result.render() if c.result else "nested cuts: not proved"))
        print(("contracts and " if any(c.cert for c in certs) else "") + result.render())
        return 0 if result.ok and all(c.result is None or c.result.ok for c in certs) else 1
    out = Path(args.output)  # <Name>.lean: the models must already be generated by `asiclib gen`
    flat, comp = cuts.build_both(design, args.name, args.workdir)
    fns = args.namespace or f"Gen.{flat.name}"
    cmod = _lean_module(out.with_name(out.stem + "Cut.lean"), args.lean_root)
    certs, ctext = cuts.contracts(flat, comp, fns, args.workdir, args.timeout, cmod,
                                  _lean_module(out.with_name(out.stem + "CutEq.lean"), args.lean_root))
    imports = []
    for c in certs:
        print(f"cut {c.sub.top}: " + (c.result.render() if c.result else "nested cuts: not proved"))
        if c.cert:
            f = out.with_name(f"{out.stem}Cut{c.sub.name}Inv.lean")
            f.write_text(c.cert, encoding="utf-8")
            imports.append(_lean_module(f, args.lean_root))
            print(f"wrote {f}")
    f = out.with_name(out.stem + "CutContracts.lean")
    f.write_text(ctext.replace("import ASIClib.Invariant\n",
                               "import ASIClib.Invariant\n" + "".join(f"import {m}\n" for m in imports)),
                 encoding="utf-8")
    print(f"wrote {f}")
    return 0 if all(c.result is None or c.result.ok for c in certs) else 1


def cmd_prove(args) -> int:
    from asiclib import emit_lean, invariant, ir
    design = _design(args)
    if args.cuts:
        return _prove_cuts(args, design)
    model = ir.build(elaborate(dataclasses.replace(design, cuts=[]), args.workdir), design, args.name)
    result = invariant.prove(model, args.workdir, args.timeout, design=design, vcd_path=args.vcd)
    print(result.render())
    if result.ok and args.output:
        out = Path(args.output)
        model_file = out.with_name(out.stem.removesuffix("Inv") + ".lean")
        ns = args.namespace or f"Gen.{model.name}"
        _, defs = emit_lean.emit_full(model, ns)
        text = invariant.emit_cert(model, ns, invariant.to_lean(model, result.invariant), defs,
                                   result.engine, (_lean_module(model_file, args.lean_root),))
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(f"wrote {out} (imports {model_file.name}: generate it with `asiclib gen -o {model_file}`)")
    return 0 if result.ok else 1


def cmd_cover(args) -> int:
    from asiclib import cover, ir
    design = dataclasses.replace(_design(args), cuts=[])
    work = Path(args.workdir) if args.workdir else Path(args.design).resolve().parent / ".asiclib" / "covers"
    model = ir.build(elaborate(design, work), design)
    results = cover.run(model, work, args.bound, args.timeout)
    if args.json:
        print(json.dumps([result.as_dict() for result in results], indent=2))
    else:
        for result in results:
            print(result.render())
        if not results:
            print("No embedded covers")
    return int(any(result.status == "error" for result in results))


def cmd_safety(args) -> int:
    from asiclib import ir, safety
    design = dataclasses.replace(_design(args), cuts=[])
    base = Path(args.design).resolve().parent if args.design else Path.cwd()
    work = Path(args.workdir) if args.workdir else base / ".asiclib" / "safety"
    opts = dataclasses.replace(getattr(design, "safety", None) or safety.Options())
    opts.fsm = opts.fsm + (args.fsm or [])
    opts.pmux_full = opts.pmux_full + (args.pmux_full or [])
    opts.pmux_unique = opts.pmux_unique + (args.pmux_unique or [])
    opts.fsm_terminal = dict(opts.fsm_terminal)
    for item in args.terminal or []:
        reg, _, values = item.partition("=")
        try:
            opts.fsm_terminal.setdefault(reg, []).extend(int(v, 0) for v in values.split(",") if v)
        except ValueError:
            raise ASIClibError(f"--terminal {item!r}: expected REG=VALUE[,VALUE...]") from None
    for flag in ("memory", "pmux"):
        if getattr(args, f"no_{flag}"):
            setattr(opts, flag, False)
    if args.no_fsm_detect:
        opts.fsm_detect = False
    for key in ("bound", "timeout"):
        if getattr(args, key) is not None:
            setattr(opts, key, getattr(args, key))
    safety.parse_options({k: v for k, v in dataclasses.asdict(opts).items()})  # validate the merge
    netlist = elaborate(design, work / "yosys")
    model = ir.build(netlist, design)
    result = safety.run(model, work, opts, netlist=netlist, design=design)
    print(json.dumps(result.as_dict(), indent=2) if args.json else result.render())
    return 0 if result.ok else 1


def cmd_check(args) -> int:
    from asiclib import check
    try:
        work = Path(args.workdir or Path(args.design).resolve().parent / ".asiclib")
        report = check.run(args.design, work, args.only, echo=print if not args.json else None,
                           no_cache=args.no_cache, cache_dir=args.cache_dir)
    except OSError as exc:
        raise ASIClibError(f"could not prepare check: {exc}") from exc
    out = Path(args.report) if args.report else work / "report"
    try:
        j, m = check.write(report, out)
    except OSError as exc:
        raise ASIClibError(f"could not write check reports: {exc}") from exc
    sarif_out = None
    if args.sarif:
        # Debug/CI output: it never changes the verdict, and a failure to write it is an error of its own.
        from asiclib import sarif
        try:
            sarif_out = sarif.write(report, config.load(args.design), args.sarif)
        except OSError as exc:
            raise ASIClibError(f"could not write SARIF: {exc}") from exc
    if args.json:
        print(json.dumps(report.to_json(), indent=2))
    else:
        print()
        print(report.render())
        print(f"report: {m} ({j.name})")
        if sarif_out:
            print(f"sarif: {sarif_out}")
    return 0 if report.ok else 1


def cmd_worker(args) -> int:
    from asiclib import worker_daemon
    root = tools.lean_root().resolve()
    if args.action == "start":
        info, started = worker_daemon.start(root, workers=args.workers, idle_timeout=args.idle_timeout)
        print(f"worker daemon {'started' if started else 'already running'}: pid {info['pid']}, "
              f"port {info['port']}, up to {info['worker_limit']} Lean workers, "
              f"idle timeout {info['idle_timeout']:g} s")
        return 0
    if args.action == "stop":
        stopped = worker_daemon.stop(root)
        print("worker daemon stopped" if stopped else "no worker daemon running")
        return 0
    info = worker_daemon.status(root)
    if args.json:
        info.pop("token", None)
        print(json.dumps(info, indent=2))
    elif info["running"]:
        print(f"worker daemon running: pid {info['pid']}, port {info['port']}, "
              f"{info['workers']}/{info['worker_limit']} workers ({info['idle_workers']} idle), "
              f"{info['served']} requests served, up {info['uptime']:.0f} s, "
              f"idle {info['idle_seconds']:.0f} s of {info['idle_timeout']:g} s"
              + ("" if info["current"] else "; STALE build, clients ignore it (run `asiclib worker start`)"))
    else:
        print("worker daemon not running" + (" (stale state file)" if info.get("stale") else ""))
    return 0 if info["running"] else 1


def cmd_cache(args) -> int:
    from asiclib import cache
    store = cache.ResultCache(cache.directory(args.workdir, args.cache_dir))
    try:
        if args.cache_command == "clear":
            print(f"Cleared {store.clear()} entries from {store.path}")
        else:
            sizes = [entry.stat().st_size for entry in store.entries()]
            print(f"{store.path}: {len(sizes)} entries, {sum(sizes)} bytes")
    except OSError as exc:
        raise ASIClibError(f"could not {args.cache_command} cache at {store.path}: {exc}") from exc
    return 0


def cmd_difftest(args) -> int:
    from asiclib import difftest, ir
    design = _design(args)
    if args.cut:
        from asiclib import cuts
        model = cuts.build_both(design, workdir=args.workdir)[1]
    else:
        model = ir.build(elaborate(dataclasses.replace(design, cuts=[]), args.workdir), design)
    rows = difftest.read_stimulus(model, args.stimulus) if args.stimulus else None
    result = difftest.difftest(design, model, args.cycles, args.seed, args.workdir, args.reset_cycles,
                               rows=rows, trace_out=args.trace, timeout=args.timeout,
                               zero_init=args.zero_init, rtl_trace_out=args.rtl_trace, vcd_path=args.vcd)
    src = f"stimulus {args.stimulus}" if args.stimulus else f"seed {args.seed}"
    print(f"difftest {model.top} ({src}): {result.render()}")
    return 0 if result.ok else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="asiclib", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--version", action="version", version=f"asiclib {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("doctor", help="check the external tools").set_defaults(func=cmd_doctor)

    p = sub.add_parser("init", help="scaffold a design.toml for an existing RTL project")
    p.add_argument("directory", nargs="?", default=".", help="project directory (default .)")
    p.add_argument("--top", help="top module (inferred when exactly one is uninstantiated)")
    p.add_argument("--sources", action="extend", nargs="+", metavar="GLOB",
                   help="Verilog source globs, relative to DIR (one or more; inferred if omitted)")
    p.add_argument("--clock", help="clock port (inferred from the top's inputs)")
    p.add_argument("--reset", help="reset port (inferred from the top's inputs)")
    active = p.add_mutually_exclusive_group()
    active.add_argument("--active-low", dest="active_low", action="store_true", default=None,
                        help="reset is active low (default: from the reset's name)")
    active.add_argument("--active-high", dest="active_low", action="store_false", default=None,
                        help="reset is active high")
    p.add_argument("--force", action="store_true", help="overwrite an existing design.toml")
    p.set_defaults(func=cmd_init)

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

    p = sub.add_parser("gen", help="emit the Lean model")
    _add_design_args(p)
    p.add_argument("-o", "--output", help="the .lean file (default <Name>.lean)")
    p.add_argument("--name", help="model name (default from the top module)")
    p.add_argument("--namespace", help="Lean namespace (default Gen.<Name>)")
    p.add_argument("--flat", action="store_true", help="ignore the design's cuts")
    p.add_argument("--lean-root", help="the Lean source root, for imports (default: the `lean/` above -o)")
    p.add_argument("--workdir", help="keep Yosys's script and JSON here")
    p.set_defaults(func=cmd_gen)

    p = sub.add_parser("equiv", help="prove two revisions or views of a design equal (registers by name)")
    p.add_argument("a", help="design.toml of revision A")
    p.add_argument("b", help="design.toml of revision B (same ports)")
    p.add_argument("-o", "--output", help="write A.lean, ARevB.lean, ARevEq.lean instead of checking")
    p.add_argument("--namespace", help="Lean namespace (default Gen.<Name>)")
    p.add_argument("--lean-root", help="the Lean source root, for imports")
    p.add_argument("--workdir", help="keep Yosys output and the Lean bundle here")
    p.set_defaults(func=cmd_equiv)

    p = sub.add_parser("netlist", help="prove the RTL equal to its gate-level netlist ([netlist])")
    _add_design_args(p)
    p.add_argument("--workdir", help="keep the generated Lean bundle and Yosys output here")
    p.set_defaults(func=cmd_netlist)

    p = sub.add_parser("cuts", help="prove the composed (cut) model equal to the flat model")
    _add_design_args(p)
    p.add_argument("--workdir", help="keep the generated Lean bundle here")
    p.set_defaults(func=cmd_cuts)

    p = sub.add_parser("rtl-equiv", help="prove the generated Lean model equal to the elaborated RTL")
    _add_design_args(p)
    p.add_argument("--timeout", type=float, default=600, help="seconds for Lean export and SAT miter")
    p.add_argument("--workdir", help="keep exported Verilog, JSON and Yosys logs here")
    p.set_defaults(func=cmd_rtl_equiv)

    p = sub.add_parser("spec", help="check and audit the [spec] Lean theorem against the current RTL")
    p.add_argument("design", help="design.toml")
    p.add_argument("--timeout", type=float, default=3600, help="seconds per Lean invocation")
    p.add_argument("--workdir", help="keep the generated RTL model and audit files here")
    p.set_defaults(func=cmd_spec)

    p = sub.add_parser("prove", help="prove the embedded assertions: model checker invariant, re-proved in Lean")
    _add_design_args(p)
    p.add_argument("-o", "--output", help="also write the certificate <Name>Inv.lean next to <Name>.lean")
    p.add_argument("--name", help="model name (default from the top module)")
    p.add_argument("--namespace", help="Lean namespace of the model (default Gen.<Name>)")
    p.add_argument("--lean-root", help="the Lean source root, for imports")
    p.add_argument("--timeout", type=float, default=600, help="seconds per model checker engine")
    p.add_argument("--cuts", action="store_true",
                   help="prove each cut's own assertions and the contracts between cuts "
                        "(with -o M.lean: write MCut<Sub>Inv.lean and MCutContracts.lean)")
    p.add_argument("--workdir", help="keep the BTOR2, the checker's log and the Lean bundle here")
    p.add_argument("--vcd", help="where to write the counterexample VCD for a flat proof")
    p.set_defaults(func=cmd_prove)

    from asiclib.cover import DEFAULT_BOUND

    p = sub.add_parser("cover", help="search for bounded reachability witnesses for embedded covers")
    _add_design_args(p)
    p.add_argument("--bound", type=int, default=DEFAULT_BOUND, help="last cycle to search, starting at cycle zero")
    p.add_argument("--timeout", type=float, default=60, help="seconds per cover per solver")
    p.add_argument("--workdir", help="keep solver inputs and witness files here (default .asiclib/covers)")
    p.add_argument("--json", action="store_true", help="print cover results as JSON")
    p.set_defaults(func=cmd_cover)

    p = sub.add_parser("safety", help="generic safety checks: memory addresses, unique cases, FSM health")
    _add_design_args(p)
    p.add_argument("--fsm", action="append", metavar="REG", help="also treat REG as an FSM state register")
    p.add_argument("--terminal", action="append", metavar="REG=V[,V]", help="FSM states allowed to be stuck")
    p.add_argument("--pmux-full", action="append", metavar="FILE:LINE",
                   help="the case statement at FILE:LINE must always match an item")
    p.add_argument("--pmux-unique", action="append", metavar="FILE:LINE",
                   help="the case statement at FILE:LINE matches at most one item (without `unique`)")
    p.add_argument("--no-memory", action="store_true", help="skip memory address checks")
    p.add_argument("--no-pmux", action="store_true", help="skip case select checks")
    p.add_argument("--no-fsm-detect", action="store_true", help="only check FSMs given with --fsm")
    p.add_argument("--bound", type=int, help="cycles for the FSM state reachability search")
    p.add_argument("--timeout", type=float, help="seconds per proof")
    p.add_argument("--workdir", help="keep proofs, witnesses and VCDs here (default .asiclib/safety)")
    p.add_argument("--json", action="store_true", help="print the results as JSON")
    p.set_defaults(func=cmd_safety)

    p = sub.add_parser("check", help="run every step that applies to a design and write a report")
    p.add_argument("design", help="design.toml")
    p.add_argument("--only", action="append", choices=config.STEPS,
                   help="run only this step (repeatable; inventory and model always run)")
    p.add_argument("--report", help="directory for report.md and report.json (default <workdir>/report)")
    p.add_argument("--json", action="store_true", help="print the report as JSON")
    p.add_argument("--sarif", metavar="PATH", help="also write SARIF 2.1.0 findings here (GitHub Code Scanning)")
    p.add_argument("--workdir", help="keep the tools' files here (default .asiclib next to the design.toml)")
    p.add_argument("--no-cache", action="store_true", help="run checks without reading or writing cached results")
    p.add_argument("--cache-dir", help="store cached results here (default <workdir>/cache)")
    p.set_defaults(func=cmd_check)

    p = sub.add_parser("cache", help="inspect or clear cached check results")
    cache_commands = p.add_subparsers(dest="cache_command", required=True)
    for command, help_text in (("info", "show where and how many results are cached"),
                               ("clear", "remove cached check results")):
        action = cache_commands.add_parser(command, help=help_text)
        action.add_argument("--workdir", default=".asiclib", help="work directory (default .asiclib in the current directory)")
        action.add_argument("--cache-dir", help="cache directory (default <workdir>/cache)")
        action.set_defaults(func=cmd_cache)

    p = sub.add_parser("worker", help="opt-in persistent Lean worker daemon (skips the cold start)")
    p.add_argument("action", choices=("start", "stop", "status"))
    p.add_argument("--workers", type=int, help="Lean processes the daemon may run (start; default min(4, CPUs))")
    p.add_argument("--idle-timeout", type=float, default=1800.0,
                   help="seconds without requests before the daemon exits; 0 never (start; default 1800)")
    p.add_argument("--json", action="store_true", help="print the status as JSON (status)")
    p.set_defaults(func=cmd_worker)

    p = sub.add_parser("difftest", help="compare the generated model with iverilog on random stimulus")
    _add_design_args(p)
    p.add_argument("--cycles", type=int, default=500)
    p.add_argument("--reset-cycles", type=int, default=2, help="cycles the reset is held at the start")
    p.add_argument("--cut", action="store_true", help="test the composed (cut) model instead")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--stimulus", help="input vectors from a file (header of input names, one row per "
                                      "cycle) instead of random stimulus")
    p.add_argument("--trace", help="write the model's output trace here")
    p.add_argument("--rtl-trace", help="write iverilog's output trace here")
    p.add_argument("--vcd", help="where to write the VCD on a mismatch")
    p.add_argument("--zero-init", action="store_true",
                   help="simulate the RTL with every register and memory starting at 0, as the model does "
                        "(separates power-on x effects from model mismatches)")
    p.add_argument("--timeout", type=float, default=900, help="seconds for each simulator")
    p.add_argument("--workdir", help="keep the generated testbench, Lean file and Yosys output here")
    p.set_defaults(func=cmd_difftest)

    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except ASIClibError as exc:
        print(f"asiclib: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
