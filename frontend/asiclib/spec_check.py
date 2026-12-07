"""Tier-2 formal specification check: the user's Lean theorem about the RTL model.

A `[spec]` table of `design.toml` names a Lean file and one theorem in it. The
theorem is about the model generated from the RTL (`Gen.<Name>.machine`), written
by hand against `ASIClib` (typically `BoundedRefines` of a clean reference
machine, or any safety statement). `prove` checks it end to end:

1. the *current* RTL is emitted as a Lean module and compiled to an `.olean`.
   The worker passes its environment along to the next step. The standalone
   compiler loads the new module from the work directory first on `LEAN_PATH`;
2. the user's file is compiled against that module; any Lean error fails;
3. `ASIClib.Audit` audits the theorem: it must be a theorem (not an `axiom`), have
   the expected statement (or mention the model's namespace), and depend on no
   `sorryAx` or unapproved axiom; with `allow_compiled = false` also on no
   compiled-evaluation axiom (`bv_decide`, `native_decide`).

Nothing here is trusted by Lean; these are checks that "proved" is a proof of the
statement the design asked for.
"""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import tempfile
import time

from asiclib import audit, emit_lean, lean_worker, tools
from asiclib.config import Design
from asiclib.errors import ASIClibError
from asiclib.ir import Model


@dataclass
class SpecResult:
    ok: bool
    theorem: str
    axioms: list[str]
    compiled: bool
    seconds: float
    summary: str
    log: str = ""

    def render(self) -> str:
        head = f"spec {self.theorem}: {'PROVED' if self.ok else 'FAILED'} ({self.summary}, {self.seconds:.1f} s)"
        return head if self.ok else head + ("\n" + self.log[-4000:] if self.log else "")


_ENV_CACHE: dict[Path, tuple[list[str | Path], str]] = {}


def _lean_env() -> tuple[list[str | Path], str]:
    """The `lean` binary and the `LEAN_PATH` that `lake env` provides in the Lean project."""
    if not tools.is_run_patched():
        return tools.lean_env()
    root = tools.lean_root()
    if root in _ENV_CACHE:
        return _ENV_CACHE[root]
    import sys
    probe = "import os, shutil; print(shutil.which('lean') or ''); print(os.environ.get('LEAN_PATH', ''))"
    r = tools.run([tools.require("lake"), "env", sys.executable, "-c", probe], root, timeout=60)
    lines = r.stdout.splitlines()
    if r.returncode != 0 or len(lines) < 2 or not lines[0].strip():
        raise ASIClibError(f"could not find the Lean binary through `lake env` in {root}:\n{r.stdout[-2000:]}")
    found = ([Path(lines[0].strip())], lines[1].strip())
    _ENV_CACHE[root] = found
    return found


def _fail(theorem: str, t0: float, summary: str, log: str,
          axioms: list[str] | None = None, compiled: bool = False) -> SpecResult:
    return SpecResult(False, theorem, axioms or [], compiled, time.monotonic() - t0, summary, log)


def _expected_check(spec, ns: str) -> str:
    if spec.ref_machine and spec.ref_init:
        expected = (f"ASIClib.BoundedRefines {ns}.machine {ns}.init "
                    f"{spec.ref_machine} {spec.ref_init} {spec.premise}")
        return audit.audit_line(spec.theorem, expected_type=expected, allow_compiled=spec.allow_compiled)
    if spec.statement:
        return audit.audit_line(spec.theorem, expected_type=spec.statement, required_ns=ns,
                                allow_compiled=spec.allow_compiled)
    return audit.audit_line(spec.theorem, required_ns=ns, allow_compiled=spec.allow_compiled)


def prove(model: Model, design: Design, workdir=None, timeout: float = 3600.0) -> SpecResult:
    """Check the design's `[spec]` theorem against the model of its current RTL."""
    spec = design.spec
    if spec is None:
        raise ASIClibError("no [spec] declared")
    ns = spec.namespace or f"Gen.{model.name}"
    mod_name = spec.model_module or f"Gen.{model.name}"
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="asiclib-spec-") as tmp:
        work = Path(workdir).resolve() if workdir else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        mod_src = work / (mod_name.replace(".", "/") + ".lean")
        mod_src.parent.mkdir(parents=True, exist_ok=True)
        mod_text = emit_lean.emit(model, ns)
        mod_src.write_text(mod_text, encoding="utf-8")
        mod_olean = mod_src.with_suffix(".olean")
        mod_olean.unlink(missing_ok=True)

        spec_src = work / "ASIClibUserSpec.lean"
        spec_text = spec.file.read_text(encoding="utf-8")
        spec_src.write_text(spec_text, encoding="utf-8")
        spec_olean = work / "ASIClibUserSpec.olean"
        spec_olean.unlink(missing_ok=True)

        audit_src = work / "SpecAudit.lean"
        audit_text = "\n".join([
            f"import {mod_name}",
            "import ASIClibUserSpec",
            "import ASIClib.Audit",
            "",
            "set_option autoImplicit false",
            "",
            _expected_check(spec, ns),
            "",
        ])
        audit_src.write_text(audit_text, encoding="utf-8")

        model_failure = "the generated RTL model did not compile"
        spec_failure = f"the specification file {spec.file.name} did not compile"
        _, extra_imports = lean_worker.split_imports(spec_text, extra_covered={mod_name})
        chain = None
        if not extra_imports and lean_worker.available():
            chain = lean_worker.check_chain([
                {"file": str(mod_src), "source": mod_text, "module_name": mod_name,
                 "warning_as_error": False, "olean_out": str(mod_olean)},
                {"file": str(spec_src), "source": spec_text, "module_name": "ASIClibUserSpec",
                 "warning_as_error": False},
                {"file": str(audit_src), "source": audit_text, "module_name": "SpecAudit",
                 "warning_as_error": False},
            ], timeout=timeout)

        if chain is None:
            lean_cmd, base_path = _lean_env()
            root = tools.lean_root()
            env = {"LEAN_PATH": f"{work}{os.pathsep}{base_path}" if base_path else str(work)}
            for source, olean, failure in ((mod_src, mod_olean, model_failure),
                                           (spec_src, spec_olean, spec_failure)):
                r = tools.run([*lean_cmd, "-R", work, "-o", olean, source], root,
                              timeout=timeout, env_overrides=env)
                if r.returncode != 0 or not olean.is_file():
                    return _fail(spec.theorem, t0, failure, r.stdout)
            r = tools.run([*lean_cmd, audit_src], root, timeout=timeout, env_overrides=env)
            ok, stdout = r.returncode == 0, r.stdout
        else:
            ok, failed_step, outputs = chain
            stdout = outputs[-1] if outputs else ""
            if not ok and failed_step in (0, 1):
                return _fail(spec.theorem, t0, (model_failure, spec_failure)[failed_step], stdout)

        ar = audit.parse_audit(stdout, [spec.theorem])
        compiled = any(rec.compiled for rec in ar.records)
        ok = ok and "error" not in stdout and ar.ok
        if not ok:
            reason = ar.error or "the Lean audit rejected the theorem"
            return _fail(spec.theorem, t0, reason, stdout, ar.axioms, compiled)
        kind = "compiled eval" if compiled else "pure kernel"
        axioms = ", ".join(ar.axioms) if ar.axioms else "none"
        return SpecResult(True, spec.theorem, ar.axioms, compiled, time.monotonic() - t0,
                          f"{kind}, axioms [{axioms}]", stdout)
