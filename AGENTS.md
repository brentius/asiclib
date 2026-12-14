# ASIClib project instructions

## Project context and role files

ASIClib turns supported Yosys-elaborated Verilog/SystemVerilog into a step-by-step Lean model and proves properties about it: RTL ≡ gate netlist, revision ≡ revision, reset convergence, embedded assertions, interface protocols, cuts, and optional Tier-2 specs. Untrusted engines (pono IC3, ABC PDR, btormc, the SAT solver behind `bv_decide`) search; the Lean kernel checks. Public repo: https://github.com/brentius/asiclib (Apache-2.0). Metronome (`../metronome`) is the first client; ns_mu is the second.

Start with the root README, `docs/SPEC.md` (the user-facing contract and trusted base), `docs/PLAN.md` (rationale and milestones) and, when available, `BOTS/PLANS/README.md`; then relevant source, recent changes and task-specific records. Check Git status and preserve unrelated work. Verify documented claims against current source and test evidence; docs can lag the code.

For subsystem work or specialist delegation, read `BOTS/AGENTS/README.md` and `COMMON.md`, then the relevant role file. For coordination across subsystems, also read `ORCHESTRATOR.md`. Treat these as project instructions and assignment references, not automatically registered or running agents. If the local role files are absent, use the policy below and current repository evidence.

Keep persistent role guidance in `BOTS/AGENTS/` and changing plans, status and decisions in `BOTS/PLANS/`. `BOTS/` is Git-ignored; verify its availability in other checkouts. During parallel work, the main agent owns updates to `STATUS.md` unless it assigns that file explicitly.

## Repository layout

| Path | Contents |
|---|---|
| `lean/ASIClib/` | Proved Lean library: `Machine`, `Cells`, `Equiv`, `Invariant`, `MemInvariant`, `Protocol`, `Scenario`, `Loop`, `Refine`, `Expect`, `Audit`, `Export`, `Worker`. No `native_decide`, no `sorry` |
| `lean/ASIClibTest/` | Smoke tests and examples; `Gen/` holds generated models committed as fixtures |
| `frontend/asiclib/` | Python CLI (`asiclib`): Yosys recipe, netlist IR, Lean emitter, difftest, model checkers, equivalence, reports |
| `frontend/tests/` | pytest suite; tests needing Yosys, iverilog or Lean skip themselves when the tools are absent |
| `examples/` | Small designs with `design.toml`, used by tests, the tutorial and CI |
| `clients/metronome/`, `clients/ns_mu/` | Client configs and adapters; they need separate HDL checkouts or fetched Liberty files |
| `docs/` | `SPEC.md`, `TUTORIAL.md`, `DEVELOPMENT.md`, `PLAN.md`, `HARVEST.md` |
| `scripts/setup-dev.ps1` | Windows development setup |
| `BOTS/AGENTS/`, `BOTS/PLANS/` | Local agent role files and changing plans, status, decisions (Git-ignored) |

## Build, test and tools

- Tools: OSS CAD Suite 2026-10-22 (the version CI pins) at `~/tools/oss-cad-suite` (or `ASICLIB_OSS_CAD`), elan/Lake at `~/.elan/bin` with the toolchain in `lean-toolchain`. Neither is on the default `PATH` here; prepend `~/tools/oss-cad-suite/bin` and `~/.elan/bin`. `asiclib doctor` reports what it finds.
- Lean: `lake build` from the repo root (warnings are errors). Python: `python -m pip install -e '.[test,lint]'`, then `python -m pytest -q -n auto --dist worksteal` and `ruff check frontend`. CI (`.github/workflows/ci.yml`) runs Python 3.15: a no-tools job, a full job with the pinned suite, a weekly canary on the latest suite, and a distribution smoke test.
- Regenerated fixtures in `lean/ASIClibTest/Gen/` must come from the CLI (`asiclib gen …`), never hand edits.
- Run output goes to `.asiclib/` beside each design and scratch work to `.work/`; both are ignored. Do not commit reports, VCDs or caches.

## Soundness and evidence

The trusted base is listed in `docs/SPEC.md` section 5. Do not widen it silently: a change that makes a PASS depend on something new (an axiom, an unchecked transformation, a cached or engine-produced result not re-checked in Lean) must be called out, documented in SPEC.md and recorded as a decision. `ASIClib` generic theorems depend only on `propext` and `Quot.sound`; `native_decide` stays in instances and `ASIClibTest`. Fail closed: unsupported constructs are rejected with a named error, never approximated.

Distinguish **kernel-checked**, **checked by compiled evaluation** (`bv_decide`, `native_decide`), **differentially tested** (iverilog/Yosys `eval` on the exercised stimulus), **engine-reported but not re-proved**, and **assumed** results. Record tool versions, design, config and command for any claim about a client design. A passing test suite does not prove a design outside the supported scope.

Keep `CHANGELOG.md` (Unreleased), `docs/SPEC.md` and the README in step with user-visible behaviour, CLI flags, `design.toml` keys and report fields. Coordinate changes to the report schema, exit codes, `design.toml` format and the Lean API surface across code, tests and docs, and record the decision.

## Workflow skills

Personal sol-loop and full-stop skills are available. Use them when requested, not for every task. An explicit sol-loop request, or full-stop on a substantive implementation change, authorizes one GPT Sol reviewer at medium effort with a default budget of three total rounds, unless the user specifies otherwise. This exception to the DeepSeek default applies only to the requested review. Honor an explicitly named model or effort, report unavailable reviewers and never silently substitute. Full-stop leaves work ready for user approval and never merges; evidence and authorization requirements still apply.

## Autonomy and completion

Carry the user's authorized task through implementation, integration and proportionate verification. Make routine implementation choices, resolve ordinary problems, and complete reversible work within scope without repeatedly seeking approval. Authorization persists across turns. Explain material assumptions and decisions in the handoff.

Ask the user only when missing information, an unresolved consequential conflict, or a decision outside the authorized scope genuinely prevents progress. Continue independent work while waiting. Do not treat delegation, an ordinary bug, a failed check, or a routine integration decision as a reason to stop. Preserve unrelated user work. Obtain explicit authorization before pushing, tagging or publishing a release, editing a client repository (Metronome, ns_mu), destructive changes, or other irreversible actions.

## Context retrieval and handoffs

Use `BOTS/PLANS/README.md` as a routing index. Read the status and decision sections relevant to the assignment, then the applicable plan and evidence. Search headings, dates and task terms before opening long records; do not load the whole plans folder into every agent. Newer applicable user decisions supersede older plans, but claims still need source or observed evidence.

At a meaningful checkpoint, update a concise current handoff near the top of `STATUS.md` in place: objective, verified delta, evidence paths and revision, unresolved issue and next action. Aim for 300-500 words for that current section; retain detailed history in existing records. Create another Markdown file only for a distinct maintained plan, contract or substantial analysis. The orchestrator owns shared status updates during parallel work.

Give a delegate a bounded brief with intent, owned paths, baseline revision, constraints, acceptance checks and selected context or evidence paths. Confirm those files exist in its checkout. BOTS records are local-only unless explicitly carried over; recover missing context from the source and available records. Do not copy credentials or assume an old summary is current.

## Using subagents

### When to delegate

Proactively use actual subagents when delegation materially improves speed, coverage or confidence. Delegation within an authorized task needs no additional user approval.

- Delegate independent investigations or implementation work that can proceed in parallel.
- Delegate focused searches, document analysis or repetitive work with clear outputs.
- Use independent review for a substantial change, a soundness-relevant change, an uncertain conclusion or an important assumption.
- Assign bounded specialist work whose result the main agent can evaluate.

Work directly when a task is small, tightly sequential, already understood, or coordination would cost more than it saves. Avoid duplicate investigations without a specific reason. If subagent tools are unavailable, complete the work directly and report any material limitation; role files alone do not create running subagents.

### How to delegate

Give each subagent a clear question or deliverable, relevant inputs and constraints, files it may edit or a read-only assignment, completion criteria, proportionate checks, and a request for concise findings with evidence and remaining issues. Include essential project constraints (trusted base, fail-closed rule, tool paths) in the assignment rather than assuming the subagent inherits every instruction file.

Give each edited file one owner at a time. Parallel implementation should use separate files or isolated worktrees where appropriate. Read-only review may run alongside implementation. Require coordination before editing another agent's files.

Subagents may resolve routine problems within their assignments. They report blockers and substantive disagreements to the main agent. The main agent continues useful independent work, evaluates evidence, resolves routine conflicts, integrates results, and verifies the combined outcome. Escalation from a specialist means reporting to the main agent; only decisions meeting the autonomy criteria above need user input.

Keep handoffs brief: completed work, changed files, relevant evidence or checks, and remaining issues. Summarize the combined outcome to the user.

### Models and token spend

- Use DeepSeek V4.1 Flash 1017 on OpenCode Go (`opencode-go/deepseek-v4.1-flash`) for subagents by default. Only use other models for subagents if deemed necessary. This takes precedence over other project guidance on subagent model selection.
- Select the model and reasoning effort explicitly at launch where supported. Prefer the lowest reasoning effort sufficient for the task. If a model the user explicitly requested is unavailable, report the limitation and complete suitable work directly.
- Pass only relevant context, keep assignments focused, and request concise outputs. Avoid unnecessary full-history copies, repeated file reads, redundant checks, and excessive polling. Long Lean builds and full test runs belong in one place, not repeated per agent.
- Check the selected model when the environment exposes it. These instructions guide delegation; model selection must also be set in the actual launch parameters or agent configuration.

## Superpowers skills

Superpowers is enabled for this project as a Claude Code plugin (`superpowers@claude-plugins-official`, project scope, in `.claude/settings.json`). At the start of a conversation, invoke the `using-superpowers` skill, then use the relevant skills (brainstorming, writing-plans, test-driven-development, systematic-debugging, verification-before-completion and so on) for the task. Restart Claude Code if the skills do not appear.

These project instructions and the user's instructions take precedence over Superpowers defaults. In particular, keep changing plans, design specifications and decisions in `BOTS/PLANS/` rather than Superpowers' default docs location; use the subagent models set above; preserve unrelated work; and apply the authorization and proportionate-verification rules above. Resolve routine reversible work within the authorized task without adding approval gates solely because a skill suggests them.

The plugin is specific to Claude Code. Codex would need the skills copied into `.agents/skills/`; this has not been done here.
