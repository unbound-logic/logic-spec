# AGENTS.md

Every session in this repository reads two topic documents before anything else: [`inquiry-guardrails`](docs/rules/inquiry-guardrails.md), the stance and the guardrails of every inquiry here, and [`agent-conduct`](docs/rules/agent-conduct.md), how an agent works here. `CLAUDE.md` loads both with this file.

## The repository

`logic-spec` is the living specification of `UL-Core`, a logic system designed from first principles under a zetetic, inquiry-driven perspective: the specification of `spec/`, the TypeScript reference kernel of `src/` with its tests in `test/`, and the Lean proofs of `formal/`. [`README.md`](README.md) maps its documents.

## Where things are written

The rules in force are the topic documents of `docs/rules/`, one topic each; every rule there has a Status line and a Check line that names the checks holding it. Decisions and open problems are written where [`decision-home`](docs/rules/project-records.md#decision-home) routes them: a decision as a dated record of `docs/records/`, an open problem of the specification as a row of the [design review ledger](docs/design-review.md), and any other open item as a todo of [`docs/todo.md`](docs/todo.md).

## Reading map

- [`inquiry-guardrails`](docs/rules/inquiry-guardrails.md): always, before any claim or design choice.
- [`agent-conduct`](docs/rules/agent-conduct.md): always, before any change.
- [`claim-status`](docs/rules/claim-status.md): when a claim of `spec/` is labelled, cited, tested or proved.
- [`merge-flow`](docs/rules/merge-flow.md): when a change goes to `main`, and when one is reviewed.
- [`ci-checks`](docs/rules/ci-checks.md): when a workflow, or what it checks, changes.
- [`release-process`](docs/rules/release-process.md): before a tag or a release.
- [`mutation-runs`](docs/rules/mutation-runs.md): when `src/`, its tests or the mutation pipeline change.
- [`lean-proofs`](docs/rules/lean-proofs.md): when `formal/` changes.
- [`project-records`](docs/rules/project-records.md): when a rule, a decision, a todo or a review finding is written.

## Method

The repository follows dev-method 1.11.0, pinned in `dev-method.json`, and `npm run verify` runs its checks. Every pull request's description starts with a `## Declaration`, as [`method-pinned-and-run`](docs/rules/project-records.md#method-pinned-and-run) says.
