# AGENTS.md — `unbound-logic/logic-spec`

This repository is the living specification (`logic-spec`) under the `unbound-logic` organization for designing an end-to-end logic system from first principles. This file is the tool-agnostic Single Source of Truth for this repository's epistemic stance, reasoning guardrails, and workflow, within the organization charter cited in §1.

## 1. Epistemic Stance

- The epistemic stance is in [`inquiry-guardrails`](docs/rules/inquiry-guardrails.md).

## 2. Collaboration & Reasoning Guardrails

Guardrails 1 to 4, the Anti-Inertia Audit, the Constructive Socratic Challenge, Terminology Hygiene and the Anti-Triviality Test, are in [`inquiry-guardrails`](docs/rules/inquiry-guardrails.md).

5. The Claim Status Ladder, with the labels of definitions, the identifiers of claims and the tests bound to them, is in [`claim-status`](docs/rules/claim-status.md).

## 3. Language Split

- The language of artifacts and of the dialogue is in [`agent-conduct`](docs/rules/agent-conduct.md).

## 4. Workflow & Build-from-Zero Policy

- The confirmation each change needs is [`confirm-before-changing`](docs/rules/agent-conduct.md#confirm-before-changing).
  - A pull request that changes a file `.github/CODEOWNERS` assigns to the maintainer merges only after the maintainer approves it on GitHub as code owner. Those files are the gate files (the workflows, the mutation pipeline and the settings of what `npm run verify` runs), the Lean proofs of `formal/` (their axiom check decides what the `formal` check accepts, and their statements fix what a proof proves), this file with `CLAUDE.md` and `SECURITY.md`, the citation metadata `CITATION.cff` (each GitHub Release publishes it to Zenodo's permanent record), and the normative files (`spec/`, `docs/design-review.md`, `docs/glossary.md`, `test/oracle/AMBIGUITIES.md`). That approval is the explicit confirmation of the change as written, and ratified specification files change only so.
  - Any other pull request, such as one that changes only `src/` and tests, merges once the required checks pass, under the confirmation of its work.
  - A `v*` tag, a change of the repository's settings, and any change that reaches `main` other than by a pull request still need the maintainer's explicit confirmation each time. Before a `v*` tag, the release rule (`mutation-triage-and-sharding` in `docs/design-review.md`) also requires `npm run release-blockers -- --release vX.Y.Z` to pass for the tag's version, so that no row of that ledger targeting the release or an earlier one stays open (`governance-release-blockers`). Once the checks of the tag pass, the GitHub Release of that tag, not a draft, is published under the same confirmation; Zenodo archives every published Release under the repository's concept DOI, so no Release is published for another tag (`governance-zenodo-archiving` in `docs/design-review.md`).
- **Demand-Driven Repository Structure**: Grow the repository strictly as `[Decided]` (or stronger) decisions require; do not pre-create speculative folders. Expected evolution as consensus accumulates:
  - `AGENTS.md` — guardrails, stance, and workflow (Single Source of Truth).
  - `README.md` — concise charter and reading map (added once the charter is ratified).
  - `docs/` — foundational records as needed (e.g., `assumptions-audit.md`, `glossary.md`, and the ledger `design-review.md`, whose rows record ratified choices and excluded alternatives under stable slug keys).
  - `spec/` — formal specification documents, created only after core primitives and architecture reach `[Decided]`.
- **dev-method**: This repository follows dev-method 1.8.0, pinned in `dev-method.json` and vendored in `.dev-method/1.8.0/`, and `npm run verify` runs its checks. Each exception in `dev-method.json` names a principle not yet met, or with a `part` a part of one that review holds, and the todo that ends it; the todos, each with its next trigger, are in `docs/todo.md`, and a daily scheduled run fails once a trigger's date has come (`.github/workflows/scheduled.yml`). A new record takes a slug key, never a serial number: only the claim identifiers that `labels` lists stay numbered. The method's checks also read the slugs that `anchorSources` declares (the oracle's readings, the audit reproductions and the rows of the table of open tensions), so a new one takes its source's form: a heading that is its slug, or a row whose first cell is `<a id="slug"></a>` followed by the slug in backticks.

## 5. Git & Commit Conventions

- The commits are in [`agent-conduct`](docs/rules/agent-conduct.md).
- A pull request merges only when its required checks pass: `verify (22)` and `verify (24)`, which run `npm run verify`, or only its documentation checks, `npm run verify:docs`, on a pull request that changes only Markdown documents under `docs/` or at the top level, which it adds or modifies (`governance-verify-once` in `docs/design-review.md`), and `mutation gate`, which fails on an unexplained survivor (`Survived` or `NoCoverage`) or a `Timeout` among the mutants on the lines of `src/` it changes (`mutation-triage-and-sharding` in `docs/design-review.md`), and `formal`, which builds the Lean proofs of `formal/`, fails on a declaration that depends on an axiom beyond `propext` and `Quot.sound`, and compares the Lean evaluator with the oracle and the kernel (`formal-lean-sealing` in `docs/design-review.md`). A pull request that changes a code-owner file also needs the maintainer's approval (§4).
- Merge by rebase only, which keeps the history of `main` linear; never squash, never create a merge commit, and never force-push, rewrite, or delete `main`.
