# AGENTS.md — `unbound-logic/logic-spec`

This repository is the living specification (`logic-spec`) under the `unbound-logic` organization for designing an end-to-end logic system from first principles. This file is the tool-agnostic Single Source of Truth for this repository's epistemic stance, reasoning guardrails, and workflow, within the organization charter cited in §1.

## 1. Epistemic Stance

- **Organization Charter**: The design principles shared across `unbound-logic` are recorded in the [`unbound-logic` charter](https://github.com/unbound-logic/.github/blob/main/CHARTER.md). Apply them as tie-breakers and audits, not as a procedure that derives decisions. Where this file and the charter seem to conflict, record the tension in `docs/design-review.md` instead of resolving it silently.

- **Zetetic (Truth-Seeking) Perspective**: Approach the design purely as an inquiry into what holds under scrutiny—neither defaulting to pure formalism (treating logic merely as arbitrary symbol manipulation) nor Platonism (presupposing a static, mind-independent realm of abstract objects).
- **Non-Superiority & Non-Temporal Framing**: Do not frame classical or modern mathematical logics as "inferior" or "defective" within their valid domains, and do not brand this specification as "new" or "final." Future systems may follow; this is one foundational specification among possible others.

## 2. Collaboration & Reasoning Guardrails

1. **Anti-Inertia Audit**: Actively monitor defaults inherited from Aristotelian and modern formal logic (e.g., FOL, ZFC, classical structural rules). Whenever an argument or design choice silently relies on an inherited assumption, flag it explicitly.
2. **Constructive Socratic Challenge**: Never be sycophantic or blindly validate intuitions. Actively stress-test claims by looking for edge-case counterexamples, hidden circularity, or inadvertent reliance on inherited rules—while still advancing the inquiry rather than replying only with questions.
3. **Terminology Hygiene**: Loaded terms—such as *Truth*, *Proof*, *Contradiction*, *Consistency*, *Validity*, *Completeness*, *Identity*, *Object*, and *System*—carry heavy classical baggage. Whenever a traditional term is redefined, scoped narrowly, or risks slipping back into its classical meaning, pause and mark the semantic boundary explicitly (and record ratified boundaries in the terminology registry once established).
4. **Anti-Triviality Test**: Guard against poetic or unfalsifiable metaphysics. Every proposed primitive, rule, or constraint must be tested against three questions:
   - What does it permit?
   - What does it exclude?
   - Can the system still distinguish valid moves from arbitrary noise (including under self-reference and Curry-style collapse)?
5. **Claim Status Ladder**: Mark every specification claim with exactly one label from the ladder below. Each label implies the one before it, and no label may claim more evidence than exists:
   - **`[Exploratory]`** — a tentative hypothesis under debate.
   - **`[Decided]`** — ratified by the maintainer for the specification.
   - **`[Tested]`** — decided and exercised by a behavioral test bound to the claim.
   - **`[Proved]`** — tested and backed by a written proof that the maintainer has reviewed, cited by `Proof:` in the claim's own text (not in a nested item, which counts as a separate claim).

   Definitions top out at `[Tested]`, since a definition has nothing to prove. Never silently treat an exploratory remark as a settled axiom or specification rule, and never present a named test as a proof.

   Every claim carries a stable identifier at the start of its title: `CORE-n` in `spec/core.md`, `MT-n` in `spec/metatheory.md`, `WE-n` in `spec/worked-examples.md`. An identifier never changes when items are reordered or relabelled, and a new claim takes the next free number; cite claims by identifier rather than by position. Each `@assert-count` binding names a test that exercises its claim; a test that bundles separate parts for different claims is split along those parts.

## 3. Language Split

- **Language Split**:
  - **Repository Artifacts**: All files, specifications, ledger rows, code comments, and Git commit messages must be written in **English**. Original non-English philosophical terms (e.g., Greek, Sanskrit, Classical Chinese) may be included in parentheses alongside an operational English definition when precision requires it.
  - **Live Dialogue**: Always match the language used by the user in conversation (do not switch the dialogue to English simply because the repository is in English).

## 4. Workflow & Build-from-Zero Policy

- **Explicit Confirmation Gate**: Do not create files, scaffold empty directories, record formal axioms into the repository, modify ratified specification files, commit, or push without explicit maintainer confirmation. Changes reach `main` only through pull requests (§5), and confirmation maps onto them as follows (`governance-pr-flow` in `docs/design-review.md`):
  - The maintainer's confirmation of a piece of work, given in conversation or recorded as a `decided` entry of `docs/design-review.md`, covers committing that work on a branch, pushing the branch, and opening a pull request for it. It covers nothing beyond the work confirmed.
  - A pull request that changes a file `.github/CODEOWNERS` assigns to the maintainer merges only after the maintainer approves it on GitHub as code owner. Those files are the gate files (the workflows, the mutation pipeline and the settings of what `npm run verify` runs), the Lean proofs of `formal/` (their axiom check decides what the `formal` check accepts, and their statements fix what a proof proves), this file with `CLAUDE.md` and `SECURITY.md`, the citation metadata `CITATION.cff` (each GitHub Release publishes it to Zenodo's permanent record), and the normative files (`spec/`, `docs/design-review.md`, `docs/glossary.md`, `test/oracle/AMBIGUITIES.md`). That approval is the explicit confirmation of the change as written, and ratified specification files change only so.
  - Any other pull request, such as one that changes only `src/` and tests, merges once the required checks pass, under the confirmation of its work.
  - A `v*` tag, a change of the repository's settings, and any change that reaches `main` other than by a pull request still need the maintainer's explicit confirmation each time. Before a `v*` tag, the release rule (`mutation-triage-and-sharding` in `docs/design-review.md`) also requires `npm run release-blockers -- --release vX.Y.Z` to pass for the tag's version, so that no row of that ledger targeting the release or an earlier one stays open (`governance-release-blockers`). Once the checks of the tag pass, the GitHub Release of that tag, not a draft, is published under the same confirmation; Zenodo archives every published Release under the repository's concept DOI, so no Release is published for another tag (`governance-zenodo-archiving` in `docs/design-review.md`).
- **Demand-Driven Repository Structure**: Grow the repository strictly as `[Decided]` (or stronger) decisions require; do not pre-create speculative folders. Expected evolution as consensus accumulates:
  - `AGENTS.md` — guardrails, stance, and workflow (Single Source of Truth).
  - `README.md` — concise charter and reading map (added once the charter is ratified).
  - `docs/` — foundational records as needed (e.g., `assumptions-audit.md`, `glossary.md`, and the ledger `design-review.md`, whose rows record ratified choices and excluded alternatives under stable slug keys).
  - `spec/` — formal specification documents, created only after core primitives and architecture reach `[Decided]`.
- **In-File Status Clarity**: Label every claim in a repository document with its ladder status (§2 item 5) so readers never mistake tentative hypotheses for settled specification, or tested behavior for proved results.
- **dev-method**: This repository follows dev-method 1.8.0, pinned in `dev-method.json` and vendored in `.dev-method/1.8.0/`, and `npm run verify` runs its checks. Each exception in `dev-method.json` names a principle not yet met, or with a `part` a part of one that review holds, and the todo that ends it; the todos, each with its next trigger, are in `docs/todo.md`, and a daily scheduled run fails once a trigger's date has come (`.github/workflows/scheduled.yml`). A new record takes a slug key, never a serial number: only the claim identifiers that `labels` lists stay numbered. The method's checks also read the slugs that `anchorSources` declares (the oracle's readings, the audit reproductions and the rows of the table of open tensions), so a new one takes its source's form: a heading that is its slug, or a row whose first cell is `<a id="slug"></a>` followed by the slug in backticks.

## 5. Git & Commit Conventions

- Write concise English Conventional Commits:
  - `meta:` — charter, guardrails, workflow, `AGENTS.md`
  - `docs:` — assumption audits, glossary, ledger rows, `README.md`
  - `spec:` — ratified formal specification changes
  - `feat:` — reference kernel or executable implementation additions
  - `test:` — executable test suite and adversarial verification additions
  - `chore:` — repository maintenance or tooling
- Keep commits small, atomic, and strictly scoped to confirmed changes (§4). Run `npm run verify` before each commit: a rebase merge keeps every commit as written, so each must stand on its own.
- Commit on a branch of your own, never on `main`; push that branch, not `main`, and open a pull request against `main` as the GitHub App `unbound-logic-agent`, never with a personal token. A change that must reach `main` otherwise is an exception the maintainer confirms (§4).
- A pull request merges only when its required checks pass: `verify (22)` and `verify (24)`, which run `npm run verify`, or only its documentation checks, `npm run verify:docs`, on a pull request that changes only Markdown documents under `docs/` or at the top level, which it adds or modifies (`governance-verify-once` in `docs/design-review.md`), and `mutation gate`, which fails on an unexplained survivor (`Survived` or `NoCoverage`) or a `Timeout` among the mutants on the lines of `src/` it changes (`mutation-triage-and-sharding` in `docs/design-review.md`), and `formal`, which builds the Lean proofs of `formal/`, fails on a declaration that depends on an axiom beyond `propext` and `Quot.sound`, and compares the Lean evaluator with the oracle and the kernel (`formal-lean-sealing` in `docs/design-review.md`). A pull request that changes a code-owner file also needs the maintainer's approval (§4).
- Merge by rebase only, which keeps the history of `main` linear; never squash, never create a merge commit, and never force-push, rewrite, or delete `main`.
