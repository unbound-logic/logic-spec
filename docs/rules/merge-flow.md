# Merge flow

How a change reaches `main`: through a pull request, merged by rebase once its required checks pass and, for a file the code owners hold, once the maintainer approves it, under settings of the forge that the maintainer makes.

## merge-by-rebase

**Pull requests merge by rebase alone, and the history of main stays linear.**

**Status:** active
**Check:** forge `merge-method-rebase`; forge `main-has-no-merge-queue`; forge `main-requires-linear-history`; forge `main-blocks-force-push`; forge `main-blocks-deletion`; unchecked: the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31.940Z, which held no actor when Norman read it on 2026-12-13, whether a branch protection rule of `main` requires a merge queue, and the repository's merge methods, which hold the pull requests to other branches, none of which the scheduled run can read

`main` takes changes only through pull requests, merged by rebase alone, with linear history required and no merge queue. A rebase merge keeps each commit as written, so the commit rules of [`conventional-commits`](agent-conduct.md#conventional-commits) and [`small-scoped-commits`](agent-conduct.md#small-scoped-commits) hold for each commit, and the commits the [design review ledger](../design-review.md) cites by title stay on `main`.

Merge by rebase only, which keeps the history of `main` linear; never squash, never create a merge commit, and never force-push, rewrite, or delete `main`.

## required-checks

**A pull request merges only when its four required checks pass.**

**Status:** active
**Check:** forge `main-requires-checks`; job `verify` of `.github/workflows/verify.yml`; job `gate` of `.github/workflows/mutation-gate.yml`; job `formal` of `.github/workflows/formal.yml`; unchecked: the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31.940Z, which held no actor when Norman read it on 2026-12-13, a list the scheduled run cannot read

`verify (22)` and `verify (24)` (`.github/workflows/verify.yml`, `npm run verify` on the merge commit GitHub makes of the pull request, or `npm run verify:docs` alone when it changes only Markdown documents, as [`docs-only-pull-requests`](ci-checks.md#docs-only-pull-requests) has it), and `mutation gate` (`.github/workflows/mutation-gate.yml`), the diff gate of [`mutation-diff-gate`](mutation-runs.md#mutation-diff-gate): it fails when the plan or a shard fails, when Stryker cannot start, when the shards' reports do not hold the plan's mutants exactly once, when the run has a problem, such as an unconfirmed kill or a shard whose deadline left runs unstarted ([`mutation-stop-verdicts`](mutation-runs.md#mutation-stop-verdicts), [`shard-deadlines`](mutation-runs.md#shard-deadlines)), or when the lines of `src/` the pull request changes hold an unexplained survivor (`Survived` or `NoCoverage`) or a `Timeout`; a pull request that changes no line of `src/` runs no mutant.

`formal` (`.github/workflows/formal.yml`, [`lean-proofs`](lean-proofs.md)) is a fourth required check from 2026-11-29: it builds the Lean proofs of `formal/`, fails on a declaration that depends on an axiom beyond `propext` and `Quot.sound`, and compares the Lean evaluator with the oracle and the kernel; the ruleset of `main` ([`forge-settings`](merge-flow.md#forge-settings)) requires it with the other three. Each required check comes from a workflow that runs on every pull request with no `paths:` filter, since a required check that never reports holds the pull request, and the mutation gate is reported by one job that runs whatever became of the jobs before it (`if: always()`), since GitHub counts a skipped job as passing. `verify` runs on no push of a branch: only on pull requests, on tags and when started by hand ([`no-second-verify-run`](ci-checks.md#no-second-verify-run)), so that a branch's push cannot report checks of the same names in place of its pull request's run.

## code-owner-approval

**A pull request that changes a code-owner file merges only with the maintainer's approval.**

**Status:** active
**Check:** forge `main-requires-code-owner-review`; unchecked: that `.github/CODEOWNERS` lists every file of the groups this rule names, and the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31.940Z, which held no actor when Norman read it on 2026-12-13, a list the scheduled run cannot read

`.github/CODEOWNERS` assigns these groups to the maintainer, and lists their files with the reason for each group:

- the gate files, which decide whether a change may merge and which a pull request could otherwise weaken in the same change that relies on them: the workflows, the mutation pipeline, the scheduled alarm, the decision whether a pull request changes only documents, the checks of the rules' Check lines and homes, the pin of dev-method, and what `npm run verify` runs and how strictly;
- the Lean proofs of `formal/` and the scripts of `test/formal/`, whose checks decide what the `formal` check accepts and whose statements fix what a proof proves;
- `AGENTS.md`, `CLAUDE.md` and `SECURITY.md`;
- the citation metadata, `CITATION.cff`;
- the normative files: `spec/`, `docs/rules/`, `docs/records/`, `docs/design-review.md`, `docs/glossary.md` and `test/oracle/AMBIGUITIES.md`.

The file is the list; this rule names its groups. A pull request that changes one of them needs the maintainer's approval, which is the explicit confirmation of [`confirm-before-changing`](agent-conduct.md#confirm-before-changing) for that change; any other, such as one that changes only `src/` and tests, merges once the required checks pass.

## forge-settings

**The settings outside the repository are made by the maintainer.**

**Status:** active
**Check:** forge `main-requires-pull-request`; forge `main-requires-code-owner-review`; forge `main-requires-checks`; forge `main-requires-up-to-date`; forge `main-requires-linear-history`; forge `merge-method-rebase`; forge `release-tags-restricted`; unchecked: the repository's merge methods, the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31.940Z, which held no actor when Norman read it on 2026-12-13, the bypass list of the ruleset `release-tags-create` at its version of 2026-12-12T18:41:18.021Z, which held only `unbound-logic-agent` when Norman read it on 2026-12-13, and whether a branch protection rule of `main` requires a merge queue, none of which the scheduled run can read, and the App's permissions and the organization's Actions policy, which neither the run nor the App can read

The App and its installation; the ruleset of `main`, which requires a pull request, code owner review, the required checks from GitHub Actions on a branch up to date with `main`, and linear history; the repository's merge methods, rebase alone; the App's place in the bypass list of the `release-tags-create` ruleset, for release tags; and the Actions policy that requires actions pinned by full SHA are GitHub settings, which the maintainer makes. The App needs the repository permissions Contents (read and write) and Pull requests (read and write), and Workflows (write) only to push a change to `.github/workflows/`.

## org-repositories-flow

**The flow extends to the organization's other repositories as each allows.**

**Status:** active
**Check:** unchecked: review, until each repository holds its own rules

The flow of this repository extends to the organization's other repositories as each allows. `unbound-logic/.github`, which holds the ratified charter, takes the ruleset of [`forge-settings`](#forge-settings) without required checks, since it has no workflow: pull requests merged by rebase alone with linear history, and a root `CODEOWNERS` that assigns every file to the maintainer, so that every change, the charter included, needs the maintainer's approval. `reviewer-notes` is private, and GitHub's free plan offers no rulesets for private repositories, so its agents only act as the App and push to its `main` directly; it holds reviewers' notes, not normative files. `boundary-spec` is empty: the App is installed on it, and it takes that ruleset and the checks of [`required-checks`](#required-checks) with its first commit and its continuous integration, since a pull request cannot create the branch it targets. The App is installed on these three repositories and on this one, the maintainer's fine-grained token is deleted, and the organization requires every action to be pinned to a full commit SHA.

## review-class-questions

**A fresh or outside review of a change answers in writing the review questions of the register of problem classes.**

**Status:** active
**Check:** unchecked: that each fresh reviewer and each outside review of a change answers every question of the register's review questions in writing, or says why one does not apply, which the maintainer reads before approving

The [review questions](../problem-classes.md#review-questions) of the register of problem classes ask one question for each class of spec semantics, the classes that the kernel, the oracle and the Lean proofs cannot see since they agree with the rule, and one for [`wrong-decision-premise`](../problem-classes.md#wrong-decision-premise). A fresh reviewer of a change, as dev-method's Review asks for, and an outside review of one, answer each question in writing, in the review's report: what the change does about it, or "not applicable" with the reason. A free-form review is still welcome beside the answers, but does not replace them. Each finding the review reports names its class, as [`problem-class-tags`](project-records.md#problem-class-tags) asks.
