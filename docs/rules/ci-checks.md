# CI checks

What the continuous integration of this repository runs, and how: the hardening of its workflows, the documentation checks of a pull request that changes only documents, and the fast path and the cache of the Lean build.

## actions-hardened

**Every workflow is hardened against its supply chain.**

**Status:** active
**Check:** unchecked: the pins, checkouts, tokens and triggers of `.github/workflows/`, Dependabot's weekly updates in `.github/dependabot.yml`, the private reporting of `SECURITY.md`, and the organization's Actions policy, until the todo check-workflow-hardening

Every action is pinned by its full commit SHA, with its version in a comment beside it; every checkout keeps no credentials (`persist-credentials: false`); every workflow's token reads only (`contents: read`), and a job that needs more grants it to itself alone, as the `alarm` job of `.github/workflows/scheduled.yml` grants `actions: read` and its `issue` job `issues: write`; no workflow runs on `pull_request_target`; and Dependabot proposes the updates of the actions and of the npm packages weekly, one grouped pull request for each, but `@spec-family/spec-graph` in a pull request of its own ([`spec-graph-certified`](release-process.md#spec-graph-certified)) (`.github/dependabot.yml`). `SECURITY.md` sends vulnerability reports to private vulnerability reporting.

## no-second-verify-run

**Each tree is verified once.**

**Status:** active
**Check:** `test/docs-only.test.ts`

`.github/workflows/verify.yml` runs on no push to `main`. A tag, whatever its name, runs only `scripts/release-gate.ts` with the tag's name, the one check the tag adds to its commit's tree ([`release-blockers-at-tag`](release-process.md#release-blockers-at-tag)). What a run checks comes from an exhaustive table of events and kinds of ref, in `scripts/docs-only.ts`: a pull request as [`docs-only-pull-requests`](ci-checks.md#docs-only-pull-requests) decides, a tag, pushed or started by hand, only the release check, and a branch started by hand `npm run verify`; any other event or ref fails the job, so that no run reports `verify (22)` or `verify (24)` green having checked nothing. `formal` still builds each push to `main`, since that build is the cache pull requests read ([`lean-cache-from-main`](ci-checks.md#lean-cache-from-main)).

## docs-only-pull-requests

**A script decides whether a pull request changes only Markdown documents.**

**Status:** active
**Check:** `test/docs-only.test.ts`; unchecked: that the script and its tests are code-owner files

`scripts/docs-only.ts` decides whether a pull request changes only Markdown documents: its merge commit has two parents, and each file it changes against the first is a regular, non-executable file that it adds or modifies, at a path under `docs/` or at the top level that ends in `.md`. Anything else runs in full: another event, a checkout without both parents, an empty diff, a deleted, renamed or retyped file, a symbolic link, a file of `spec/` or `test/oracle/`, and output git does not give. The script and its tests are code-owner files, since a pull request's own copy decides.

## documentation-checks-split

**Every check that reads Markdown runs in npm run verify:docs.**

**Status:** active
**Check:** `test/docs-only.test.ts`

`npm run verify` is `npm run typecheck` followed by `npm run verify:docs`, every other check, and a test pins that split: a check stands outside `verify:docs` only if it reads no Markdown, which today only the typecheck shows. On a pull request of documents, `verify (22)` and `verify (24)` run `npm run verify:docs`, and `mutation gate` passes without a mutation run, since no mutant spans a document, and the steps of the run that read one, the tests, also run in `npm run verify:docs`; a decision that fails or is missing runs the mutation run. The required checks keep their names and report on every pull request, with no `paths:` filter.

## lean-docs-fast-path

**The formal check passes a pull request of documents without building.**

**Status:** active
**Check:** unchecked: the scope step of `.github/workflows/formal.yml`, read in review

On a pull request, the job lists the files its merge commit changes against its first parent, the tip of `main`, with a moved file listed under both paths. When the list is not empty and every file lies under `docs/` or `spec/`, is a Markdown file at the top level or is `LICENSE`, the job passes without building, since none of its steps reads those files. Any other file, an empty list or a checkout that is not a two-parent merge commit runs it in full; pushes to `main` and runs started by hand always run in full.

## lean-cache-from-main

**Only a push to main saves the Lean build that pull requests restore.**

**Status:** active
**Check:** unchecked: the restore and save steps of `.github/workflows/formal.yml`, read in review

A push to `main` builds from scratch and, once every step has passed, saves `formal/.lake` under the toolchain version and its commit. A full run of a pull request restores the latest such save, so Lake rebuilds only the modules whose sources changed, and a pull request's run never saves one.
