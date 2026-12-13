# Agent conduct

How agents and people work on this repository: the confirmation each change needs, the identity agents act as, the language of artifacts and of dialogue, and the commits.

## confirm-before-changing

**No file, commit or push without the maintainer's explicit confirmation.**

**Status:** active
**Check:** forge `main-requires-pull-request`; unchecked: that the maintainer confirmed the work, and the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31.940Z, which held no actor when Norman read it on 2026-12-13, a list the scheduled run cannot read

Do not create files, scaffold empty directories, record formal axioms into the repository, modify ratified specification files, commit, or push without explicit maintainer confirmation. Changes reach `main` only through pull requests ([`work-on-own-branch`](agent-conduct.md#work-on-own-branch)), and confirmation maps onto them as follows ([`merge-flow`](merge-flow.md)):

- The maintainer's confirmation of a piece of work, given in conversation or recorded in a decision record of `docs/records/` (or, for a decision made before the move, a `decided` row of the ledger), covers committing that work on a branch, pushing the branch, and opening a pull request for it. It covers nothing beyond the work confirmed.

## agents-act-as-app

**Agents act only as the GitHub App unbound-logic-agent.**

**Status:** active
**Check:** forge `main-requires-pull-request`; unchecked: that no agent uses a personal token, and the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31.940Z, which held no actor when Norman read it on 2026-12-13, a list the scheduled run cannot read

Agents push branches and open pull requests as a GitHub App, `unbound-logic-agent`, which the maintainer creates and installs on this repository; no agent pushes to `main`, and no agent uses a personal token. A pull request the App opens is authored by its bot, so the maintainer can approve it as code owner.

## work-on-own-branch

**Each change is committed on a branch of its own and proposed by a pull request.**

**Status:** active
**Check:** forge `main-requires-pull-request`; unchecked: that no agent uses a personal token, and the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31.940Z, which held no actor when Norman read it on 2026-12-13, a list the scheduled run cannot read

Commit on a branch of your own, never on `main`; push that branch, not `main`, and open a pull request against `main` as the GitHub App `unbound-logic-agent`, never with a personal token.

## artifacts-in-english

**Every repository artifact is written in English.**

**Status:** active
**Check:** unchecked: review

All files, specifications, ledger rows, code comments, and Git commit messages must be written in **English**. Original non-English philosophical terms (e.g., Greek, Sanskrit, Classical Chinese) may be included in parentheses alongside an operational English definition when precision requires it.

## dialogue-in-user-language

**The dialogue follows the user's language.**

**Status:** active
**Check:** unchecked: the conversation

Always match the language used by the user in conversation (do not switch the dialogue to English simply because the repository is in English).

## conventional-commits

**Commits are concise English Conventional Commits.**

**Status:** active
**Check:** unchecked: review of each commit title

Write concise English Conventional Commits:

- `meta:` — charter, guardrails, workflow, `AGENTS.md`
- `docs:` — assumption audits, glossary, ledger rows, `README.md`
- `spec:` — ratified formal specification changes
- `feat:` — reference kernel or executable implementation additions
- `test:` — executable test suite and adversarial verification additions
- `chore:` — repository maintenance or tooling

## small-scoped-commits

**Commits are small, atomic and scoped to confirmed changes.**

**Status:** active
**Check:** unchecked: review

Keep commits small, atomic, and strictly scoped to confirmed changes ([`confirm-before-changing`](agent-conduct.md#confirm-before-changing)). Rule text, and the decision record a change needs, land before that change or in the same commit, never after it in the same pull request, so that no commit's tree does what its own rules forbid.

## verify-each-commit

**Each commit passes npm run verify on its own.**

**Status:** active
**Check:** unchecked: CI verifies only the merge commit of a pull request

Run `npm run verify` before each commit: a rebase merge keeps every commit as written, so each must stand on its own.
