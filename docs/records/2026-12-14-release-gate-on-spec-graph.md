# Decide a release's blockers with spec-graph check --release

**Decided:** 2026-12-14 by Norman. He started the todo `switch-to-spec-graph-release` on 2026-12-13 with 「現在開 (Recommended)」 ("start it now (recommended)"). On 2026-12-14 he answered its open question with 「照建議 (建議)」 ("as recommended (recommended)"). The coordinator's review approved the design in its second round, and the manager session relayed the answers and settled one point by precedent.

## Context

**What the tag's check was.** The run of a `v*` tag performed one check of the ledger, the strict mode of `scripts/release-blockers.ts`.

- It read `docs/design-review.md` with a reader of its own.
- It decided the blockers itself.
- It checked the frontmatter of `spec/*.md`.

**What the todo asked.** spec-graph 0.29.0, which verify already runs, decides the same blockers with `spec-graph check --release vX.Y.Z` once `registers.untargeted` is `"major"`. The todo asked to let it decide, and to keep only what spec-graph does not do.

**How the two readers compare.** They were run side by side on the ledger at ten releases, and on a matrix of every status and target at eleven releases, and decided the same blockers. The comparison also found three differences, where spec-graph alone lets a tag pass that the script refused:

- **Form.** spec-graph reads every table it parses, with no allowlist. It let 31 of the script's 45 adversarial cases pass.
- **Status cells.** It reads a target anywhere in a status cell. It reads `open, blocks v0.7.0`, `open — before v0.7.0` and full-width parentheses as untargeted, so a minor release passes.
- **Key cells.** It skips a row whose key cell names nothing, so an anchor-only key cell hides its row.

**What the review found.** The design went through two rounds of the coordinator's review. The first found that `--release` forces only `malformed-release-target` to error. `unmet-release-target` follows the `severities` of `.spec-graph.json`, so a configuration that sets it to `off`, `warn` or `info` passes a release with an open targeted row. The first round also found that the gate passed its own arguments on to spec-graph, so an argument such as `--help` exits 0. Both were confirmed by running spec-graph 0.29.0.

## Options

- **(A) spec-graph alone.** Replace the script by `spec-graph check --release`. Rejected: it lets the three differences through, and it lets the configuration loosen the decision.
- **(B) Keep the script as the decider, and run spec-graph beside it.** Rejected: two deciders drift apart, and the todo exists to stop logic-spec deciding blockers with code of its own.
- **(C) spec-graph decides; logic-spec holds its input and certifies its reading.**
  - spec-graph is the only decider.
  - A script of logic-spec holds the configuration exactly and keeps the register's form an allowlist.
  - The same script compares its own reading of the register with spec-graph's, on the very run that decides.
  - The frontmatter check stays logic-spec's own.
- **On form violations, the open question.** Should a violation of the register's form fail verify? It could instead fail only at the next tag, as the script's report mode did, which never failed.

## Decision

**(C).** `npm run release-gate -- vX.Y.Z` runs `scripts/release-gate.ts`, which passes only when every part gives an exact 0. Each step below exits 2 when it fails, unless it says otherwise:

1. **The argument.** It accepts exactly one argument matching `v(0|[1-9]\d*).(0|[1-9]\d*).(0|[1-9]\d*)` and nothing else. The check runs before any part, so no argument reaches spec-graph.
2. **The tree.** `git status` must be empty, before and after the parts run. The gate prints the commit it read.
3. **spec-graph decides.** It runs spec-graph 0.29.0 directly, from the copy that `package-lock.json` pins, with the fixed arguments `check --release V --rule unmet-release-target=error --rule malformed-release-target=error --format json`.
   - Both release rules are errors whatever the configuration says.
   - It accepts spec-graph's answer only when its JSON report meets an exact contract of keys, types and values.
   - An open blocker exits 1.
4. **`scripts/register-form.ts` holds the input.**
   - `.spec-graph.json` must equal, value for value, the configuration the script holds, which has `registers.untargeted: "major"`.
   - Each register keeps the canonical form that the script's reader already required.
   - Its reading of each register must equal spec-graph's, field by field and in both directions.
   - A form violation or a disagreement exits 1, and a configuration that differs exits 2.
5. **`scripts/release-frontmatter.ts` checks the frontmatter.** Each `spec/*.md` gives the release's version, as text, and a date no earlier than its last change. An empty `spec/` exits 2.

The manager session folded four points of the code review of the pull request (2026-12-14, round 1) into steps 2 and 3:

- **The tree.** `git ls-files -v` must tag no tracked file lowercase (assume-unchanged) or `S` (skip-worktree), before and after the parts run, since `git status` shows no change to such a file.
- **Skipped files.** The report's `skipped` must be empty, as `suppressed` and `problems` must be. spec-graph 0.29.0 does not read a file over 20 MiB, and a `spec/` or `docs/` file it skips could hide a blocker. Its run of this repository on 2026-12-14, with the gate's arguments, skipped no file.
- **`ok` and the findings.** The report's `ok` must agree with its findings as well as with the exit status. spec-graph 0.29.0 declares its result's `ok` true when nothing at error severity was found, and writes the JSON `ok` from that count.
- **Timeouts.** Every git and spec-graph process that the three scripts start has a timeout of 300 s, and one that times out, is stopped by a signal or does not start exits 2.

On the open question Norman answered 「照建議 (建議)」 ("as recommended (recommended)") on 2026-12-14. He was asked whether verify now fails outright when the register's form is wrong. So `npm run verify` runs `register-form`, and a form violation fails the pull request that brings it, not the next tag.

The manager session settled by precedent who adds the CODEOWNERS lines. This change adds them for the gate's three scripts and their tests, in the commit that adds the files, as the pull request of `compare-forge-settings` did for its files. Norman's approval of the final head as code owner confirms them.

## Consequences

**What the tag runs.**

- `npm run verify` runs `npm run spec-graph` and `npm run register-form`.
- `npm run spec-graph` reports, per release target and for the next major release, the open rows the release waits on.
- The run of a `v*` tag runs `scripts/release-gate.ts` with the tag's name.
- The maintainer runs the same gate, `npm run release-gate -- vX.Y.Z`, after `npm ci`, on a clean checkout of the commit to tag, and confirms the tag by the commit it printed.

**What the gate refuses.** Whatever the script refused, the gate also refuses. Beyond that it refuses:

- any configuration but the one it holds;
- a dirty tree, or a tracked file that git marks assume-unchanged or skip-worktree;
- a disagreement between the two readers;
- a report outside the contract, including a Markdown parse problem in any file of the corpus, a skipped file, and an `ok` that disagrees with the findings;
- a release name other than `vX.Y.Z`;
- an empty `spec/`;
- a git or spec-graph process that does not finish within 300 s.

The gate also clears every `GIT_*` variable from the environment of git and spec-graph.

One deviation from the design: a register whose only row has an anchor-only key cell makes the gate exit 2, not 1, since spec-graph then lists no register, which breaches the report contract, so the gate still refuses.

**What goes.** `scripts/release-blockers.ts` and its test go once the gate is in place, together with:

- their own decision of the blockers;
- report mode;
- `npm run release-blockers`.

This change answers the "Reopen if" of the ledger row [`governance-release-blockers`](../design-review.md#governance-release-blockers), which named the switch to `spec-graph check --release` with `malformed-release-target` as an error and the deletion of the script; the row stays as written, since a ledger row is not amended.

**What is code-owned.** No file this change adds to the gate is ever outside `.github/CODEOWNERS`: the three scripts and their tests are owned from the commit that adds them.

**What upgrades cost.** An upgrade of spec-graph that changes its report fails verify on its own pull request, where the contract changes with the pin.

**Follow-ups.**

- The manager session routes two follow-ups to spec-family:
  - `--release` forcing `unmet-release-target`, or its documentation saying that it does not;
  - an optional strict register form.
- A new todo checks that a tagged commit is on `main`.
- The todo `switch-to-spec-graph-release` is deleted. The record of 2026-12-13 on dev-method 1.10.0 and spec-graph 0.29.0 linked to it, so the destination of that one link now points to this record, and its text is unchanged. Norman approved that edit on 2026-12-14 with 「核准改連結 (建議)」 ("approve the link change (recommended)").

**What this permits, excludes and rejects.**

- It permits one decider of the blockers, which spec-family maintains, while logic-spec keeps the form GitHub renders and the configuration under its own review.
- It excludes:
  - a gate that passes on a weakened configuration, on arguments it passes on, on a report it cannot read, or on a tree other than the commit to tag;
  - a register form violation that waits for the next tag.
- It rejects (A) and (B), for the reasons under Options.

**Reopen if:**

- spec-graph decides a blocker differently from the rule `release-blockers-defined` on a register that `register-form` accepts and agrees with;
- a register line that GitHub renders as an open targeted row passes both the form and the agreement unseen;
- a configuration that `register-form` accepts changes spec-graph's decision;
- spec-family makes `--release` decide something that `--rule` can no longer force.

## Rules changed

- [`release-target-syntax`](../rules/release-process.md#release-target-syntax): its check becomes `test/register-form.test.ts`.
- [`release-blockers-defined`](../rules/release-process.md#release-blockers-defined): the blockers are what `spec-graph check --release` reports, with `untargeted: "major"` and both release rules forced to error. `scripts/register-form.ts` holds the form and `.spec-graph.json`.
- [`release-blockers-strict`](../rules/release-process.md#release-blockers-strict): the gate is `npm run release-gate -- vX.Y.Z`, with its parts and exit codes.
- [`release-blockers-at-tag`](../rules/release-process.md#release-blockers-at-tag): verify runs `spec-graph` and `register-form`, and a tag runs `release-gate`.
- [`release-frontmatter-set`](../rules/release-process.md#release-frontmatter-set): names `scripts/release-frontmatter.ts`, which compares the version as text and refuses an empty `spec/`.
- [`confirm-each-tag`](../rules/release-process.md#confirm-each-tag): the confirmation names the commit the gate printed.
- [`no-second-verify-run`](../rules/ci-checks.md#no-second-verify-run): a `v*` tag runs only `scripts/release-gate.ts` with the tag's name.
