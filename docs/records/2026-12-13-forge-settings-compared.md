# Compare the forge settings with GitHub, read with the scheduled run's own token

**Decided:** 2026-12-13 by Norman, in his answers to the design of the todo `compare-forge-settings`, and in his answer 「全部照建議」 ("all as recommended") to each of four wording batches, for the fixes of its code review, for their verification, for its redesign and for its final review; the manager session relayed them

## Context

Q7 (b) of [the move of the rules into topic documents](2026-12-08-rules-in-topic-documents.md) lets a rule's Check line name a setting of the forge from the vocabulary `FORGE` of `scripts/check-lines.ts`, and opened the todo `compare-forge-settings`. Under it, the daily scheduled run compares each setting the GitHub App can read with what GitHub shows, and fails on one that is missing or differs. A setting, or a part of one, that the App cannot read is confirmed by Norman, or its rule says `unchecked:` for it. Until this decision, nothing compared them: a check only held that each name was in the vocabulary.

The design of the comparison found that which identity reads decides what the run can see.

- **The job's own `GITHUB_TOKEN`, read-only, reads most of the settings.** It reads the rules that apply to `main` (`GET repos/unbound-logic/logic-spec/rules/branches/main`) and the two rulesets of tags (`GET …/rulesets/28298545` and `…/rulesets/28298503`), since anyone with read access to the repository can view its active rulesets. Run 49019252969 of `.github/workflows/scheduled.yml`, on the branch of this change, read all three with that token.
- **It cannot read two parts that the App reads:**
  - the repository's merge methods, since GitHub shows them only to a token that may also write contents;
  - the App's bypass of the ruleset `release-tags-create`, since a ruleset shows each caller only its own bypass, and its list of bypass actors only to a caller that may write it.
- **Neither identity can read the App's permissions or the Actions policy.**

## Options

- **(A) The `alarm` job's own `GITHUB_TOKEN`.** No new permission or secret. The two parts leave `FORGE` and become `unchecked:` in the rule that claims them.
- **(B) The App's private key as an Actions secret**, in an environment limited to `main`, so that the run reads as the App.
- **(C) A second GitHub App that only reads**, with its key in an environment secret.

## Decision

On 2026-12-13 Norman chose (A): 「GITHUB_TOKEN」.

He approved the wording that `check-lines-name-checks` gains: 「照改」 ("change it as written"). The rule now says that the daily scheduled run compares each forge setting with what GitHub shows.

The same day, Norman read the bypass list of `release-tags-create` in GitHub's settings. It held two actors: Repository admin, left over from the agent token used before the App, and `unbound-logic-agent`. He removed Repository admin, so the App is now the only actor: 「刪掉了，只留 App」 ("removed it, only the App is left"). Read through the App afterwards, the ruleset still shows `current_user_can_bypass` as `always`, with its conditions and its `creation` rule unchanged.

After the review of this change, Norman sent screenshots of all three bypass lists, taken the same day. The lists of `main` (28298472) and `release-tags-immutable` (28298503) are empty. The list of `release-tags-create` (28298545) holds only `unbound-logic-agent`, always allowed. Each reading stands in the pin of its ruleset, as `bypass` in `scripts/forge-answers.json`, and names the version of the ruleset it was made at, which must be the version the pin holds, its `updated_at`. `check-lines` writes both into the text that every Check line naming the list must hold, and refuses a reading made at another version or dated before its version. A reading is dated by Norman's calendar, in Taipei, and says its zone, `+08:00`, the only one `check-lines` accepts, so its date is compared with the date of the version in that zone. A reading is made by an admin, once for each version, since the scheduled run cannot read the lists. But an edit of a ruleset moves its version, which raises the alarm, and the pull request that moves the pin must then give a reading made at the new version, as `check-lines` requires, which the code owner approves.

The final review of this change found that a comparison of fields picked by hand leaves every other field unseen. Thirteen changes of the recorded answers raised no alarm, among them `dismiss_stale_reviews_on_push` turned off, a rule from another ruleset, an added merge queue, and a new `updated_at` of a ruleset of tags. It was the third finding of that kind, so the comparison was redesigned, and the review of the redesign approved it: GitHub's answer to each call is pinned whole in `scripts/forge-answers.json`, and the alarm compares every place of it. Norman's choices stand.

The manager session, which runs the work, settled two more points:
- `main-requires-checks` also compares that GitHub Actions (integration 15368) reports each required check, since the rule [`forge-settings`](../rules/merge-flow.md#forge-settings) claims "the required checks from GitHub Actions";
- after the final review, `main-requires-code-owner-review` also shows that an approval is dismissed when new commits are pushed, on which [`code-owner-approval`](../rules/merge-flow.md#code-owner-approval) rests, and the new setting `main-has-no-merge-queue` shows that no ruleset requires a merge queue on `main`, which [`merge-by-rebase`](../rules/merge-flow.md#merge-by-rebase) claims; a branch protection rule of the classic kind, which the token cannot read, could still require one, so that stays unchecked;
- the decision is written as this record.

## Consequences

- **What each run reads.** Every run of `.github/workflows/scheduled.yml` reads the answer of each call of `FORGE_CALLS` with the job's own token: the rules of `main`, the ruleset `main` (28298472) and the two rulesets of tags. `scripts/scheduled-alarm.ts` compares each answer, whole, with its pin in `scripts/forge-answers.json`, which it reads from its own checkout: lists by index, objects by the union of their keys, anything else by its JSON text.
- **How it fails.** An answer that differs from its pin at any place, whichever field it is, or an answer or a pin that cannot be read, is a reason of the existing alarm, which names each place, up to 20, with its pinned and its current value, and counts the rest. It turns the run red, and on `main` it opens or comments on the issue "Scheduled checks need attention". Each run saves the answers in a directory `mktemp` makes new for it, so no answer of an earlier attempt is compared. A re-run of the failed job `alarm` compares with the pin of its own commit: it clears the alarm once GitHub gives the pinned answers again, as after a call it left unanswered; once a pull request has moved the pin on `main` instead, a new full run started by hand does.
- **What `FORGE` holds.** Only settings whose rule the token reads, each with its ruleset, from which its call follows, and its conditions, from which one evaluator says what an answer that does not show it lacks. `check-lines` runs the evaluator on the pin, so a pin that does not show a setting a rule names fails every pull request; the alarm never runs it. The presences of the settings of `main` count only the rules of the ruleset `main`, whose bypass list their Check lines cite, and `check-lines` holds the pinned ruleset `main` to them: active on the default branch alone, with exactly those rules. Their absences look for the absent rule in every ruleset, the organization's included, since a rule of any of them binds `main`. A forge holder counts only while CI runs the job that compares the answers.
- **The pin.** `scripts/forge-answers.json` is in canonical form and owned by the code owner. It holds the answers the job's token read in run 49019252969, and the App's answer of the ruleset `main`, read at 2026-12-12T18:33:59Z, which run 49065574585 of the job, on this branch at d23d179, read the same, compared canonically, so the pin's `read` of it names that run. A field of the pin that no rule claims, such as `required_approving_review_count` 0, is accepted as it is by the code owner's approval of the pull request that sets or moves the pin. A change GitHub shows on purpose raises the alarm once, and a pull request moves the pin: it lists each place that changed, with its old and new value, and who changed it on GitHub and why. GitHub adding a field to an answer raises the alarm the same way.
- **What the comparison does not see.** A rule of a ruleset binds only the actors outside the ruleset's bypass list, and no ruleset shows the token that list. So `check-lines` requires each rule whose Check line names a setting to name after `unchecked:`, word for word, the bypass list of the setting's ruleset at its pinned version, with Norman's reading of it, and anything else of the setting the token cannot read (`unseen`). Read through the App on 2026-12-13, the rulesets `main` (28298472) and `release-tags-immutable` (28298503) show `current_user_can_bypass` as `never`, so the App is on neither list, and Norman found both lists empty the same day. No list is compared. But an edit of a ruleset moves its `updated_at`, which the pin holds, so a change to a list raises the alarm, though the run cannot see what changed, and the pin moves only with a new reading. Nor does the token read the branch protection rules of the classic kind. They only add restrictions, so they touch no setting that says something is present, but one could require a merge queue on `main`. So a setting that holds an absence names after `unchecked:` each source of the absent thing that its call cannot read: `main-has-no-merge-queue`, and `merge-method-rebase`, whose merge by rebase only a merge queue would bypass, name whether a branch protection rule of `main` requires one. Each setting is data, a list of conditions: that a rule of a type, with parameters as given, is in the ruleset the setting rests on, or, for a setting of `main`, that no rule of a type applies to `main` from any ruleset. One evaluator gives every verdict from that data, and `check-lines` checks when it loads that the data takes no other form. So readable rules added to an answer undo a setting only when they are of a type it holds absent, as long as the rules of `main` stay fewer than the 100 that one page of their answer holds, and a rule the evaluator cannot read fails the whole answer. Whether a presence still means what its setting says beside a rule of another type, as a merge by rebase only does not beside a merge queue, which is why that setting also holds an absence, no evaluator decides; review does. When Norman removed Repository admin from the list of `release-tags-create`, its `updated_at` moved from 2026-11-29T07:29:38.045Z to 2026-12-12T18:41:18.021Z, and nothing else the token sees changed.
- **What narrows.**
  - `merge-method-rebase` now holds only that `main`'s ruleset allows rebase alone and that no ruleset requires a merge queue on `main`.
  - `release-tags-restricted` no longer says that the App has a bypass.
  - The rule `forge-settings` names as unchecked both parts and the bypass list of `main`. For the lists of `main` and `release-tags-create`, it cites what Norman read on 2026-12-13, at the version of each that the pin holds.

**What this permits, excludes and rejects.**
- It permits a forge holder that is a check CI runs, as [`check-lines-name-checks`](../rules/project-records.md#check-lines-name-checks) asks of every holder.
- It excludes:
  - a forge holder for a setting the run cannot read;
  - a secret that the comparison needs;
  - a token that may write contents in the scheduled run, and any write permission for the comparison.
- It rejects (B). The run would read the two parts only through a token that may write contents, minted in a scheduled job, which [`actions-hardened`](../rules/ci-checks.md#actions-hardened) avoids. It would also put into Actions a key that writes contents and pull requests. It would gain little:
  - the App's bypass is exercised at each release, where the App pushes the tag, and a lost bypass fails that push;
  - `main`'s ruleset already allows rebase alone, so the repository's merge methods matter only for pull requests to another branch.
- It rejects (C). A reading App reads neither part, since the merge methods need a token that may write contents and a bypass shows only the caller's own. What it might read, the Actions policy, belongs to the todo `check-workflow-hardening`.

**Reopen if:**
- a setting that `FORGE` holds changes on GitHub and the next scheduled run raises no alarm;
- a place of an answer changes between runs with no change of a setting: the first place the comparison would ignore is a change of its design, reviewed as one;
- an edit of a bypass list does not move its ruleset's `updated_at`;
- the job's token can no longer read the rules of `main` or the rulesets, so the alarm stays up with every answer unread;
- or a rule comes to claim a part the token cannot read, such as the repository's merge methods for a branch other than `main`.

## Rules changed

- [`check-lines-name-checks`](../rules/project-records.md#check-lines-name-checks): it says that the daily scheduled run compares each forge setting with what GitHub shows, and its Check line names the job `alarm` of `.github/workflows/scheduled.yml`.
- [`forge-settings`](../rules/merge-flow.md#forge-settings): its Check line says that the scheduled run cannot read the repository's merge methods, the bypass list of `main`, the bypass list of `release-tags-create` or whether a branch protection rule of `main` requires a merge queue. It cites, at the version of each that the pin holds, what Norman read on 2026-12-13: the list of `main` held no actor, and that of `release-tags-create` only `unbound-logic-agent`.
- The Check line of each other rule that names a forge setting names after `unchecked:` the bypass list of the setting's ruleset at its pinned version, which the scheduled run cannot read, with what Norman read in it on 2026-12-13. Their rule text is unchanged.
  - [`confirm-before-changing`](../rules/agent-conduct.md#confirm-before-changing), [`agents-act-as-app`](../rules/agent-conduct.md#agents-act-as-app) and [`work-on-own-branch`](../rules/agent-conduct.md#work-on-own-branch): the bypass list of `main`, empty.
  - [`merge-by-rebase`](../rules/merge-flow.md#merge-by-rebase): the bypass list of `main`, empty, and the repository's merge methods, which hold the pull requests to other branches. Its Check line also names `main-has-no-merge-queue`, which shows that no ruleset requires a merge queue, and names unchecked whether a branch protection rule of `main` requires one.
  - [`required-checks`](../rules/merge-flow.md#required-checks) and [`code-owner-approval`](../rules/merge-flow.md#code-owner-approval): the bypass list of `main`, empty.
  - [`confirm-each-tag`](../rules/release-process.md#confirm-each-tag): the bypass lists of `release-tags-create`, which held only `unbound-logic-agent`, and `release-tags-immutable`, empty.
