# Run the release gate on every tag, and refuse in it a commit off main

**Decided:** 2026-12-14 by Norman. He started the todos `tags-outside-v-pattern` and `tag-commit-on-main` as one pull request on 2026-12-14 with 「合成一個，接著開 (Recommended)」 ("combine them into one, and start it (recommended)"). The coordinator's review approved the design in its second round, with two corrections that this record carries, and on 2026-12-14 approved the text of the confirmation's check against the forge that the first code review asked for. On D4 Norman answered 「先不要」 ("not now") on 2026-12-14, as the manager session relayed.

## Context

**What the forge stops.** Read through `unbound-logic-agent` on 2026-12-14, read-only:

- The repository has three rulesets and no organization ruleset applies: `main`, `release-tags-create` and `release-tags-immutable`.
- Both tag rulesets include only `refs/tags/v*`. Ruleset patterns are fnmatch, and `*` does not match `/`.
- So a tag named `0.7.0`, `V0.7.0`, `release-1`, `v1/x`, `origin/main` or `refs/remotes/origin/main` falls under no ruleset, and anyone with write access can create, move or delete it. The forge setting `release-tags-restricted` is accurate as written: it covers `v*` only.
- The forge held 11 tags, all `vX.Y.Z`, each annotated and on `main`, and one Release, v1.0.1.

**The holes.**

1. A tag outside `v*` ran nothing, since `verify.yml` ran on `tags: ["v*"]`. A mistaken release tag such as `0.7.0` went silent instead of red.
2. A run started by hand on a tag ran `npm run verify`, so a tag could show a green `verify` that never ran the release gate.
3. Nothing checked that a tag's commit is on `main`.
4. The check the todo proposed, `git merge-base --is-ancestor "$GITHUB_SHA" origin/main`, can be spoofed. Checked in scratch repositories with git 2.56.1:
   - git looks `origin/main` up as `refs/tags/origin/main` before `refs/remotes/origin/main`, so a tag of that name turns a refusal into a pass;
   - a replace ref, a `.git/info/grafts` file and a commit-graph file each let local state redefine a commit's parents.

## Options

- **D1. Where the `main` check runs.**
  - (a) A part of `scripts/release-gate.ts`. It reads the exact ref, runs locally before the tag exists as well as on the tag's run, can be tested with a stubbed git, and keeps the release check in one place.
  - (b) A shell step in `verify.yml`. Rejected: it can be tested only by reading the workflow's text, it does not run before the tag exists, its literal `origin/main` can be shadowed, and it splits the release check in two.
- **D2. Which tags the workflow runs on.**
  - (a) `tags: ["**"]`, which matches every tag name, `/` included. With only `tags` given, no branch push starts the workflow.
  - (b) Keep `tags: ["v*"]` and rely on the forge. Rejected: the forge does not stop a tag outside `v*`, so a mistaken tag would stay silent.
- **D3. Check every tag from `main`'s own code**, in the scheduled run, reading the tags and Releases through the forge. It is the only check that does not depend on the tagged tree. Left out of this change and kept as a dated todo: it needs the scheduled run to read tags and Releases, which is a change of its own.
- **D4. Widen `release-tags-create` to every tag name.** It would add a forge default-deny on creating any tag. If taken, the pattern is `~ALL`, not `refs/tags/**`, since `**` not followed by `/` likely acts as `*` under the ruleset's fnmatch and would leave `refs/tags/v1/x` uncovered. Norman chose "not now".

## Decision

**D1 (a), D2 (a); D3 as a todo; D4 not now.**

- **The workflow.** `verify.yml` runs on `push` of every tag (`tags: ["**"]`), on pull requests and when started by hand. `scripts/docs-only.ts` chooses the mode from an exhaustive table, and anything it does not list fails the job:
  - a pull request: `docs` or `full`, as before;
  - a push of a ref starting with `refs/tags/`: `release`;
  - a run started by hand on a ref starting with `refs/tags/`: `release`, where it was `full`;
  - a run started by hand on a ref starting with `refs/heads/`: `full`.
- **The name.** The release step runs the gate with the tag's name. The gate already refuses, with exit 2, a name that is not `vX.Y.Z`, so a tag such as `0.7.0` or `v1/x` turns both jobs red.
- **The part `main` of the gate.** After it prints the commit it reads, the gate checks that this commit, HEAD, is reachable from `refs/remotes/origin/main`:
  - it reads the ref with `git show-ref --verify --hash refs/remotes/origin/main`, which no tag can shadow, and refuses when the ref cannot be read or is not a full object name;
  - it runs `git --no-replace-objects -c core.commitGraph=false merge-base --is-ancestor HEAD <main>` with `GIT_GRAFT_FILE` set to the empty string, which closes replace refs, the commit-graph cache and grafts;
  - status 0 passes; anything else, a commit off `main` included, exits 2, since the commit to tag is the gate's input and is not releasable.
- **The last line.** A gate that passes prints `release-gate: <commit> is on main at <main>; it may be tagged vX.Y.Z`. No gate before this change prints that form.
- **The confirmation of a tag** names `<commit>` and `<main>` from that line. Before it confirms, it checks `<commit>` against the forge, read-only and as the App `unbound-logic-agent`:
  - `<commit>` and `<main>` each match `/^[0-9a-f]{40}(?:[0-9a-f]{24})?$/` before any request;
  - it reads the branch `main` by its full name, `GET repos/unbound-logic/logic-spec/git/ref/heads/main`; the answer's `ref` is exactly `refs/heads/main`, its `object.type` is `commit`, and its `object.sha` matches the same pattern;
  - it requests `GET repos/unbound-logic/logic-spec/compare/<commit>...<that sha>`; the maintainer can read the same comparison on the web at `https://github.com/unbound-logic/logic-spec/compare/<commit>...<that sha>`;
  - it proceeds only when all of these hold: both requests succeed (HTTP 2xx), both answers parse, `status` is `identical` or `ahead`, and `base_commit.sha` equals `<commit>` exactly;
  - anything else refuses: any other status, a 404, a timeout, an error, or a missing or unexpected field. Each request's success is read first, because GitHub's error body also has a `status` field.
- **A Release** is published only for a tag named `vX.Y.Z` whose `verify` run, pushed or started by hand on the tag, is green in both jobs, each job's gate having printed exactly that last line with `<commit>` the tag's commit, under the confirmation of that tag.

## Consequences

**The chain.** A Release names a commit of `main` that passed the gate:

1. the Release is published only on a positive witness, the exact last line, which only a gate with the part `main` prints;
2. a `vX.Y.Z` tag can be created only by the App, which bypasses `release-tags-create`, and cannot be moved, so the commit the run checked is the commit the Release names;
3. the App tags only under a confirmation that found `<commit>` on the forge's `main`, so a commit off `main` is refused before the tag exists;
4. every tag's run, whatever its name, runs the gate, which refuses a name that is not `vX.Y.Z` and a commit off `main`.

**Stated limits.**

- **A tree from before this change.** A tag on a commit cut before this change runs that commit's own workflow and gate, which have no part `main`, and its run can be green. A run started by hand on such a tag gives `full` and prints no gate line. Links 1 and 3 refuse it by the form of the last line, since the old gate never prints `is on main at`.
- **A hostile tree.** A tag's run executes the tagged tree's own workflow and gate, so a hostile tree can print any line. Links 2 and 3 close this for `vX.Y.Z`: only the App creates such a tag, and only on a commit the confirmation found on the forge's `main`. A hostile tree on a tag outside `v*` can turn its own run green, but no Release is published for that name, and such a run cannot stand in for a pull request's required checks.
- **Locally**, the gate reads the clone's own `refs/remotes/origin/main`. When `origin` is a fork or a mirror, or the ref was set by hand, a local run can pass for a commit off the forge's `main`. That is why the last line carries `<main>`, and why the confirmation checks `<commit>` against the forge.
- **More than three tags.** GitHub creates no push event when more than three tags are pushed at once, so tags are pushed one at a time, and a run is started by hand on a tag whose run did not appear.
- **Deleting a refused tag** is the maintainer's choice. If the forge starts a run for the deletion, its checkout fails and the run is red, which fails closed.
- **The first push** of a tag under the new filter is the next real tag. Until then the path is tested through `docs-only.ts` and the reading of `verify.yml`.
- **A ref named by a sha:** a branch or tag whose name is the 40 hex of main's sha. Git resolves a full hex name as an object first; GitHub's resolution is not verified and not tested, because testing it needs a ref write on the public repository.
- **The bypass lists** of both tag rulesets cannot be read by the App or by the scheduled run, and links 1 and 3 stay human and unchecked.
- **The mutation diff base** takes `git describe --match "v*"`, which matches a name such as `v1/x` that any writer can create. This change leaves it as a dated todo.

**What this permits, excludes and rejects.**

- It permits a tag of any name to be pushed; such a tag runs the gate and turns red unless it is `vX.Y.Z` on a commit of `main`.
- It excludes:
  - a mistaken tag that runs nothing;
  - a green run on a tag that never ran the gate;
  - a Release of a commit off `main`, or of a tag whose gate predates this change;
  - a `main` check that a tag, a replace ref, grafts or the commit-graph cache can fool.
- It rejects D1 (b) and D2 (b), for the reasons under Options, and defers D3 and D4.

**Reopen if:**

- the forge's tag rules change, or D4 is taken (as `~ALL`);
- a Release is needed for a name other than `vX.Y.Z`;
- a tag whose commit is off `main`, or whose run predates this change, gets a Release;
- a hostile tagged tree, a tree from before this change or a push of more than three tags is found to pass unseen, which the check of every tag from `main`'s own code (D3) would close;
- git gains another way for local state to redefine a commit's ancestry that the gate's flags do not close.

## Rules changed

- [`confirm-each-tag`](../rules/release-process.md#confirm-each-tag): the confirmation names `<commit>` and `<main>` from the gate's last line in its new form, and first checks `<commit>`, read-only and as the App `unbound-logic-agent`, against the sha of the branch `main` read by its full name, through the compare API.
- [`release-blockers-strict`](../rules/release-process.md#release-blockers-strict): the part `main`, its refusals with exit 2, and the new last line.
- [`release-blockers-at-tag`](../rules/release-process.md#release-blockers-at-tag): the gate runs on every tag push, whatever its name, and on a run started by hand on a tag; tags are pushed one at a time.
- [`release-frontmatter-set`](../rules/release-process.md#release-frontmatter-set): the check runs on the run of a tag, whatever its name.
- [`publish-checked-tag-release`](../rules/release-process.md#publish-checked-tag-release): a Release is published only on the exact last line of the gate.
- [`no-second-verify-run`](../rules/ci-checks.md#no-second-verify-run): a tag, pushed or started by hand, runs only the release check; a branch started by hand runs `npm run verify`; anything else fails.
- [`required-checks`](../rules/merge-flow.md#required-checks): `verify` runs on tags, not only `v*` tags.
