# Release process

How a release is made: the confirmation and the checks before a `v*` tag, the release targets of the design review ledger, the frontmatter of `spec/`, the citation metadata and the Release that Zenodo archives, and the license the repository is released under.

## confirm-each-tag

**A tag, a change of settings and a change outside a pull request each need the maintainer's confirmation.**

**Status:** active
**Check:** forge `release-tags-restricted`; forge `release-tags-immutable`; unchecked: the maintainer's confirmation of each, the bypass list of the ruleset `release-tags-create` at its version of 2026-12-12T18:41:18.021Z, which held only `unbound-logic-agent` when Norman read it on 2026-12-13, and the bypass list of the ruleset `release-tags-immutable` at its version of 2026-11-28T16:40:24.709Z, which held no actor when Norman read it on 2026-12-13, two lists the scheduled run cannot read

A `v*` tag, a change of the repository's settings, and any change that reaches `main` other than by a pull request still need the maintainer's explicit confirmation each time. The confirmation of a tag names `<commit>` and `<main>` from the last line of the release gate, run on a clean checkout of the commit to tag, in exactly the form `release-gate: <commit> is on main at <main>; it may be tagged vX.Y.Z` ([`release-blockers-strict`](release-process.md#release-blockers-strict)); a line of any other form confirms nothing. Before it confirms, it checks `<commit>` against the forge, read-only and as the App `unbound-logic-agent`:

- `<commit>` and `<main>` each match `/^[0-9a-f]{40}(?:[0-9a-f]{24})?$/` before any request;
- it reads the branch `main` by its full name, `GET repos/unbound-logic/logic-spec/git/ref/heads/main`; the answer's `ref` is exactly `refs/heads/main`, its `object.type` is `commit`, and its `object.sha` matches the same pattern;
- it requests `GET repos/unbound-logic/logic-spec/compare/<commit>...<that sha>`; the maintainer can read the same comparison on the web at `https://github.com/unbound-logic/logic-spec/compare/<commit>...<that sha>`;
- it proceeds only when all of these hold: both requests succeed (HTTP 2xx), both answers parse, `status` is `identical` or `ahead`, and `base_commit.sha` equals `<commit>` exactly;
- anything else refuses: any other status, a 404, a timeout, an error, or a missing or unexpected field. Each request's success is read first, because GitHub's error body also has a `status` field.

## mutation-clean-before-tag

**Before a tag, the mutation runs since the previous tag report no unexplained survivor and no Timeout.**

**Status:** active
**Check:** unchecked: the person who tags reads the diff run since the previous tag and the full run on the commit to be tagged

Before a `v*` tag, a `diff` run from the previous tag must report no unexplained survivor and no `Timeout`: each is killed by a test or, where no test can tell it from the original, recorded by a precise equivalence comment that gives its reason. The rule applies from the first release after v0.3.0.

Before a `v*` tag, a `full` run on the commit to be tagged also reports no unexplained survivor and no `Timeout`, beside the `diff` run from the previous tag, which is part 4's other half.

## fuzz-green-before-tag

**Before a tag, one run of the `fuzz` workflow on the commit to be tagged is green.**

**Status:** active
**Check:** unchecked: the person who tags starts the run on the commit to be tagged and reads its result

The checks of a pull request run each property test on a short list of seeds, the same ones every time. A case that few states show, such as an unusual order of transitions, appears only among many seeds. The `fuzz` workflow runs the same tests on more of them ([`.github/workflows/fuzz.yml`](../../.github/workflows/fuzz.yml)). Decided by [`2026-12-28-the-evidence-settles`](../records/2026-12-28-the-evidence-settles.md).

## release-target-syntax

**A row's status cell may name the release it must close before.**

**Status:** active
**Check:** `test/register-form.test.ts`; `npm run spec-graph`

A row of a register that `.spec-graph.json` names may write its status cell as `‹status› (before vX.Y.Z)`, such as `decided (before v0.7.0)`: the row must close before release vX.Y.Z. The leading `v` and all three numbers are required, and matching ignores case and extra spaces inside the parentheses. The pattern is fixed by agreement with the maintainers of spec-graph, whose `statusWord` cuts at whitespace and `(`, so spec-graph reads the status word as before; it is not configurable.

## release-blockers-defined

**The blockers of a release are the open rows targeted at or below it.**

**Status:** active
**Check:** `test/release-gate.test.ts`; `test/register-form.test.ts`; `npm run spec-graph`; `npm run register-form`

A row is open while `.spec-graph.json` does not mark its status `closes: true` (today `done` and `superseded` close a row). The blockers of a release V are the open rows whose target is at or below V in numeric version order (v0.10.0 above v0.9.0); for a major release (X ≥ 1, Y = 0, Z = 0) they also include every open row with no target, so that a major release leaves no row open. They are the rows that `spec-graph check --release V` reports as `unmet-release-target`, with `registers.untargeted` set to `"major"` in `.spec-graph.json` and two of its release rules, `unmet-release-target` and `malformed-release-target`, forced to error. The status cell of a register row opens with a status word of `.spec-graph.json`, and that of an open row is exactly the word, or the word and one target `(before vX.Y.Z)`, X, Y and Z written without leading zeros. A register file is written in a form in which `scripts/register-form.ts` reads what GitHub renders. Its lines end at LF or CRLF, and it holds no control character but the tab and no format or default-ignorable character. A first line that starts with `---` or `+++` is `---` alone, which opens front matter, and front matter holds only `title`, `status` and `date`, one line each, with a plain value that opens with a letter or digit and holds only letters, digits, spaces and `.,'-`. A fence opens at the start of a line with three backticks or three tildes, alone or followed by `ts`, closes with the same three characters alone on a line, and holds no line that GitHub could read as its close. A fence may quote rows of a table, but no line that spec-graph reads as the delimiter row of a table, which it does in a fence as anywhere: a line of only `|`, `-`, `:` and white space, after any block-quote markers, that holds a pipe and a dash and stands directly under a line that is not blank, the line that opens the fence included. The contract of [`release-blockers-strict`](release-process.md#release-blockers-strict) accepts no line of a table that spec-graph leaves uncounted. Outside fences, a register file holds no `$`, no link but `[text](destination)`, its text free of brackets and backslashes outside code spans, and its destination free of spaces, parentheses, angle brackets, quotes, backslashes and backticks, no `]:`, which closes the label of a link or footnote definition, even in a code span, no image `![`, no web address that holds a backtick, no character reference, and no HTML but the anchor `<a id="K"></a>` that opens the key cell of row `K`. Each table has the header row `| Key | Problem | Resolution | Status |` and a delimiter row of four cells, and ends at a blank line, of spaces and tabs only, or the end of the file. Each of its rows has four cells, split at the same pipes as GitHub splits them, inside code spans too, and holds no `\\|`. A line outside fences, tables and headings holds no unescaped pipe, `\\|` counted as one, and no run of three backticks or tildes. Outside fences, no line, after any block-quote markers, follows the grammar of a GFM table's delimiter row: cells of dashes, each with an optional colon at either end, split by pipes, with or without a pipe at either end, such as `:-`, `---` or `|-|`, at any indentation; the only exceptions are the delimiter row under a register table's header and the `---` lines that open and close front matter. `scripts/register-form.ts` gives a warning that names its line for each line outside that form, for a key cell that names nothing, for a status cell outside that grammar, and for a `(before` that is not a row's target and not quoted in a code span of another cell of a row or in a fence, or that only its line as GitHub may show it holds: its compatibility form (NFKC), without combining marks, the marks of emphasis, code, escapes and link labels, and link destinations. Every warning fails it. It counts a row whose target is malformed as untargeted. spec-graph reads targets too, and `npm run spec-graph`, which verify runs, fails on a target that does not follow the pattern and on a second target, as `malformed-release-target`. `scripts/register-form.ts` also holds `.spec-graph.json` equal, value for value, to the configuration it keeps, so that no key of the file changes what spec-graph decides, and compares its reading of each register with spec-graph's, the count of its rows and of each status, the open rows with their targets and the untargeted rows, in both directions; `npm run register-form`, which verify runs, fails on a warning, on another configuration, on a report of spec-graph that the contract does not accept and on a difference. `test/register-form.test.ts` holds each reading, the configuration and the comparison, and runs the `spec-graph` script of `package.json` on four malformed targets, which must fail; `test/release-gate.test.ts` holds the blockers of one register of every status and target at eleven releases, with the pinned spec-graph.

## release-blockers-strict

**The release check lists the blockers and fails closed.**

**Status:** active
**Check:** `test/release-gate.test.ts`; `scripts/release-gate.ts` (the tag's run)

The release check is the release gate, `scripts/release-gate.ts`: `npm run release-gate -- vX.Y.Z`, run after `npm ci` on a clean checkout of the commit to tag with `main` fetched, and the run of a tag, which runs the same file with the tag's name. It accepts exactly one argument, `vX.Y.Z` with X, Y and Z written without leading zeros, and exits 2 on anything else before any other step runs, so that no argument reaches spec-graph. `git status` must show no change and no untracked file, and `git ls-files -v` no tracked file marked assume-unchanged or skip-worktree, before and after the parts run, with HEAD unchanged, and the gate prints HEAD, the commit it read. Every part runs, so that one run lists every refusal and, when spec-graph ends with a report the contract accepts, every blocker:

- the part `main` checks that HEAD is reachable from `refs/remotes/origin/main` ([`confirm-each-tag`](release-process.md#confirm-each-tag)): it reads that ref by its full name with `git show-ref --verify --hash`, so that no tag or branch of a shorter name stands in for it, and runs `git --no-replace-objects -c core.commitGraph=false merge-base --is-ancestor HEAD <main>` with `GIT_GRAFT_FILE` set to the empty string, so that no replace ref, commit-graph file or grafts file redefines a commit's parents;
- `scripts/register-form.ts` holds `.spec-graph.json` and the form of each register ([`release-blockers-defined`](release-process.md#release-blockers-defined));
- spec-graph decides the blockers: the gate runs, with node and not through npm, the copy of spec-graph that `package-lock.json` pins and [`spec-graph-certified`](release-process.md#spec-graph-certified) certifies, with the fixed arguments `check --release vX.Y.Z --rule unmet-release-target=error --rule malformed-release-target=error --format json`, and reads its JSON report only under an exact contract of keys, types and values, which lists no suppressed finding, no Markdown problem and no skipped file, whose account of the registers lists no register left unread, no line of a table left uncounted and no rule waived, and whose `ok` agrees with the exit status and with the findings, and is never true while that account does not pass;
- `scripts/register-form.ts` compares its reading of each register with that report;
- `scripts/release-frontmatter.ts` checks the frontmatter of `spec/` ([`release-frontmatter-set`](release-process.md#release-frontmatter-set)).

The gate exits 2 when a step refuses its input: the argument, the tree, a `.spec-graph.json` other than the configuration `scripts/register-form.ts` holds, a register file that is missing, not valid UTF-8 or holds no register row, a spec-graph that [`spec-graph-certified`](release-process.md#spec-graph-certified) refuses, a run of spec-graph that does not end with a report the contract accepts, a git or spec-graph process that does not finish within 900 s, a `refs/remotes/origin/main` that cannot be read as a full object name, a HEAD that it does not reach, a `git merge-base` that fails, or a `spec/` that is missing or holds no Markdown file. Otherwise it exits 1 while a blocker, another error that spec-graph reports, a warning of the form, a difference between the two readers or a frontmatter that does not give the release remains, and 0 only when every part passes, when its last line is exactly `release-gate: <commit> is on main at <main>; it may be tagged vX.Y.Z`, with `<commit>` HEAD and `<main>` the commit of `refs/remotes/origin/main` it read. An unexpected error also exits 2, so the gate fails closed, and no git or spec-graph process it starts sees a `GIT_*` variable but the empty `GIT_GRAFT_FILE` of the part `main`.

## spec-graph-certified

**The release gate runs only the spec-graph its contract was last re-certified against.**

**Status:** active
**Check:** `test/register-form.test.ts`; `test/release-gate.test.ts`; `npm run register-form`; `scripts/release-gate.ts` (the tag's run); unchecked: that the record `CERTIFIED_SPEC_GRAPH` names re-read the contract against the release it certifies, that it was written for that release and not edited or renamed from an older record, and that the release imports nothing outside its own folder but Node's modules, which the code owner's review of `docs/records/` and `scripts/register-form.ts` reads

`scripts/register-form.ts` holds `CERTIFIED_SPEC_GRAPH`: the version of `@spec-family/spec-graph`, three numbers `X.Y.Z` with no prerelease or build, that the contract of [`release-blockers-strict`](release-process.md#release-blockers-strict) was last re-certified against, the digest of its installed files, and the name of the decision record of `docs/records/` that re-certified it. Before spec-graph runs, `npm run register-form` and the release gate both refuse it, with exit 2, unless `package-lock.json` pins that version under an entry that holds no key but those `SPEC_GRAPH_LOCK_KEYS` names, so that the lockfile records no dependency and no install script for it, the installed package holds that version, the digest of `node_modules/@spec-family/spec-graph` is the one held, and the record named, whose name holds `-spec-graph-` and the version with each `.` written `-`, followed by `-` or `.md`, holds exactly one line in which `certifies`, in any case, directly follows `**` or `__`, and that line is ``**Certifies:** `@spec-family/spec-graph` `<version>` `<digest>` ``. The digest is the sha256, in hex, of a manifest of every file of the package at any depth, one line `<sha256 of the file> *<path>` for each, in ascending order of the bytes of the paths, as `LC_ALL=C sort` gives, the paths being relative to the package and written with `/`; `sha256sum -b --` over the paths so sorted prints the same manifest. A link, or anything else that is neither a file nor a folder, an empty folder, a file, folder or record that cannot be read, and a path outside printable ASCII or holding `\` are refused. Each refusal is one line after the name of the reader, `<path>:<line>: spec-graph-certified/<check>: <message>`, its path written with `/` on every system.

A bump of spec-graph therefore fails until `CERTIFIED_SPEC_GRAPH` moves to the new release and the record it names carries that release's line. Whether that record re-read the contract field by field against the new release, as [the record of 0.30.0](../records/2026-12-14-spec-graph-0-30-0-and-spec-guard-0-37-0.md) did, and re-checked what the release imports, is held by the code owner's review, as the Check line says; the record lands before the bump or in its commit ([`small-scoped-commits`](agent-conduct.md#small-scoped-commits)), an order of commits that review holds, since CI checks only a pull request's head. Dependabot proposes spec-graph in a pull request of its own, outside its grouped update of the npm packages (`.github/dependabot.yml`), so that the red pull request holds no other update back.

## release-blockers-at-tag

**The release check runs in verify and on every tag.**

**Status:** active
**Check:** job `verify` of `.github/workflows/verify.yml`; `test/docs-only.test.ts`; `npm run spec-graph`; `npm run register-form`; `scripts/release-gate.ts` (the tag's run)

`npm run verify` runs `npm run spec-graph`, which lists, per release target and for the next major release, the open rows the release waits on, and `npm run register-form`, which fails the pull request that brings a warning of the form, another configuration, a report of spec-graph that the contract does not accept or a difference between the two readers; the release rule requires the release gate to pass before a `v*` tag ([`release-blockers-strict`](release-process.md#release-blockers-strict)); and `.github/workflows/verify.yml` runs `scripts/release-gate.ts` with the tag's name on each tag push, whatever its name, and on a run started by hand on a tag, so a tag with blockers, a name that is not `vX.Y.Z` or a commit that is not on `main` turns its verify run red. GitHub makes no push event when more than three tags are pushed at once, so tags are pushed one at a time, and a tag whose push started no run gets a run started by hand on it.

## release-frontmatter-set

**The release commit sets each version and date of spec/, and the tag's run checks them.**

**Status:** active
**Check:** `test/release-frontmatter.test.ts`

The release commit sets each version and date together, and `scripts/release-frontmatter.ts`, which the release gate runs, on the run of a tag too, checks it: each Markdown file directly under `spec/` gives `version: X.Y.Z`, equal as text to the release, and a `date` no earlier than the committer date of the last commit that changed the file, which git reads from the whole history the run checks out. A document whose frontmatter lacks either field, or whose last change git cannot give, blocks the release, and a `spec/` that is missing or holds no Markdown file, or a git that times out, is stopped by a signal or does not start, refuses it. Between releases the fields keep the values of the last release.

## citation-metadata-allowlist

**CITATION.cff is the only metadata file, held to an allowlist.**

**Status:** active
**Check:** `test/citation.test.ts`

`CITATION.cff` (CFF 1.2.0) is the only metadata file, and it gives only `cff-version`, `message`, `title`, `abstract`, `authors`, `keywords`, `repository-code` and, once Zenodo has minted it, the concept `doi`. It names no `version` and no `date-released`: Zenodo reads neither, and the tag gives the version, so `CITATION.cff` adds no release version outside `spec/` and [`release-frontmatter-set`](release-process.md#release-frontmatter-set) stands as decided. It names no `license`: a license id Zenodo does not know fails the archive, whether it accepts `Apache-2.0` as written is not established, and without one it takes the license GitHub detects in `LICENSE`. `test/citation.test.ts` holds the file to this allowlist and to what Zenodo checks, a title of three characters or more and ORCID identifiers that pass their check digit, and fails if a `.zenodo.json` appears. `CITATION.cff` is a code-owner file, since each release publishes it to a permanent public record.

## publish-checked-tag-release

**A Release is published only for the tag just checked.**

**Status:** active
**Check:** unchecked: the maintainer publishes the Release of the tag just checked

Once the `verify` run of a tag named `vX.Y.Z` (its push, or a run started by hand on it) is green in both jobs, and each job's gate printed as its last line exactly `release-gate: <commit> is on main at <main>; it may be tagged vX.Y.Z`, with `<commit>` the tag's commit, a GitHub Release of that tag, not a draft, is published under the tag's confirmation, which checked `<commit>` against the forge, read-only and as the App `unbound-logic-agent`, as [`confirm-each-tag`](release-process.md#confirm-each-tag) gives it. A line of any other form, such as `release-gate: <commit> may be tagged vX.Y.Z`, which a gate without the part `main` prints, does not count, and no Release is published for another tag: Zenodo would archive one for an earlier tag, whose tree has no `CITATION.cff`, with the organization as its creator.

## apache-license

**The whole repository is licensed under the Apache License 2.0.**

**Status:** active
**Check:** unchecked: that `LICENSE` stays unchanged, the `license` field of `package.json` and the License section of `README.md`, and review of a file that comes in on other terms, until the todo check-license-field

The whole repository is licensed under the Apache License, Version 2.0: the specification of `spec/`, the reference kernel and its tests, the Lean proofs of `formal/`, the scripts and the documentation. `LICENSE` holds the license's text unchanged, `package.json` names it by its SPDX identifier `Apache-2.0`, and the License section of `README.md` says what it covers.

*Excludes*: a file on other terms without a note in the file that says so.
