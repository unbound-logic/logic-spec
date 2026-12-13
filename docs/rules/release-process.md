# Release process

How a release is made: the confirmation and the checks before a `v*` tag, the release targets of the design review ledger, the frontmatter of `spec/`, the citation metadata and the Release that Zenodo archives, and the license the repository is released under.

## confirm-each-tag

**A tag, a change of settings and a change outside a pull request each need the maintainer's confirmation.**

**Status:** active
**Check:** forge `release-tags-restricted`; forge `release-tags-immutable`; unchecked: the maintainer's confirmation of each, the bypass list of the ruleset `release-tags-create` at its version of 2026-12-12T18:41:18.021Z, which held only `unbound-logic-agent` when Norman read it on 2026-12-13, and the bypass list of the ruleset `release-tags-immutable` at its version of 2026-11-28T16:40:24.709Z, which held no actor when Norman read it on 2026-12-13, two lists the scheduled run cannot read

A `v*` tag, a change of the repository's settings, and any change that reaches `main` other than by a pull request still need the maintainer's explicit confirmation each time.

## mutation-clean-before-tag

**Before a tag, the mutation runs since the previous tag report no unexplained survivor and no Timeout.**

**Status:** active
**Check:** unchecked: the person who tags reads the diff run since the previous tag and the full run on the commit to be tagged

Before a `v*` tag, a `diff` run from the previous tag must report no unexplained survivor and no `Timeout`: each is killed by a test or, where no test can tell it from the original, recorded by a precise equivalence comment that gives its reason. The rule applies from the first release after v0.3.0.

Before a `v*` tag, a `full` run on the commit to be tagged also reports no unexplained survivor and no `Timeout`, beside the `diff` run from the previous tag, which is part 4's other half.

## release-target-syntax

**A row's status cell may name the release it must close before.**

**Status:** active
**Check:** `test/release-blockers.test.ts`

A row of a register that `.spec-graph.json` names may write its status cell as `‹status› (before vX.Y.Z)`, such as `decided (before v0.7.0)`: the row must close before release vX.Y.Z. The leading `v` and all three numbers are required, and matching ignores case and extra spaces inside the parentheses. The pattern is fixed by agreement with the maintainers of spec-graph, whose `statusWord` cuts at whitespace and `(`, so spec-graph reads the status word as before; it is not configurable.

## release-blockers-defined

**The blockers of a release are the open rows targeted at or below it.**

**Status:** active
**Check:** `test/release-blockers.test.ts`; `npm run spec-graph`

A row is open while `.spec-graph.json` does not mark its status `closes: true` (today `done` and `superseded` close a row). The blockers of a release V are the open rows whose target is at or below V in numeric version order (v0.10.0 above v0.9.0); for a major release (X ≥ 1, Y = 0, Z = 0) they also include every open row with no target, so that a major release leaves no row open. The status cell of a register row opens with a status word of `.spec-graph.json`, and that of an open row is exactly the word, or the word and one target `(before vX.Y.Z)`, X, Y and Z written without leading zeros. A register file is written in a form in which `scripts/release-blockers.ts` reads what GitHub renders. Its lines end at LF or CRLF, and it holds no control character but the tab and no format or default-ignorable character. A first line that starts with `---` or `+++` is `---` alone, which opens front matter, and front matter holds only `title`, `status` and `date`, one line each, with a plain value that opens with a letter or digit and holds only letters, digits, spaces and `.,'-`. A fence opens at the start of a line with three backticks or three tildes, alone or followed by `ts`, closes with the same three characters alone on a line, and holds no line that GitHub could read as its close. Outside fences, a register file holds no `$`, no link but `[text](destination)`, its text free of brackets and backslashes outside code spans, and its destination free of spaces, parentheses, angle brackets, quotes, backslashes and backticks, no `]:`, which closes the label of a link or footnote definition, even in a code span, no image `![`, no web address that holds a backtick, no character reference, and no HTML but the anchor `<a id="K"></a>` that opens the key cell of row `K`. Each table has the header row `| Key | Problem | Resolution | Status |` and a delimiter row of four cells, and ends at a blank line, of spaces and tabs only, or the end of the file. Each of its rows has four cells, split at the same pipes as GitHub splits them, inside code spans too, and holds no `\\|`. A line outside fences, tables and headings holds no unescaped pipe, `\\|` counted as one, and no run of three backticks or tildes. Outside fences, no line, after any block-quote markers, follows the grammar of a GFM table's delimiter row: cells of dashes, each with an optional colon at either end, split by pipes, with or without a pipe at either end, such as `:-`, `---` or `|-|`, at any indentation; the only exceptions are the delimiter row under a register table's header and the `---` lines that open and close front matter. Report mode prints a warning that names its line for each line outside that form, for a key cell that names nothing, for a status cell outside that grammar, and for a `(before` that is not a row's target and not quoted in a code span of another cell of a row or in a fence, or that only its line as GitHub may show it holds: its compatibility form (NFKC), without combining marks, the marks of emphasis, code, escapes and link labels, and link destinations. It counts a row whose target is malformed as untargeted. spec-graph reads targets too, and `npm run spec-graph`, which verify runs, fails on a target that does not follow the pattern and on a second target, as `malformed-release-target`. `test/release-blockers.test.ts` holds each reading against the pinned spec-graph. It holds `.spec-graph.json` exactly, and it runs the `spec-graph` script of `package.json` on four malformed targets, which must fail.

## release-blockers-strict

**The release check lists the blockers and fails closed.**

**Status:** active
**Check:** `test/release-blockers.test.ts`; `npm run release-blockers`

`scripts/release-blockers.ts` reads the targets. Its report mode lists, per target, the open rows that block it, and the untargeted open rows that block the next major release, and never fails on a register it can read. Its strict mode, `npm run release-blockers -- --release vX.Y.Z`, exits non-zero and lists the blockers and the warnings while any remain, and fails closed: every warning of report mode also fails it, whatever the release and the row's status, since the line, the row or the release it concerns cannot be read, so a line, a key or a target that cannot be read never lets a tag pass. Either mode exits 2 when it cannot read its input: a `.spec-graph.json` that is missing or malformed, or a register file that is missing, not valid UTF-8 or holds no register row.

## release-blockers-at-tag

**The release check runs in verify and on every tag.**

**Status:** active
**Check:** job `verify` of `.github/workflows/verify.yml`; `npm run release-blockers` (the report mode)

`npm run verify` runs the report mode; the release rule requires the strict mode to pass before a `v*` tag ([`release-process`](release-process.md)); and `.github/workflows/verify.yml` runs the strict mode with the tag's name on each `v*` tag push, so a tag with blockers turns its verify run red.

## release-frontmatter-set

**The release commit sets each version and date of spec/, and the tag's run checks them.**

**Status:** active
**Check:** `test/release-blockers.test.ts`

The release commit sets each version and date together, and the strict mode of `scripts/release-blockers.ts`, which the run of a `v*` tag performs, checks it: each Markdown file directly under `spec/` gives `version: X.Y.Z` equal to the release and a `date` no earlier than the committer date of the last commit that changed the file, which git reads from the whole history the run checks out. A document whose frontmatter lacks either field, or whose last change git cannot give, blocks the release. Between releases the fields keep the values of the last release.

## citation-metadata-allowlist

**CITATION.cff is the only metadata file, held to an allowlist.**

**Status:** active
**Check:** `test/citation.test.ts`

`CITATION.cff` (CFF 1.2.0) is the only metadata file, and it gives only `cff-version`, `message`, `title`, `abstract`, `authors`, `keywords`, `repository-code` and, once Zenodo has minted it, the concept `doi`. It names no `version` and no `date-released`: Zenodo reads neither, and the tag gives the version, so `CITATION.cff` adds no release version outside `spec/` and [`release-frontmatter-set`](release-process.md#release-frontmatter-set) stands as decided. It names no `license`: a license id Zenodo does not know fails the archive, whether it accepts `Apache-2.0` as written is not established, and without one it takes the license GitHub detects in `LICENSE`. `test/citation.test.ts` holds the file to this allowlist and to what Zenodo checks, a title of three characters or more and ORCID identifiers that pass their check digit, and fails if a `.zenodo.json` appears. `CITATION.cff` is a code-owner file, since each release publishes it to a permanent public record.

## publish-checked-tag-release

**A Release is published only for the tag just checked.**

**Status:** active
**Check:** unchecked: the maintainer publishes the Release of the tag just checked

Once the checks of a `v*` tag pass, a GitHub Release of that tag, not a draft, is published under the tag's confirmation, and no Release is published for another tag: Zenodo would archive one for an earlier tag, whose tree has no `CITATION.cff`, with the organization as its creator.

## apache-license

**The whole repository is licensed under the Apache License 2.0.**

**Status:** active
**Check:** unchecked: that `LICENSE` stays unchanged, the `license` field of `package.json` and the License section of `README.md`, and review of a file that comes in on other terms, until the todo check-license-field

The whole repository is licensed under the Apache License, Version 2.0: the specification of `spec/`, the reference kernel and its tests, the Lean proofs of `formal/`, the scripts and the documentation. `LICENSE` holds the license's text unchanged, `package.json` names it by its SPDX identifier `Apache-2.0`, and the License section of `README.md` says what it covers.

*Excludes*: a file on other terms without a note in the file that says so.
