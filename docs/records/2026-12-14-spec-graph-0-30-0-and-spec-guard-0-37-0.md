# Adopt spec-graph 0.30.0 and spec-guard 0.37.0

**Decided:** 2026-12-14 by Norman, who said yes to this bump on 2026-12-14, as the manager session relayed

## Context

logic-spec pins `@spec-family/spec-graph` 0.29.0, adopted by [the record of dev-method 1.10.0 and spec-graph 0.29.0](2026-12-13-dev-method-1-10-0-and-spec-graph-0-29-0.md), and `@spec-family/spec-guard` 0.36.0. spec-family released its round 31 on 2026-12-13, with spec-graph 0.30.0 and spec-guard 0.37.0. Since [the release gate](2026-12-14-release-gate-on-spec-graph.md), `scripts/release-gate.ts` runs the pinned spec-graph's `check --release` and accepts its JSON report only under a contract that `scripts/register-form.ts` holds, written from what 0.29.0 documents. Every bump of spec-graph must therefore read that contract again from the new release's own documents.

What each release changes, from its `CHANGELOG.md` and from a comparison of its package with the package of the version pinned now:

- **spec-graph 0.30.0** reads a file's name as spec-core's `records` module does. A name that a date opens is the record's whole name, holding no number, and a heading or a title that is a whole slug holds no number either. Two rules are new, each a warning and an error under `--strict`, which `.spec-graph.json` sets: `duplicate-id`, a file or region left out of the graph for an id another already has, or two ids that differ only in case or separators; and `slug-read-as-number`, a file whose whole-slug name or title took a number of no known family. A citation now reaches the id it spells first, and one spelled as neither of two folded ids is `ambiguous-reference`. A status's successor is read from its links first and split only at a standalone `and`, and a successor that names nothing is `broken-reference`.
- **The JSON report of spec-graph 0.30.0.** Between the two packages, `dist/runner.js`, `dist/runner.d.ts`, `dist/registers.js`, `dist/cli.js`, `dist/commands.js`, and the functions `formatJson` and `jsonEnvelope` of `dist/report.js`, are identical. `schemaVersion` stays 2, and the report holds the same keys. `runner.d.ts` still declares the result's `ok` "True when nothing at error severity was found", and `formatJson` still writes the JSON `ok` as that `ok` when no baseline is given, as the gate gives none. `docs/reference/ci.md` still says that a run reads no file over 20 MiB and lists it in `skipped`; its only change is the wording of the notice that counts the files left out for a duplicate id. `dist/types.d.ts` adds the two rule ids, the type of a `slug-read-as-number` finding, and an optional `leftOut` on a parse problem, which marks a file or region left out for a duplicate id. Such a file is now a `duplicate-id` finding as well as an entry of `problems`.
- **spec-guard 0.37.0** lets a `cites` family name its records by their files or their headings, and makes a citation that two documents answer `ambiguous-citation`, and text in a citation's shape that names nothing `malformed-citation`, both errors. A `{n}` family reads no date as a number, a stale document's status line is followed through its links, a comment of ids with no whitespace between them is read in linear time, and its mutation-gate scripts rerun a stop on time alone. `.spec-guard.json` configures no `cites` family, and verify runs no `spec-guard cites`, so none of these reaches logic-spec. On this tree, `spec-guard`, `spec-guard prove` and `spec-guard claims` give the same output and exit status under 0.36.0 and 0.37.0 apart from their timing.

## Options

- **(a)** Move both to the round 31 releases in one pull request, in separate commits, and re-certify the gate's contract from 0.30.0.
- **(b)** Stay on spec-graph 0.29.0 and spec-guard 0.36.0, and keep the file names read as numbers, with no `duplicate-id` or `slug-read-as-number` to catch an id that two files share.
- **(c)** Move each in a pull request of its own.

## Decision

Option (a). On this tree, `spec-graph check`, which `.spec-graph.json` makes strict, gives the same output under 0.29.0 and 0.30.0 apart from its timing: no `duplicate-id`, `slug-read-as-number` or new `broken-reference` finding, so no content changes. With the gate's arguments, `spec-graph check --release` gives the same exit status and the same JSON report under both versions apart from `toolVersion` and `summary.durationMs`, at `v1.1.0`, which passes, and at `v2.0.0`, which the two untargeted open rows block.

The gate's contract is re-certified against 0.30.0, field by field, as `validateReport` reads it:

- the envelope's keys exactly, `release` in a release run only, `tool`, `schemaVersion` 2 and `command`: unchanged;
- `toolVersion` equal to the pin that `package-lock.json` holds, now 0.30.0: the gate reads the pin from the lockfile, so no code changes;
- `ok` equal to an exit status of 0, and true exactly when no finding is of severity error: unchanged, as above;
- `strict` true, `summary` an object, `files` an array of paths: unchanged;
- `skipped` empty, under the same limit of 20 MiB: unchanged;
- `suppressed` empty: unchanged;
- `problems` empty: unchanged. A file left out for a duplicate id is a problem in both versions, and the gate already refuses any problem; under 0.30.0 it is also a `duplicate-id` error;
- each finding's `rule`, `severity` and `message`: unchanged; the two new rule ids are strings, and the gate reads no rule by name;
- one entry of `registers` for each register file, in the shape the gate reads: unchanged, since `dist/registers.js` is unchanged.

The two comments of `scripts/register-form.ts` that name spec-graph 0.29.0, on the skipped files and on `ok`, now name 0.30.0, which documents both as 0.29.0 did. No other code of the gate changes. `test/release-gate.test.ts` and `test/register-form.test.ts`, the decision table among them, which runs the real spec-graph at eleven releases, pass against 0.30.0 unchanged.

The final review of the release gate noted that the gate trusts spec-graph's `ok`, and does not compare it with the blockers that `register-form` reads from the register. spec-graph 0.30.0 documents `ok` as 0.29.0 did, in the same words and from the same code, so the ground of that trust is unchanged; this change neither adds that comparison nor finds a reason to.

## Consequences

`@spec-family/spec-graph` is pinned to exactly 0.30.0, and `@spec-family/spec-guard` to exactly 0.37.0, in `package.json` and `package-lock.json`. The dev-method 1.10.0 runner warns on every run that it was proved with spec-graph 0.28.x and spec-guard 0.35.x, as it warned under 0.29.0 and 0.36.0, and that warning is accepted on the same ground: on this tree it reports the same conformance under the new versions.

This permits verify to refuse an id that two files or regions share, and a whole-slug name read as a number, before either can misdirect a citation, and keeps the release gate deciding from a report it has read again under the version it runs. It excludes a gate certified against a version other than the one the lockfile pins. Rejected: staying on the round 30 releases, since it keeps a dated record's name read as a year and gives no finding for a shared id; and two pull requests, since spec-guard's change reaches nothing logic-spec runs, and a second pull request would repeat the same review of `package.json` for no gain.

**Reopen if:**

- a JSON report of spec-graph 0.30.0 holds a key, a value or a meaning of `ok`, `skipped`, `problems` or `registers` that the contract above does not name;
- a `duplicate-id` or `slug-read-as-number` finding on this tree is cleared by turning the rule down rather than by fixing the file;
- logic-spec configures a `cites` family, which brings `ambiguous-citation` and `malformed-citation` into verify.

## Rules changed

None. No rule of `docs/rules/` names the version of spec-graph or spec-guard.
