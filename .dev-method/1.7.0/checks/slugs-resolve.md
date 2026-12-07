---
principle: one-source-of-truth
module: core
engine: runner
---
# slugs-resolve

A slug names exactly one thing in the tree, so a citation needs no path and a
rename is one search. This check is held by the runner, since it looks across
every file, and fails when:

- **a slug names two things.** Rules, in every topic document, todos,
  quantities, and the method's nine principles share one namespace of anchor
  slugs: `pin-by-digest` cannot be both a rule and a todo, and no rule may be
  called `verify-once`.
- **a topic document has the name of an anchor.** A topic's slug is its file
  name, and no rule, todo, quantity or principle has it.
- **two decision records have one slug.** A record is named by its date and
  its slug, and the slug, after the date, names one record.
- **a `[[slug]]` outside Markdown names nothing.** In code, tests,
  configuration and workflows, a slug is cited as `[[pin-by-digest]]`, or a
  decision record by its whole name, as `[[2026-11-11-vendor-the-checks]]`.
  Every such citation names a rule, a todo, a quantity, a principle or a
  record. In Markdown, a slug is cited by a link with its anchor, which
  [links-resolve](links-resolve.md) holds.

What it reads as a citation is `[[`, a slug of two words or more, and `]]`,
so a single-word name in double brackets, such as a TOML table `[[package]]`
quoted in a comment, is never one. In a `.toml` or `.lock` file, a `[[` that
starts a line opens an array of tables and is never a citation, whatever
follows it. It reads every file but Markdown and binary files, in the tree
every check reads, which [no-serial-ids](no-serial-ids.md) describes: in a git
work tree, every file git does not ignore; outside one, every file but build
output, told by name (`vendor`, `dist`, `build`, `out`, `target`, `coverage`
and the other directories spec-graph's walk skips). Version control,
`node_modules`, the vendored method in `.dev-method` and any other git work
tree below the root are never read.

That a retired slug is never given to something else is not held here:
holding it would need a list of retired slugs, which is an alias by another
name. It is a judgment for review.
