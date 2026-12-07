---
principle: one-source-of-truth
module: core
engine: spec-graph
config: links-resolve.json
---
# links-resolve

A name is only as good as the links that use it. This check runs spec-graph,
with the settings in [links-resolve.json](links-resolve.json), over every
Markdown file at the project's root and under `docs/`, and fails when:

- a link names a Markdown document that does not exist;
- a link names an anchor, such as a rule's slug, that its document does not
  have;
- a citation matches more than one document;
- two documents have the same name, so one of them would be left out of the
  graph and nothing in it would be checked. spec-graph names a document by its
  file name, so two files called `release.md` in two directories are two
  documents with one name.

A link to a file that is not Markdown, such as `tools/check.mjs`, is a link to
source and is not read here. A link to a Markdown document outside the files
this check reads is a warning, not a failure.

Those Markdown files are taken from the tree every check reads, which
[no-serial-ids](no-serial-ids.md) describes. In a git work tree, the runner
gives spec-graph each path git ignores, so generated Markdown such as an
ignored `docs/generated/` is not read, and gives it back the build
directories' names spec-graph would otherwise skip, so a `docs/build/` that
git does not ignore is read. Outside a git work tree, spec-graph leaves out
the same build directories by name. One difference remains: spec-graph reads
the Markdown in another git work tree below `docs/`, where the other checks
read nothing.

spec-graph also reads an identifier written in prose, a word and a number such
as `ADR-0007` or `RFC 9111`, in any of its spellings (`RFC-9111`, or `RFC` at
the end of a line and the number on the next), as a citation of a numbered
document, once a document of that family is among the files it reads. So a
project that keeps its own RFCs in `docs/rfcs/` makes every `RFC` and a
number a citation, and one that names none of its documents, such as the
IETF's `RFC 9111`, fails here. Where a family's identifiers name something
outside the project, `dev-method.json` says so in `ignoreFamilies`: each
family's name as its identifiers are written, in any case, and a `why`.

```json
"ignoreFamilies": [{ "family": "RFC", "why": "The IETF's RFCs are cited by number; the project's own RFCs are linked by path" }]
```

The runner gives each family to spec-graph as `--ignore-family`, as written,
prints each declaration on every run, and says how many references it passed
over. A reference of an ignored family that names exactly one document is
still a link; one that names none, or more than one, is passed over, not
reported. Every other link is held as before, and a link to a missing
document still fails. [dev-method-json](dev-method-json.md) holds the
declarations' shape.

spec-graph's lifecycle rules, such as `ghost-handover`, are switched off here:
they are about a project's own specifications, which the project may run
spec-graph over with its own configuration.
