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

## Rendered anchors

By default an `#anchor` binds as spec-graph binds it: a heading in any case or
spelling, a heading's `{#id}`, a register row's key or item ID all bind,
though GitHub and Forgejo render none of them as that anchor, so a reader who
follows such a link lands at the top of the page. Where `dev-method.json`
says

```json
"linkAnchors": "rendered"
```

the runner passes `--anchors rendered`, and an anchor binds only what the
forges render, compared exactly: a heading's anchor as GitHub makes it, `-1`
and `-2` for a repeated one, an `id` on an element, a `name` on an `<a>`, and
a register row's own anchor. A link that binds nothing else fails, and its
finding carries spec-graph's hint on what to link instead. Rendered mode needs
@spec-family/spec-graph 0.28.0 or newer; on an older one the run says which,
and exits 2.

In rendered mode this check also proves that every anchor the namespace of
slugs places in a file, each rule's, todo's and quantity's heading and each
anchor a project declares in `anchorSources`, renders in that file, and
nowhere else in it. Two readings must agree on it.

The first is the checks' own: the reader that reads a declared file, which
models the code fences, HTML comments and front matter that can hide a
heading and refuses what it does not model. Each anchor's line starts at the
first column: a rule's, todo's or quantity's `## ` heading, or a declared
heading or table row. Two facts of CommonMark, which GitHub and Forgejo both
follow, settle which blocks can keep such a line from rendering:

- Block structure is settled before any inline HTML is read, so a tag within
  a line, in a code span or not, cannot keep the next line from being a
  heading; and an ATX heading interrupts a paragraph.
- A line at the first column that continues no paragraph closes every block
  quote and list item open above it, and every fence or HTML block they hold;
  only a paragraph runs on lazily.

So only a block at the top level can hide an anchor's line: a code fence, an
HTML block of any of its seven kinds, front matter or a comment. The reader
models the code fences at the first column, comments and front matter, so an
entry in one is not shown, and its first line is a finding, the entry not
linked. Every other line that may open such a block at the top level is a
finding at that line, as the reader refuses it: a line that starts with a tag
or a fence after white space only. So is a line at the top level that starts
with `$$` or `\[` and does not close it on the line, which a forge's math
extension may read as the start of a display-math block, hiding the lines up
to its end: Gitea's default does so for `$$`, and for `\[` where it is turned
on, while Forgejo 15 does so only in a wiki, so a repository's files on
Forgejo are not affected today. So are a
line's own structure the reader refuses, a lone carriage return or a control
character, and front matter it cannot read. And so is a line on which an
anchor a forge may render is written with a character reference: a
heading's text, ATX or a line of a setext heading's paragraph, that holds
`&` and `#` or a letter up to `;`, or an `id`, a `name` or a footnote's label
that holds `&` and `#` or a letter, with or without the `;`, since an HTML
parser decodes a reference in an attribute without one too. A forge decodes
it as it renders the anchor, and the checks model none of HTML's references:
character references in anchors are not supported in rendered mode; write
the character itself. An `&` with no reference after it, as in `R&D`, is
text, and is read as written. What the reader refuses in a
declared file and does not count here: a tag or a comment end within a line,
and a fence or a tag behind `>` or a list item's marker, with the lines of a
fence opened on a list item's marker line, behind `-`, `*`, `+`, `1.` or `1)`, up to
its closer or the item's end. slugs-resolve still holds a declared file to
all of it.

The reader hides a line only in a code fence opened at the first column, a
comment block opened at the first column, or front matter, which every forge
hides too. Every other line it shows, a line it refuses included. So every
anchor a forge may render in the file stands on a line the reader shows. The
suite proves it: `test/reader-invariant.mjs` models those three blocks apart
from the reader and compares the two, line by line, over every Markdown file
of this repository and its fixtures; run alone, it compares them over a
project's tracked Markdown.

spec-graph reads blocks by a model of its own, which differs from the forges'
in places. Among them, spec-graph 0.28.0:
- reads no heading in a list item;
- reads a fence opened on a list item's marker line as no fence, and a closer
  indented below it as a fence that runs on past the item's end;
- holds a comment opened in a paragraph, in a block quote or in the tail of a
  comment block's line open to its `-->`;
- and reads a line indented four columns in a list item as code once a
  heading in the item has ended the list.

Where they differ, a heading a forge renders is not one spec-graph reads. So
the second run below does not rest on spec-graph's reading of the file's
blocks: it lifts every heading out of them.

The second is spec-graph's rendered mode. For each such file it runs
spec-graph twice: first on exactly two paths, a copy of the file at its own
path and one generated document that links to each of its anchors after a
mode control; then on exactly the three paths, those two and a lifted
document. The mode control links to the generated document's own title by an
anchor that differs from the rendered one in case only, and must not bind, so
the run read anchors as the forges render them; where the namespace places
no anchor, it runs alone, since it vouches for the flag of this check's main
run too.

- Over the file as it is, each link must bind, and a control link to an
  anchor the file cannot render must not.
- Over the file with each anchor's slug renamed on the anchor's own line, a
  whole word at a time, to a word of the same shape, so no block of the page
  changes, each link to the slug must be broken, or another element of the
  file renders the anchor too and a link to it may land there; the finding
  says to rename that element. And each link to the new word must bind, so
  the run read the renamed line.
- In the same run, over the lifted document, each link to the slug must be
  broken too. The lifted document holds each heading a forge may render on a
  line the reader shows, the renamed lines' included, lifted out of every
  block in the file's order, as an ATX heading on a line of its own:
  - each line that is an ATX heading once the block quote and list item
    markers before it are taken away;
  - and, above each line that is a setext underline once they are taken
    away, the lines of the paragraph it may end, each run of them up to the
    underline, joined by a space and joined by nothing.

  A heading whose text holds `<!--` is lifted twice, once with its comments
  taken away and once with its `<!--` written as text, so no lifted heading
  opens a comment. A heading opens the lifted document and one closes it, and
  both must bind, so the run read every lifted heading. spec-graph numbers the
  lifted headings `-1` and `-2` as a forge numbers the file's, so a link to
  the slug that binds there means a heading a forge may render takes the
  anchor, as a twin, or takes it from the entry by numbering. The finding
  says to rename that heading. And an `id` or a `name` written on a line the
  reader shows, or a footnote's label as `fn-` or `fnref-` before it, that
  equals a slug in any case is a finding too, since a forge may render it as
  the anchor.

Lifting more than a forge renders can hide no twin. With GitHub's numbering,
across every sequence of up to seven headings over five base anchors, an
entry loses its anchor only where a link to some entry's slug binds with the
entries renamed. And a heading inserted anywhere in a sequence takes no
anchor away from those the rest renders, across every insertion into every
sequence of up to six headings over six bases. Both were checked by brute
force for 1.9.0, by two scripts in dev-method's repository that the suite
does not run, each of which says what it printed:

- `test/proofs/numbering-brute.mjs`: wherever numbering takes an entry's
  anchor, a link to some entry's slug binds with the entries renamed.
- `test/proofs/numbering-insert.mjs`: a heading inserted anywhere takes no
  anchor away, so lifting more than a forge renders hides no twin.

The second run is conservative in one order: an entry `## x` followed, later
in the same file, by a heading `### x` that is no entry fails, in the file or
in the lifted document, though a forge gives the later heading the anchor
`x-1` and a link to `#x` reaches the entry. Renaming the later heading clears
it.

The runner says how many anchors in how many files it linked, whether the
check passes or not. The generated document's name, the lifted document's, the controls' and each
renamed word are made longer until neither the file's text nor its path holds
them. A run the runner cannot read stops the check, and the run exits 2,
never passes: spec-graph exiting otherwise than 0 or 1, a report it does not
read, or one that does not match the run that wrote it, by its command, by
the version installed, or by exiting 1 where it reports no error or 0 where
it reports one; a duplicate document id, a file of the run not read, the
mode control or the control link bound, a renamed anchor's link broken, the
heading that opens or closes the lifted document not bound, a file
that is a symbolic link or stands below one, or a file whose path holds a
character other than letters, marks, digits and `. _ ~ ! $ ' ( ) + , ; = @ / -`.
What spec-graph writes on stderr when it fails is said a line at a time,
after `- spec-graph wrote on stderr:`, and escaped as every line the runner
says.

This is the one place the runner writes: in rendered mode only, the copies
and the generated documents go into one directory of its own under the
system's temporary directory, named `dev-method-anchors-` and a random
suffix, which it removes when the check ends, whatever its outcome.
