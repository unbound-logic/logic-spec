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
  quantities, the method's nine principles and the anchors a project declares
  share one namespace of anchor slugs: `pin-by-digest` cannot be both a rule
  and a todo, and no rule may be called `verify-once`. With the module
  `problem-records`, the shared classes of
  [problem-classes](problem-classes.md) are in it too.
- **a topic document has the name of an anchor.** A topic's slug is its file
  name, and no rule, todo, quantity, principle, declared anchor or shared
  class in the namespace has it.
- **a declared anchor source holds something that is not an anchor.** A
  project declares its own anchors in `dev-method.json`'s `anchorSources`, a
  heading level or a table's first-column header in named Markdown files,
  and every one is read, outside fenced code blocks and HTML comments:
  - every heading of a declared level is one slug, as `### reading-empty-domain`;
  - every body row of a table whose first column is headed with the declared
    text, the header cell trimmed and compared exactly, case included, has a
    first cell that, trimmed, is exactly `<a id="S"></a>` followed by
    `` `S` ``, with S a slug and nothing after it.
- **a declared file is not plain Markdown the checks can read.** So that
  what the checks read is what a forge renders, each of these is a finding
  at its line: a carriage return not followed by a line feed; any other
  control character but tab, NUL, a vertical tab and a form feed among
  them, and U+007F, anywhere in the file; a first line
  `---` that opens no front matter of the one allowed shape, a block of
  `key: value` lines holding no `<` between a first line `---` alone and
  the next line `---` alone, in which no anchor is read; a code fence that
  does not start at the first column, or stands in a block quote or a list
  item; a backtick fence whose info string holds a backtick; a line that
  starts with an HTML tag, but for an HTML comment at the first column, and
  for a line of spaces and comments each closed on it, with nothing but
  spaces between and after; `--!>`, `<!-->` or `<!--->` outside a
  code fence; and, outside a code fence, a `<` the allowlist does not allow,
  each judged on its own wherever it stands, in a code span, after a
  backslash, in a link or in an attribute's value too. On a comment block's
  first and last lines, and on a line that opens a comment at the first
  column and closes it, no `<` stands outside the comments that close on the
  line, and a comment block's own text is not judged. On every other line a
  `<` is allowed as an autolink, as a `<!--` with a `-->` after it on the
  line, as a tag complete on the line of one of the phrasing elements `a`,
  `abbr`, `b`, `br`, `cite`, `code`, `del`, `dfn`, `em`, `i`, `img`, `ins`,
  `kbd`, `mark`, `q`, `s`, `samp`, `small`, `span`, `strong`, `sub`, `sup`,
  `u`, `var` and `wbr`, or where no tag can start, as in `a < b` or
  `Map<K, V>`; any other tag, a placeholder such as `` `<reason>` ``
  included, a tag its line ends inside, and `<!` or `<?` that opens no
  comment are findings. So is a table whose first column is headed with
  the declared text that follows neither a blank line nor a heading at the
  first column, whose delimiter row does not start with a pipe, or whose
  header and delimiter row have different numbers of cells, and so is a
  table headed so that has no row. Nothing is taken out of a line
  before it is read. A heading underlined by `===` or `---`, a table whose
  header has no leading pipe, a row after a line that is not a row, and a
  heading or a table in a block quote, after a list item's marker on its
  line, or indented by four spaces or more in a list item are neither read
  nor a finding: none is an anchor, so a citation of one names nothing. One
  indented by up to three spaces in a list item is read, as a forge renders
  it.
- **a declaration reads nothing, or is made twice.** A file in which a
  declared heading level or table header reads no anchor at all is a
  finding, which catches `"firstColumn": "key"` against a table headed
  `Key`. The same file and form declared twice is read once, and reported.
- **a declared anchor's id is not its own in its file.** No other heading in
  the file may render the same id, on GitHub or on Forgejo, and no other
  `id` or `name` attribute, or attribute block `{#id}` or `{id=…}`, may give
  it, whichever comes first, so a link reaches that anchor and nothing else.
  Every line of the file is read for that, code blocks and comments too. A
  heading's id is computed both ways and on the side that finds more: as
  GitHub does, punctuation dropped and each space a hyphen, and as Forgejo
  does, each run of punctuation and spaces one hyphen. A heading with markup,
  such as a link, a tag, a character reference, emphasis, code or an emoji
  code, may render any id whose letters and digits are, in order, among its
  own, numeric character references decoded. A heading in a block quote or
  a list, or underlined by `===` or `---`, counts too. An attribute's value
  is read as HTML reads it: across a line break, numeric character
  references decoded.
- **two decision records have one slug.** A record is named by its date and
  its slug, and the slug, after the date, names one record.
- **a `[[slug]]` outside Markdown names nothing.** In code, tests,
  configuration and workflows, a slug is cited as `[[pin-by-digest]]`, or a
  decision record by its whole name, as `[[2026-11-11-vendor-the-checks]]`.
  Every such citation names a rule, a todo, a quantity, a principle, an
  anchor the project declares, a shared class in the namespace or a record.
  In Markdown, a slug is cited by a link with its anchor, which
  [links-resolve](links-resolve.md) holds; a shared class stands there in
  backticks, since it is no anchor of the project.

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
