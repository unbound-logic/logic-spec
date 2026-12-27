---
module: core
---
# dev-method-json

`dev-method.json`, at the project's root, pins the version of the method the
project follows, the sha256 of the vendored copy, the optional modules it uses,
and every place it departs from the method. Its shape is
`schema/dev-method.schema.json`. This check holds the file to that shape. It
holds no principle, so no exception can switch it off: it is what makes the
exceptions trustworthy.

The file is there.

<!-- @assert-present file="dev-method.json" -->

`method` names this repository.

<!-- @assert-count target="dev-method.json" regex="true" expected="1" symbol='"method"\s*:\s*"Dancraft3746/dev-method"' reason="method must be exactly Dancraft3746/dev-method" -->

`version` is a release of the method, written `MAJOR.MINOR.PATCH`.

<!-- @assert-count target="dev-method.json" regex="true" expected="1" symbol='"version"\s*:\s*"(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)"' reason="version must be MAJOR.MINOR.PATCH, such as 1.0.0" -->

`sha256` is 64 lowercase hex digits.

<!-- @assert-count target="dev-method.json" regex="true" expected="1" symbol='"sha256"\s*:\s*"[0-9a-f]{64}"' reason="sha256 must be the 64 lowercase hex digits of the vendored SHA256SUMS" -->

`modules` lists only the modules the method defines, by name, each at most
once.

<!-- @assert-count target="dev-method.json" regex="true" expected="1" symbol='"modules"\s*:\s*\[\s*(?:"(?:decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)"(?:\s*,\s*"(?:decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)")*)?\s*\]' reason="modules may hold only decisions, brief, supply-chain-ledger, renovate, dependabot, quantities, mutation-testing and problem-records" -->

<!-- @assert-absence target="dev-method.json" regex="true" symbol='"modules"\s*:\s*\[[^\]]*("[a-z-]+")[^\]]*\1' reason="a module is listed twice" -->

Every exception has three keys, in any order: `rule`, the name of the
principle the project departs from, such as `one-language`; `why`, which is
not blank; and `until`, the slug of the todo whose closing ends it, such as
`remove-python`, never a serial ID. Or it has four: those three and `part`,
which is not blank and names the part not met yet, of a principle or of a
module; then `rule` is the principle's name or the module's. An exception
with a `part` switches off no check, and a module's name is accepted only
with one. Each key is found by whole key-value pairs, so a key written
inside a value, or a brace in one, misleads nothing.

<!-- @assert-count target="dev-method.json" regex="true" expected="1" symbol='"exceptions"\s*:\s*\[\s*(?:(?:\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\}|\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers|decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"part"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\})(?:\s*,\s*(?:\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\}|\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers|decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"part"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\}))*)?\s*\]' reason="each exception is { rule, why, until }: rule the name of a principle, why not blank, until the slug of a todo; or { rule, part, why, until }: part not blank, rule the name of a principle or of a module" -->

`externalIds`, which may be left out, declares the identifiers the project's
tree holds that something outside the project assigns, and that
`no-serial-ids` would otherwise read as counters, such as a scanner's check
IDs. Each has two keys, in this order: `pattern`, a regular expression
anchored at both ends, `^` to `$`, which a whole ID must match; and `why`,
which is not blank and says whose identifiers they are.

<!-- @assert-absence target="dev-method.json" regex="true" symbol='"externalIds"\s*:(?!\s*\[\s*(?:\{\s*"pattern"\s*:\s*"\^(?:[^"\x5c]|\x5c.)*\$"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\}(?:\s*,\s*\{\s*"pattern"\s*:\s*"\^(?:[^"\x5c]|\x5c.)*\$"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\})*)?\s*\])' reason="each external ID is { pattern, why }: pattern a regular expression from ^ to $, why not blank" -->

`labels`, which may be left out, declares the families of labels the
project's tree holds: positions in one reviewed document, such as a paper's
numbered theorems, or ordinals that convey a sequence. `no-serial-ids` leaves
them out. Each has two keys: `prefix`, the family's prefix, written out
exactly as `no-serial-ids` reads one, such as `MT` for `MT-4` or `ABC-D` for
`ABC-D-12`, never a regular expression; and `why`, which is not blank and says
which document the labels are positions in.

`productIds`, which may be left out, declares identifiers that belong to the
project's product, where the product works with them: its own published codes,
never reused and resolved through a catalogue whose entries carry slug titles;
and the identifiers of the formats it handles, with the fixtures that prove
it. `no-serial-ids` leaves them out in those paths only. Each has three keys:
`prefixes`, a list of one or more prefixes, each written out as a label's is;
`paths`, a list of one or more paths from the project's root, each a file or a
directory, written out with forward slashes, with no `.` or `..` segment, no
empty segment, no glob character (`*`, `?`, `[`, `]`, `{`, `}`), no backslash
and no quote; and `why`, which is not blank.

`registers`, which may be left out, declares the shape a definition took in a
register that numbered its entries, such as a heading `#### R12:`, so that no
new definition of that shape comes back. `no-serial-ids` refuses every line
of the tree that the shape matches. Each has two keys: `definition`, a
JavaScript regular expression, read with the `u` flag, that a line is tested
against, starting with `^` and holding at least one more character; and
`why`, which is not blank.

`anchorSources`, which may be left out, declares where the
project's own documents define slugs ([slugs-resolve](slugs-resolve.md)).
Each entry has three keys, in any order, in one of two forms: `files`,
`heading` and `why`, or `files`, `firstColumn` and `why`. `files` is a list
of one or more Markdown files, each written out as a product ID's path is
and ending `.md`, none named twice, and none of the method's own registers,
`docs/todo.md`, `docs/quantities.md` or a file under `docs/rules/`.
`heading` is the level whose headings are anchors, written as the file
writes it: `##`, `###`, `####`, `#####` or `######`. `firstColumn` is the
header of the first column of the tables whose rows are anchors, as written:
not blank, with no white space at either end, no `|` and no control
character. `why` is not blank.

The runner holds the entries of these four keys, and of `problemClasses` and
`automatedAuthors` below, for this check. One function in
it decides whether each entry has the shape above: the runner reports each
one it refuses as this check's finding, and applies exactly the others, so
this check and the runner cannot disagree. The function reads each value as
JSON reads it, as the schema does: a JSON escape is the character it stands
for, and an entry's keys may come in any order. Where `dev-method.json`
writes a key twice, of which JSON keeps only the last, or writes a key with a
JSON escape, the runner reports that as this check's finding too, and applies
no entry of the six keys. It applies none either where the file's keys are
not the ones the assertion below requires, in its order, which that
assertion reports. The rename tool reads anchor sources with the same
function, and refuses to run where the runner would apply none.

`ignoreFamilies`, which may be left out, names the families of references
that [links-resolve](links-resolve.md) passes over: words spec-graph reads as
a citation of a numbered document, such as `RFC 9111`, where the project means
none of its documents. Each has two keys, in this order: `family`, the
family's name as its identifiers are written, in any case, such as `RFC` or
`Q`: every name spec-graph reads as a family's and no other, a letter and then
up to fifteen letters, digits and underscores, never ending in one; and
`why`, which is not blank and says whose identifiers they are.

<!-- @assert-absence target="dev-method.json" regex="true" symbol='"ignoreFamilies"\s*:(?!\s*\[\s*(?:\{\s*"family"\s*:\s*"[A-Za-z](?:[A-Za-z0-9_]{0,14}[A-Za-z0-9])?"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\}(?:\s*,\s*\{\s*"family"\s*:\s*"[A-Za-z](?:[A-Za-z0-9_]{0,14}[A-Za-z0-9])?"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\})*)?\s*\])' reason="each ignored family is { family, why }: family a name spec-graph reads as a family's, as its identifiers are written, such as RFC or Q; why not blank" -->

`linkAnchors`, which may be left out, says how
[links-resolve](links-resolve.md) binds a link's `#anchor`. Its one value is
`"rendered"`, written so: an anchor binds only what GitHub and Forgejo render,
compared exactly, and every anchor the namespace places in a file must render
there and nowhere else in it. Left out, an anchor binds as spec-graph binds
it by default. The runner applies the value only where it applies the six
keys it holds, and only as written here, so where this check and JSON could read
it apart, the mode is not applied and this check fails the run.

<!-- @assert-absence target="dev-method.json" regex="true" symbol='"linkAnchors"\s*:(?!\s*"rendered"\s*[,}])' reason="linkAnchors is the string rendered, written so, or it is left out" -->

`problemClasses`, which may be left out, names the project's own problem
classes ([problem-records](problem-records.md)). Each has two keys, in any
order: `name`, the slug of an anchor of the project, a rule's, a todo's, a
quantity's or one its `anchorSources` declare; and `shared`, the
[shared class](problem-classes.md) it belongs to, or `none` where it belongs to
none. No name is there twice.

`automatedAuthors`, which may be left out and comes last, names the accounts
whose pull requests need no Declaration. Each has two keys, in any order:
`login`, the account's name as the forge writes it, with no white space, such
as `dependabot[bot]`; and `why`, which is not blank.

Either key is a finding where `modules` does not list `problem-records`, since
nothing would then read it. That, a name that is no anchor, a name there twice
and a `shared` that is no shared class are the four things about these keys the
schema cannot see.

The whole file is one object with the keys `$schema` (optional), `method`,
`version`, `sha256`, `modules`, `exceptions`, `externalIds` (optional),
`labels` (optional), `productIds` (optional), `registers` (optional),
`ignoreFamilies` (optional), `anchorSources` (optional), `linkAnchors`
(optional), `problemClasses` (optional) and `automatedAuthors` (optional), in
that order, and nothing else. The assertions above say which value is wrong; this one
says that the file as a whole is what the schema describes. For `labels`,
`productIds`, `registers`, `anchorSources`, `problemClasses` and
`automatedAuthors` it holds only that each is a list of objects whose values
are strings or lists of strings, which every entry the runner accepts is.

<!-- @assert-count target="dev-method.json" regex="true" expected="1" symbol='(?<![\s\S])\s*\{\s*(?:"\$schema"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)?"method"\s*:\s*"Dancraft3746/dev-method"\s*,\s*"version"\s*:\s*"(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)"\s*,\s*"sha256"\s*:\s*"[0-9a-f]{64}"\s*,\s*"modules"\s*:\s*\[\s*(?:"(?:decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)"(?:\s*,\s*"(?:decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)")*)?\s*\]\s*,\s*"exceptions"\s*:\s*\[\s*(?:(?:\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\}|\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers|decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"part"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\})(?:\s*,\s*(?:\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\}|\{(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"rule"\s*:\s*"(?:one-source-of-truth|every-obligation-checked|records-match-decisions|verify-once|clocks-on-schedule|close-what-you-open|humans-decide|one-language|names-not-numbers|decisions|brief|supply-chain-ledger|renovate|dependabot|quantities|mutation-testing|problem-records)")(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"part"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.))(?=\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*)*"until"\s*:\s*"(?=[a-z0-9-]{3,40}")[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+")\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*,\s*"(?:rule|part|why|until)"\s*:\s*"(?:[^"\x5c]|\x5c.)*"\s*\}))*)?\s*\](?:\s*,\s*"externalIds"\s*:\s*\[\s*(?:\{\s*"pattern"\s*:\s*"\^(?:[^"\x5c]|\x5c.)*\$"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\}(?:\s*,\s*\{\s*"pattern"\s*:\s*"\^(?:[^"\x5c]|\x5c.)*\$"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\})*)?\s*\])?(?:\s*,\s*"labels"\s*:\s*\[\s*(?:\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\}(?:\s*,\s*\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\})*)?\s*\])?(?:\s*,\s*"productIds"\s*:\s*\[\s*(?:\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\}(?:\s*,\s*\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\})*)?\s*\])?(?:\s*,\s*"registers"\s*:\s*\[\s*(?:\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\}(?:\s*,\s*\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\})*)?\s*\])?(?:\s*,\s*"ignoreFamilies"\s*:\s*\[\s*(?:\{\s*"family"\s*:\s*"[A-Za-z](?:[A-Za-z0-9_]{0,14}[A-Za-z0-9])?"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\}(?:\s*,\s*\{\s*"family"\s*:\s*"[A-Za-z](?:[A-Za-z0-9_]{0,14}[A-Za-z0-9])?"\s*,\s*"why"\s*:\s*"\s*(?:[^"\x5c\s]|\x5c.)(?:[^"\x5c]|\x5c.)*"\s*\})*)?\s*\])?(?:\s*,\s*"anchorSources"\s*:\s*\[\s*(?:\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\}(?:\s*,\s*\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\})*)?\s*\])?(?:\s*,\s*"linkAnchors"\s*:\s*"rendered")?(?:\s*,\s*"problemClasses"\s*:\s*\[\s*(?:\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\}(?:\s*,\s*\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\})*)?\s*\])?(?:\s*,\s*"automatedAuthors"\s*:\s*\[\s*(?:\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\}(?:\s*,\s*\{\s*(?:"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\])(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*"\s*:\s*(?:"(?:[^"\x5c]|\x5c.)*"|\[\s*(?:"(?:[^"\x5c]|\x5c.)*"(?:\s*,\s*"(?:[^"\x5c]|\x5c.)*")*)?\s*\]))*)?\s*\})*)?\s*\])?\s*\}\s*(?![\s\S])' reason="dev-method.json must be one object with $schema (optional), method, version, sha256, modules, exceptions, externalIds (optional), labels (optional), productIds (optional), registers (optional), ignoreFamilies (optional), anchorSources (optional), linkAnchors (optional), problemClasses (optional) and automatedAuthors (optional), in that order, and no other key; see schema/dev-method.schema.json" -->
