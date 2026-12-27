---
module: problem-records
engine: runner
---
# problem-records

With the module, every pull request's description starts with a Declaration
that a script can read, and the classes it and the todos name are classes that
exist. The runner holds the form. Whether a declaration is true is review's.
This check names no principle, so no exception of a project switches it off:
a project that does not want it does not list the module.

## The Declaration

The first line of the description that is not blank is `## Declaration`. The
section ends at the next line that starts with `## ` and shows a letter or a
digit. Any mark may stand before that letter or digit but `<`, `&`, `\`, `]`
and a character nobody sees. A description has one such section: a second, in
a line that starts with `#`, is refused. Every line in it that is not blank is
one label, a colon, one space and a text, on one line. The labels come in one
of these orders:

```text
Not a fix, Caught before merge
Class, Root cause, Removed at the root, Siblings, Caught before merge
Class, Root cause, Not removable at the root, Guard, Siblings, Caught before merge
```

| Label | Its text |
| --- | --- |
| `Not a fix:` | What the change is instead, in a sentence. |
| `Class:` | The classes that fit, one, or two joined by `, `: shared ones or the project's own. Or `unlisted`, alone. |
| `Root cause:` | The decision or the omission without which it could not have happened, in a sentence. "Not known yet" is an answer for a revert. |
| `Removed at the root:` | What makes it impossible now. |
| `Not removable at the root:` | Why it can still happen, and why nothing stronger than the guard does. |
| `Guard:` | One of `check <what>; seen red: <how>`, `question <where it is asked>`, `rule <slug>` or `todo <slug>`. A test that covers the whole class is a check. The rule or the todo is in the tree, and the todo has a `**Class:**` line. `todo` is for a guard that is still to come, as after a revert. |
| `Siblings:` | `not due` where the five steps are not due, or `<where, and what was found>; not covered: <where>`. The second part always holds the words `other projects`, whether there are any or not, so that it tells nobody anything. |
| `Caught before merge:` | `none`, or one class for each problem that a review, the design's included, or a required check stopped in this pull request, joined by `, `; the same class twice for two problems, and `unlisted` where none fits. A slip of spelling or format is not one. |

`Siblings:` says whether the five steps were made, and never why they were due:
the reason could tell a reader that a release has the fault.

A fix of a problem the same pull request made is not a fix: it is what
`Caught before merge:` counts. A pull request that fixes two problems is two
pull requests. Everything else is refused: another label or order, a label in
bold or in a list, a second line of text, a comment. A finding names the line,
the label and at most the code of one character, and never prints the
description.

**A text shows as it was written.** Outside backticks it holds letters,
digits, the space, the marks `. , ; ! ? ' " ( ) - / + = % # >`, a colon that
ends a word, an underscore inside a word, and any punctuation or mathematical
sign that is not ASCII. A name, a path or code stands in one pair of
backticks, with no letter or digit outside backticks between it and the space
before it. A text has at least one letter or digit. So a comment, a link that
hides its address, an entity, an escape or a character nobody sees is refused
without being named here. What a forge makes a link of by itself, such as
`www.example.org`, still shows as it was written.

A project puts this at the top of its pull request template. As it stands it is
refused, so it cannot be left unfilled; delete the lines the change does not
need.

```text
## Declaration

Class: <one class, or two>
Root cause: <one sentence>
Not removable at the root: <one sentence>
Guard: check <what>; seen red: <how>
Siblings: <where, and what was found>; not covered: other projects
Caught before merge: <none, or classes>
```

## Where the description comes from

- `run.mjs --pull-request <file>` reads the event the forge gives a job, the
  file `GITHUB_EVENT_PATH` names on GitHub and on Forgejo. It needs no token
  and no network.
- `run.mjs --description <file>` reads a draft, before the pull request is
  opened.

Neither needs the engines or an installation. The runner proves the vendored
copy, reads the version, the modules and the classes from `dev-method.json`
with its own reader, judges the Declaration and the slugs it names, and nothing
else: the rest of `dev-method.json` is the ordinary run's. It exits 0 when the
Declaration is well formed. It exits 1 when it is not, a description that is
empty or missing included, or when the vendored copy or `dev-method.json`
cannot be trusted. It exits 2 when it had nothing to judge: no file, no JSON,
an event without a pull request, such as a push, or a project that does not
list the module. Exit 2 is never a pass. The ordinary run judges no
description, and prints which workflow does.

A red run is mended by editing the description. The edit starts a new run; a
run started again reads the description its event had, not the one there is now.

## The workflow

The method vendors the whole workflow, one file for each forge:
`problem-records.github.yml` and `problem-records.forgejo.yml`, beside this
document. A project copies its forge's file to
`.github/workflows/declaration.yml` or `.forgejo/workflows/declaration.yml`
and puts its own value in place of each mark:

| Mark | Its value |
| --- | --- |
| `<runner>` | One label of a runner. |
| `<commit>` and `<tag>` | The commit an action is pinned to, all 40 digits, and the release it belongs to. |
| `<image>` | The image the job runs in, by digest. It holds git and Node 22 or later. |

The ordinary run compares the two files line by line. Nothing else may differ,
but for how a line ends, and it names the first line that does. Each of the
two workflow folders that holds a tracked workflow, a `.yml` or a `.yaml`
file, holds its own forge's file, so it does not matter which folder a forge
reads when there are both; where neither holds one, the run is red. Git says
which files are tracked, so outside a git work tree the ordinary run exits 2.

- `types` has `edited`, and there is no filter by path or branch: every pull
  request is judged at every change of its text.
- `concurrency` cancels the older run, so that the last description decides.
- Each script starts with `ulimit -c 0`, for the projects whose rule is that no
  step leaves a core dump.
- The Forgejo file calls no action. It fetches the commit with git.

What a project might want to add stays out, because each addition would have to
be judged. A step has no name. `ready_for_review` is not in `types`: a draft is
judged when it is opened and at each edit.

## How a project adopts the module

The pin, the vendored copy, `automatedAuthors`, `problemClasses` and the
workflow are read from the change that is judged, so a pull request could
change its own judge. So the order is:

1. Make `dev-method.json`, `.dev-method/` and the workflow folder protected
   paths.
2. Name the project's own classes in `problemClasses` and then its bots in
   `automatedAuthors`, in the pull request of step 3: without the module both
   keys are a finding, and so are the two in the other order.
3. List the module, copy the workflow and `git add` it, and put the block for a
   template ([The Declaration](#the-declaration)) into the project's own pull
   request template. This pull request needs a Declaration itself.
4. Open it with an empty description, see the job `declaration` red, and mend
   it by an edit.
5. After the merge, make the job `declaration` required on the main branch.

Steps 1 and 5 are the forge's to hold. A pull request that was open before gets
its first run at its next push or edit once its branch holds the workflow, so
bring it up to its base.

## Classes in the tree

- The shared classes are the third-level headings of
  [problem-classes](problem-classes.md). With the module they join the one
  namespace of anchor slugs ([slugs-resolve](slugs-resolve.md)), so no rule,
  todo or anchor of the project has the name of one.
- `problemClasses` in `dev-method.json` names the project's own classes, each
  an anchor of the project, with the shared class it belongs to, or `none`
  where it belongs to none.
- A line of `docs/todo.md` that starts with `**Class:**` goes on with a class
  as `` `slug` ``, a class as `[slug](file.md#slug)`, or `none (why)`. An entry
  has at most one. The run prints how many entries have one and how many do
  not.

## Automated authors

`automatedAuthors` names the accounts whose pull requests need no Declaration,
each with a `why`: a bot that writes its own descriptions. The runner compares
the `login` of the event's pull request exactly, prints that it passed the
pull request for that reason, and still reads a Declaration that is there.

## What it cannot see

- A declaration that is well formed and wrong: a class that does not fit, a
  cause that is not the cause, a search nobody made, `not due` where it was
  due, a fix that calls itself no fix, a text whose words say nothing.
- A second Declaration that only looks like one: indented, underlined, as HTML,
  in a quotation, or with more words in its heading. The first is the one that
  is judged and counted.
- What stands beside the words `other projects`. A private name there is for
  review to find.
- Whether the forge requires the job.
- A run of an older description that somebody starts again: it can turn the head
  green for a text that is gone. The way out of a red run is an edit.
- An edit just before a merge: until its run starts, the older run is still
  green.
- Another workflow that reports under the same name, or a pinned commit that is
  not the release its `<tag>` names.
- A person's commit on a bot's branch.
- A letter that looks like another, or a sign that Unicode counts as a letter
  and draws as nothing.

## For a script that counts

`checks/problem-records.mjs` exports `readDeclaration(body, names)`, which the
runner uses too, so a script reads a declaration the way the check does. A
pull request it cannot read is counted as unread, never as no problem. A fix
with two classes is one problem and counts once in each. A class of the
project's own counts as its `shared` in `problemClasses`, and a fix whose two
classes come to one shared class counts there once. `classesIn(text)`, from the
same file, gives the shared classes in the text of `problem-classes.md`.
