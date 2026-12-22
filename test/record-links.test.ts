// Tests of scripts/record-links.ts, the check of the rule records-outlive-todos of
// docs/rules/project-records.md. The real tree has no finding. Every other test writes a small tree to a
// temporary folder and compares the whole list of `path:line: sub` it reports, the same on Windows and on
// Linux; one compares messages. The base tree has no finding; each test changes it in one way.

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { format, recordLinkFindings, type Finding } from "../scripts/record-links.ts";

const REPO = fileURLToPath(new URL("../", import.meta.url));

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

const TODO = "docs/todo.md";
const LEDGER = "docs/design-review.md";
const NEW = "docs/records/2026-12-20-new.md";

/** A file's text from its lines, each ended by LF. */
const lines = (...text: string[]): string => `${text.join("\n")}\n`;

type Tree = Readonly<Record<string, string>>;
const BASE: Tree = {
  [TODO]: lines("# Todo", "", "The todos.", "", "## open-todo", "", "**A title.**", "", "**Next:** 2027-01-05", "", "Text."),
  [LEDGER]: lines("# Ledger", "", "See [the todo](todo.md#open-todo)."),
  [NEW]: lines("# New", "", "Names `open-todo`."),
};

function report(change: Tree, end = "\n"): Finding[] {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "record-links-"));
  roots.push(root);
  for (const [file, text] of Object.entries({ ...BASE, ...change })) {
    fs.mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    fs.writeFileSync(path.join(root, file), text.replaceAll("\n", end));
  }
  return recordLinkFindings(root);
}
const findings = (change: Tree, end = "\n"): string[] => report(change, end).map((f) => `${f.path}:${f.line}: ${f.sub}`);
/** The findings of a record whose line 3 on is `text`. */
const inRecord = (text: string): string[] => findings({ [NEW]: lines("# New", "", text) });

// The real tree.

test("the real tree has no finding", () => {
  assert.deepEqual(recordLinkFindings(REPO).map(format), []);
});

// What a record may hold.

test("the base tree has no finding", () => {
  assert.deepEqual(findings({}), []);
});

const COMMIT = "88af0b7c524216e9c449d6ec5b9d300920fb002c";
const FORGE = "https://github.com/unbound-logic/logic-spec/blob";
for (const text of [
  "[the todos](../todo.md) and [the ledger](../design-review.md#ledger)",
  "[the todos](../todo.md#todo)",
  "`open-todo` of `docs/todo.md`, linked as `../todo.md#<slug>`",
  "[the ledger][q] ![an image](x.png) [t](<../design-review.md> 'a title')\n\n[q]:\n  ../design-review.md#ledger",
  `[t](${FORGE}/${COMMIT}/docs/todo.md#open-todo)/[u](https://example.org/x#y)`,
  `[t](${FORGE}/${COMMIT}/docs/todo.md?plain=1#L53-L60)`,
  `[docs/todo.md](${FORGE}/${COMMIT}/docs/todo.md?plain=1) at #124`,
  "[`docs/todo.md`](../todo.md?plain=1), read at #124",
  "Is this in docs/todo.md? See #124.\nOr in docs/todo.md?\t#124.",
  `[t](${FORGE}/${COMMIT}/docs/todo.md#:~:text=A%20title) [u](${FORGE}/${COMMIT}/docs/todo.md#todo:~:text=A)`,
  `<https://github.com/an-owner/a.repository/blob/${COMMIT}/docs/todo.md#an-entry>`,
  `[t](${FORGE}/main/docs/todo-triggers.md#dates) [u](${FORGE}/main/docs/records/2026-12-20-a-todo.md#decision)`,
  "R&D reads `entry.href)`, `rows![0]` and `a && b;` at 100%",
  "`files.map(src => src.text)`, `entry.href === undefined` and `--src=lib`",
]) {
  test(`a record may hold ${JSON.stringify(text)}`, () => {
    assert.deepEqual(inRecord(text), []);
  });
}

// What a record may not hold, by the line it is on: the name of the list and then an anchor, wherever it
// stands. GitHub links the entry in most texts down to the mark; spec-graph reads no link in many of them.

const U = "../todo.md#open-todo";
const REFUSED: readonly (readonly [text: string, ...subs: string[]])[] = [
  [`[t](${U})`, "3: link"],
  [`> [t](\n> ${U}\n> "title")`, "4: link"],
  [`[t][q]\n\n- > [q]:\n  > ${U}`, "6: link"],
  [`| a | b |\n|---|---|\n| \`x | [t](${U}) y\` |`, "5: link"],
  [`- a\n\n  > q\n\n    [t](${U})`, "7: link"],
  [`[<b title="]">x</b>](${U})`, "3: link"],
  [`![t](${U})`, "3: link"],
  [`${FORGE}/main/docs/todo.md#open-todo`, "3: link"],
  [`[t](${FORGE}/v1.0.1/docs/todo.md#open-todo)`, "3: link"],
  [`[t](${FORGE}/${COMMIT.slice(1)}/docs/todo.md#open-todo)`, "3: link"],
  [`[t](https://github.com/unbound-logic/logic-spec/blame/${COMMIT}/docs/todo.md#open-todo)`, "3: link"],
  [`[t](http://github.com/unbound-logic/logic-spec/blob/${COMMIT}/docs/todo.md#open-todo)`, "3: link"],
  [`[t](https://example.org/unbound-logic/logic-spec/blob/${COMMIT}/docs/todo.md#open-todo)`, "3: link"],
  [`[t](${FORGE}/${COMMIT}/../main/docs/todo.md#open-todo)`, "3: link"],
  [`[t](${FORGE}/${COMMIT}/docs/todo.md/../../../main/docs/todo.md#open-todo)`, "3: link"],
  [`[t](${FORGE}/${COMMIT}/docs/todo.md#open-todo) and [u](${U})`, "3: link"],
  [`[t](${FORGE}/${COMMIT}/docs/todo.md?plain=1) and [u](${FORGE}/main/docs/todo.md#open-todo)`, "3: link"],
  [`|[t](${FORGE}/${COMMIT}/docs/todo.md?plain=1)|[u](${FORGE}/main/docs/todo.md#open-todo)|`, "3: link"],
  ["[t](<../todo.md?a b#open-todo>)", "3: link"],
  [`[t](${FORGE}/${"a-branch-of-40-letters".padEnd(40, "x")}/docs/todo.md#open-todo)`, "3: link"],
  [`[t](${FORGE}/${COMMIT}/docs/todo.md#.) and [u](../todo.md#:~:text=open)`, "3: link"],
  [`[t](${FORGE}/${COMMIT}/docs/todo.md#todo) and [u](../todo.md#:~:text=open)`, "3: link"],
  [`[t](${U}) and [u](${U})\n[v](${U})`, "3: link", "4: link"],
  ["&amp; is a reference,\n\n`../todo.md#open-todo` a name", "3: hidden", "5: link"],
  ["[t](../to&#100;o.md#open-todo)", "3: hidden"],
  ["[t](../todo&#x2E;md#open-todo)", "3: hidden"],
  ["[t](../todo&#0000046;md#open-todo) [t](../todo&#x00002E;md#open-todo)", "3: hidden", "3: hidden"],
  ["[t](../todo.md&num;open-todo)", "3: hidden"],
  ["a <a href=\"../todo.md\n#open-todo\">t</a>", "3: hidden"],
  ["> <a\n> HREF\n> ='../to\n> do.md#open-todo'>t</a>", "4: hidden"],
  ["a <img src='../todo.md\n#open-todo'>", "3: hidden"],
  // Down to here. GitHub links none of these; links-resolve reads the first, and a reader the second.
  ["[[todo#open-todo]]", "3: link"],
  [`\`[t](${U})\``, "3: link"],
];
for (const [text, ...subs] of REFUSED) {
  test(`a record may not hold ${JSON.stringify(text)}`, () => {
    assert.deepEqual(inRecord(text), subs.map((sub) => `${NEW}:${sub}`));
    assert.deepEqual(findings({ [NEW]: lines("# New", "", text) }, "\r\n"), subs.map((sub) => `${NEW}:${sub}`));
  });
}

// Every spelling of the name, in a code span, where spec-graph reads no link and the name is found by itself.
for (const name of [
  U,
  "/docs/todo.md?plain=1#open-todo",
  "../Todo.MD#open-todo",
  "../todo.md/#open-todo",
  "../todo.md?a%20b#open-todo",
  "../todo.md\\?plain=1#open-todo",
  "../todo.md?a\u00a0b#open-todo",
  "../%74odo%2Emd#%6Fpen-todo",
  "../t%6fdo.md#open-todo",
  "../todo\\.md\\#open-todo",
  "\\docs\\todo.md#open-todo",
  "../todo.md#user-content-open-todo",
  "../todo.md#todo-list",
  "../todo.md#:~:text=open",
  "../todo.md#todo:~:text=open",
  "../todo.md#.:~:text=open",
  "../todo.md?plain=1#%20:~:text=open",
  "../tod\\%6F.md#open-todo",
  "../todo.md#\\%6Fpen-todo",
  "../todo.md?x=%23todo&y#open-todo",
  "../todo.md?x=%23.#open-todo",
  "https://github.com/login?return_to=%2Fdocs%2Ftodo.md%23open-todo",
  "https:../todo.md#open-todo",
  `${FORGE}/${COMMIT}/docs/todo.md#open-todo and ${U}`,
]) {
  test(`a record may not name ${JSON.stringify(name)}`, () => {
    assert.deepEqual(inRecord(`\`${name}\``), [`${NEW}:3: link`]);
  });
}

test("a link to an open todo from a file that is no record is no finding, however it is written", () => {
  assert.deepEqual(findings({ "docs/rules/a-topic.md": lines("# A", "", "[t][q] <a href='../todo.md#open-todo'>t</a>", "", "[q]: ../todo.md#open-todo"), "README.md": lines("# R", "", "[t](docs/todo.md#open-todo)"), "docs/records/notes.txt": U }), []);
});

test("a link that leads nowhere as the tree stands is left to links-resolve", () => {
  assert.deepEqual(inRecord("[t](../design-review.md#gone) [[gone]] [[todo#OPEN-TODO]]"), []);
});

test("a finding shows the name as it is read, and the whole form of an address at a commit", () => {
  const FORM = "https://github.com/<owner>/<repository>/blob/<40 hex digits>/docs/todo.md#<slug> ";
  const messages = report({ [NEW]: lines("# New", "", `${FORGE}/88af0b7/docs/todo.md#open-todo`, "`../todo.md#:~:text=open`", "[[todo#open-todo]]") }).map((f) => f.message);
  assert.deepEqual(messages.map((m) => m.split(" ")[0]), ["todo.md#open-todo", "todo.md#:~:text", "todo#open-todo"]);
  for (const m of messages) assert.ok(m.includes(FORM), m);
});
