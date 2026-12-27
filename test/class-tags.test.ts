// Tests of scripts/class-tags.ts, the check of the rules problem-class-tags and decisions-list-premises of
// docs/rules/project-records.md. The real tree has no finding, and the list of the entries written before
// the check is pinned by a literal sha256. Two tests hold problemClasses of dev-method.json to the live
// classes of the register. Every other test writes a small tree to a temporary folder,
// passes the check a small list of its own, and compares the whole sorted list of `path:line: rule/sub`
// it reports, not the messages, so that a test holds where a finding is and which one, and the same on
// Windows and on the Linux runners. The base tree has no finding; each test changes it in one way.

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { classTagFindings, derive, format, WRITTEN_BEFORE, type EntryList } from "../scripts/class-tags.ts";

const REPO = fileURLToPath(new URL("../", import.meta.url));

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

function temporary(prefix: string): string {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), prefix));
  roots.push(root);
  return root;
}

function write(root: string, file: string, text: string): void {
  fs.mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
  fs.writeFileSync(path.join(root, file), text);
}

const sha256 = (text: string): string => createHash("sha256").update(text, "utf8").digest("hex");

const REG = "docs/problem-classes.md";
const TODO = "docs/todo.md";
const LEDGER = "docs/design-review.md";
const OLD = "docs/records/2026-12-01-old.md";
const NEW = "docs/records/2026-12-20-new.md";
const NONE = "docs/records/2026-12-21-none.md";

/** A file's text from its lines, each ended by LF. */
const lines = (...text: string[]): string => `${text.join("\n")}\n`;

/** A tree: files by path relative to the root; a path ending in `/` is a folder, and null leaves the file out. */
type Tree = Readonly<Record<string, string | null>>;

const BASE: Tree = {
  [REG]: lines(
    "# Problem classes",
    "",
    "The register of the fixture.",
    "",
    "## Spec semantics",
    "",
    "### foo-bar",
    "",
    "**Foo bar.**",
    "",
    "- **Member if:** a foo.",
    "- **Covered now:** none.",
    "",
    "## Kernel against spec",
    "",
    "### baz-qux",
    "",
    "**Baz qux.**",
    "",
    "- **Member if:** a baz.",
    "- **Covered now:** review only, by a reader.",
    "",
    "## Evidence and text",
    "",
    "## Process and governance",
    "",
    "## Review questions",
    "",
    "The questions are written elsewhere.",
  ),
  [TODO]: lines(
    "# Todo",
    "",
    "The open items of the fixture.",
    "",
    "## todo-listed",
    "",
    "**A listed todo with no marker.**",
    "",
    "**Next:** 2027-01-01",
    "",
    "Body of the listed todo.",
    "",
    "## todo-marked",
    "",
    "**A todo with a marker.**",
    "",
    "**Next:** 2027-01-01",
    "**Class:** [foo-bar](problem-classes.md#foo-bar)",
    "",
    "Body of the marked todo.",
    "",
    "## todo-none",
    "",
    "**A todo that names no defect.**",
    "",
    "**Next:** 2027-01-01",
    "**Class:** none (not a defect: a plan)",
    "",
    "Body of the last todo.",
  ),
  [LEDGER]: lines(
    "# Ledger",
    "",
    "| Key | Problem | Resolution | Status |",
    "|---|---|---|---|",
    '| <a id="k-one"></a>`k-one` | A problem. **Class:** none (not a defect: x). More of it. | r | done |',
    '| <a id="k-two"></a>`k-two` | A listed problem. | r | open |',
    '| <a id="k-three"></a>`k-three` | **Class:** [foo-bar](problem-classes.md#foo-bar): a problem. | r | open |',
    '| <a id="k-four"></a>`k-four` | A problem. **Class:** [baz-qux](problem-classes.md#baz-qux) | r | open |',
  ),
  [OLD]: lines("# An old decision", "", "**Decided:** 2026-12-01.", "", "The decision."),
  [NEW]: lines(
    "# A new decision",
    "",
    "**Decided:** 2026-12-20.",
    "",
    "## Premises",
    "",
    "Each premise was checked when the decision was made.",
    "",
    "- The tree holds x: `npm test`.",
    "- The ledger holds y: checked by reading it.",
    "- The register holds z: checked against its preamble.",
    "",
    "## Decision",
    "",
    "The decision.",
  ),
  [NONE]: lines(
    "# A decision with no premise",
    "",
    "## Premises",
    "",
    "This record rests on no factual premise.",
    "",
    "## Decision",
    "",
    "The decision.",
  ),
};

const LIST: EntryList = {
  todos: [["todo-listed", sha256("**A listed todo with no marker.**")]],
  rows: ["k-two"],
  records: ["2026-12-01-old.md"],
};

/** The base tree's `file` with each `[from, to]` applied in turn; each `from` must occur exactly once. */
function edit(file: string, ...pairs: (readonly [string, string])[]): Tree {
  let text = BASE[file] ?? "";
  for (const [from, to] of pairs) {
    assert.equal(text.split(from).length, 2, `"${from}" occurs once in ${file}`);
    text = text.replace(from, () => to);
  }
  return { [file]: text };
}

/** The findings of the check on the base tree changed by `changes`, as `path:line: rule/sub`, in the check's order. */
function findings(changes: Tree = {}, list: EntryList = LIST): string[] {
  const root = temporary("class-tags-");
  for (const [file, text] of Object.entries({ ...BASE, ...changes })) {
    if (text === null) continue;
    if (file.endsWith("/")) fs.mkdirSync(path.join(root, file), { recursive: true });
    else write(root, file, text);
  }
  return classTagFindings(root, list).map((finding) => `${finding.path}:${finding.line}: ${finding.rule}/${finding.sub}`);
}

/** The expected finding `rule/sub` at the `nth` line of `file` that holds `needle`, in the base tree changed by `changes`. */
function at(changes: Tree, file: string, needle: string, finding: string, nth = 1): string {
  const text = { ...BASE, ...changes }[file] ?? "";
  let seen = 0;
  const index = text.split(/\r?\n/).findIndex((line) => line.includes(needle) && ++seen === nth);
  assert.ok(index >= 0, `"${needle}" is line ${nth} of ${file}`);
  return `${file}:${index + 1}: ${finding}`;
}

const T = "problem-class-tags/";
const P = "decisions-list-premises/";

// The real tree and the list.

test("the real tree has no finding", () => {
  assert.deepEqual(classTagFindings(REPO).map(format), []);
});

test("the list of the entries written before the check is pinned by a literal sha256", () => {
  assert.equal(sha256(JSON.stringify(WRITTEN_BEFORE)), "cc7bf8aaa70e6a94e4497f3c91d7630e5942e574c63c3decc6edeebf4b32c7fa");
  assert.deepEqual([WRITTEN_BEFORE.todos.length, WRITTEN_BEFORE.rows.length, WRITTEN_BEFORE.records.length], [30, 89, 9]);
});

// The classes as dev-method.json names them.

/**
 * The live classes of a register that classTagFindings accepts, sorted: its level-3 headings are its
 * classes and nothing else, and a class is live unless its section says what it was split into.
 */
function liveClasses(register: string): string[] {
  return register
    .split(/^### /m)
    .slice(1)
    .filter((section) => !/^- \*\*Split into:\*\* /m.test(section))
    .map((section) => section.split(/\r?\n/, 1)[0] ?? "")
    .sort();
}

/** problem-class-tags: problemClasses of dev-method.json names each live class of the register once, and nothing else. */
function holdProblemClasses(config: string, register: string): void {
  const { problemClasses } = JSON.parse(config) as { problemClasses?: { name: string }[] };
  assert.deepEqual((problemClasses ?? []).map(({ name }) => name).sort(), liveClasses(register), `dev-method.json: problemClasses must name each live class of ${REG} once, and nothing else`);
}

test("dev-method.json names the shared class of each live class of the register, and of nothing else", () => {
  const register = fs.readFileSync(path.join(REPO, REG), "utf8");
  assert.ok(liveClasses(register).length > 0, "the register has a live class");
  holdProblemClasses(fs.readFileSync(path.join(REPO, "dev-method.json"), "utf8"), register);
});

test("the comparison of problemClasses fails on a class that is missing, unknown, named twice or split", () => {
  const register = "# Problem classes\n\n## Spec semantics\n\n### foo-bar\n\n**Foo.**\n\n### old-one\n\n**Old.**\n\n- **Split into:** [foo-bar](#foo-bar).\n\n## Evidence and text\n\n### baz-qux\n\n**Baz.**\n";
  const config = (...names: string[]): string => JSON.stringify({ problemClasses: names.map((name) => ({ name, shared: "none" })) });
  holdProblemClasses(config("foo-bar", "baz-qux"), register);
  holdProblemClasses(config("baz-qux", "foo-bar"), register.replaceAll("\n", "\r\n"));
  for (const wrong of [config("foo-bar"), config("foo-bar", "baz-qux", "not-there"), config("foo-bar", "baz-qux", "baz-qux"), config("foo-bar", "baz-qux", "old-one"), "{}"]) {
    assert.throws(() => holdProblemClasses(wrong, register), /problemClasses must name each live class/, wrong);
  }
});

// The base tree.

test("the base tree has no finding", () => {
  assert.deepEqual(findings(), []);
});

test("the base tree written with CRLF line endings has no finding", () => {
  const crlf = Object.fromEntries(Object.entries(BASE).map(([file, text]) => [file, text?.replace(/\n/g, "\r\n") ?? null]));
  assert.deepEqual(findings(crlf), []);
});

for (const [file, sub] of [
  [REG, `${T}register-form`],
  [TODO, `${T}todo-form`],
  [LEDGER, `${T}ledger-form`],
  [NEW, `${P}record-form`],
] as const) {
  test(`a byte order mark at the start of ${file} is a ${sub.split("/")[1]} at its line 1`, () => {
    assert.deepEqual(findings({ [file]: `\uFEFF${BASE[file] ?? ""}` }), [`${file}:1: ${sub}`]);
  });
}

test("derive returns the entries that carry no marker or no Premises section", () => {
  const root = temporary("class-tags-");
  for (const [file, text] of Object.entries(BASE)) if (text !== null) write(root, file, text);
  assert.deepEqual(derive(root), {
    todos: [["todo-listed", sha256("**A listed todo with no marker.**")]],
    rows: ["k-two"],
    records: ["2026-12-01-old.md"],
  });
});

test("findings are sorted by path, so a ledger row comes before a todo though the todos are read first", () => {
  const changes = {
    ...edit(TODO, ["Body of the last todo.", "Body of the last todo.\n\n## todo-new\n\n**A new todo.**\n\n**Next:** 2027-01-01"]),
    ...edit(LEDGER, ["**Class:** [baz-qux](problem-classes.md#baz-qux) |", "|"]),
  };
  assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-four", `${T}row-class-missing`), at(changes, TODO, "## todo-new", `${T}todo-class-missing`)]);
});

// The register.

const CLASS_BODY = "**A class.**\n\n- **Member if:** z.\n- **Covered now:** none.";

test("a class under Review questions is no class: its heading is a register-form and a link to it a class-unknown", () => {
  const changes = {
    ...edit(REG, ["The questions are written elsewhere.", `The questions are written elsewhere.\n\n### other-class\n\n${CLASS_BODY}`]),
    ...edit(TODO, ["**Class:** [foo-bar](problem-classes.md#foo-bar)", "**Class:** [other-class](problem-classes.md#other-class)"]),
  };
  assert.deepEqual(findings(changes), [at(changes, REG, "### other-class", `${T}register-form`), at(changes, TODO, "#other-class", `${T}class-unknown`)]);
});

for (const heading of ["## Other things", "# Appendix"]) {
  test(`a heading ${heading} the check does not name is a register-form, and a class under it is no class`, () => {
    const changes = {
      ...edit(REG, ["## Process and governance", `${heading}\n\n### other-class\n\n${CLASS_BODY}\n\n## Process and governance`]),
      ...edit(TODO, ["**Class:** [foo-bar](problem-classes.md#foo-bar)", "**Class:** [other-class](problem-classes.md#other-class)"]),
    };
    assert.deepEqual(findings(changes), [
      at(changes, REG, heading, `${T}register-form`),
      at(changes, REG, "### other-class", `${T}register-form`),
      at(changes, TODO, "#other-class", `${T}class-unknown`),
    ]);
  });
}

test("a class with no Covered now line is a class-form", () => {
  const changes = edit(REG, ["- **Covered now:** none.", "- **Coverage:** none."]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### foo-bar", `${T}class-form`)]);
});

test("a coverage outside the register's words is a class-form", () => {
  const changes = edit(REG, ["- **Covered now:** none.", "- **Covered now:** partly."]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### foo-bar", `${T}class-form`)]);
});

test("a coverage word run into another word is a class-form", () => {
  const changes = edit(REG, ["- **Covered now:** none.", "- **Covered now:** none-ish."]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### foo-bar", `${T}class-form`)]);
});

test("a class with two definitions is a class-form", () => {
  const changes = edit(REG, ["**Foo bar.**", "**Foo bar.**\n\n**Another definition.**"]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### foo-bar", `${T}class-form`)]);
});

test("a class with two membership tests is a class-form", () => {
  const changes = edit(REG, ["- **Member if:** a foo.", "- **Member if:** a foo.\n- **Member if:** a bar."]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### foo-bar", `${T}class-form`)]);
});

test("a second class of the same slug is a register-form", () => {
  const changes = edit(REG, ["## Evidence and text", `### foo-bar\n\n${CLASS_BODY}\n\n## Evidence and text`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### foo-bar", `${T}register-form`, 2)]);
});

test("a class whose slug is no slug is a register-form", () => {
  const changes = edit(REG, ["## Evidence and text", `### Foo\n\n${CLASS_BODY}\n\n## Evidence and text`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### Foo", `${T}register-form`)]);
});

test("a second register title is a register-form", () => {
  const changes = edit(REG, ["The questions are written elsewhere.", "The questions are written elsewhere.\n\n# Problem classes"]);
  assert.deepEqual(findings(changes), [at(changes, REG, "# Problem classes", `${T}register-form`, 2)]);
});

for (const anchor of ["problem-classes", "spec-semantics", "kernel-against-spec", "evidence-and-text", "process-and-governance", "review-questions"]) {
  test(`a class whose slug is the anchor ${anchor} of an admitted heading is a register-form`, () => {
    const family = anchor === "spec-semantics" ? "## Evidence and text" : "## Kernel against spec";
    const changes = edit(REG, [family, `### ${anchor}\n\n${CLASS_BODY}\n\n${family}`]);
    assert.deepEqual(findings(changes), [at(changes, REG, `### ${anchor}`, `${T}register-form`)]);
  });
}

const SPLIT_CLASS = "### old-class\n\n**An old class.**\n\n- **Split into:** [foo-bar](#foo-bar) and [baz-qux](#baz-qux).";

test("a split class is no live class: a link to it is a class-unknown", () => {
  const changes = {
    ...edit(REG, ["## Process and governance", `${SPLIT_CLASS}\n\n## Process and governance`]),
    ...edit(TODO, ["**Class:** [foo-bar](problem-classes.md#foo-bar)", "**Class:** [old-class](problem-classes.md#old-class)"]),
  };
  assert.deepEqual(findings(changes), [at(changes, TODO, "#old-class", `${T}class-unknown`)]);
});

test("a split into a slug that is no live class is a class-form", () => {
  const changes = edit(REG, ["## Process and governance", `${SPLIT_CLASS.replace("[baz-qux](#baz-qux)", "[no-such](#no-such)")}\n\n## Process and governance`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### old-class", `${T}class-form`)]);
});

test("a split class that keeps its membership test is a class-form", () => {
  const changes = edit(REG, ["## Process and governance", `${SPLIT_CLASS}\n- **Member if:** z.\n\n## Process and governance`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### old-class", `${T}class-form`)]);
});

test("a split class that keeps its membership test with no space after it is a class-form", () => {
  const changes = edit(REG, ["## Process and governance", `${SPLIT_CLASS}\n- **Member if:**z.\n\n## Process and governance`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### old-class", `${T}class-form`)]);
});

test("a split class that keeps its coverage is a class-form", () => {
  const changes = edit(REG, ["## Process and governance", `${SPLIT_CLASS}\n- **Covered now:** none.\n\n## Process and governance`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### old-class", `${T}class-form`)]);
});

test("a split link whose text is not its anchor is a class-form", () => {
  const changes = edit(REG, ["## Process and governance", `${SPLIT_CLASS.replace("[foo-bar](#foo-bar)", "[a](#foo-bar)")}\n\n## Process and governance`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### old-class", `${T}class-form`)]);
});

test("a later class of a split class's slug is a register-form", () => {
  const changes = edit(REG, ["## Process and governance", `${SPLIT_CLASS}\n\n## Process and governance\n\n### old-class\n\n${CLASS_BODY}`]);
  assert.deepEqual(findings(changes), [at(changes, REG, "### old-class", `${T}register-form`, 2)]);
});

test("a fence in the register is a register-form on each of its lines", () => {
  const changes = edit(REG, ["The questions are written elsewhere.", "The questions are written elsewhere.\n\n```text\n### hidden-class\n```"]);
  assert.deepEqual(findings(changes), [
    at(changes, REG, "```text", `${T}register-form`),
    at(changes, REG, "### hidden-class", `${T}register-form`),
    at(changes, REG, "```", `${T}register-form`, 2),
  ]);
});

test("a comment opener in a code span of the register is a register-form", () => {
  const changes = edit(REG, ["The questions are written elsewhere.", "The questions are written elsewhere, not in `<!--`."]);
  assert.deepEqual(findings(changes), [at(changes, REG, "`<!--`", `${T}register-form`)]);
});

test("a lone CR or a hidden character in a register line is a register-form", () => {
  const changes = edit(REG, ["The questions are written elsewhere.", "The questions are written elsewhere.\r### hidden-class\n\u200B### hidden-class"]);
  assert.deepEqual(findings(changes), [at(changes, REG, "\r### hidden-class", `${T}register-form`), at(changes, REG, "\u200B###", `${T}register-form`)]);
});

test("an HTML line behind a list marker in a class section is a register-form", () => {
  const changes = edit(REG, ["- **Member if:** a foo.", "- **Member if:** a foo.\n- <div>x</div>"]);
  assert.deepEqual(findings(changes), [at(changes, REG, "<div>", `${T}register-form`)]);
});

test("a footnote definition behind a quote marker in a class section is a register-form", () => {
  const changes = edit(REG, ["- **Member if:** a foo.", "- **Member if:** a foo.\n\n> [^n]: ~~~"]);
  assert.deepEqual(findings(changes), [at(changes, REG, "[^n]", `${T}register-form`)]);
});

test("a heading behind a list marker in a class section is a register-form", () => {
  const changes = edit(REG, ["- **Member if:** a foo.", "- **Member if:** a foo.\n- ### fake-class"]);
  assert.deepEqual(findings(changes), [at(changes, REG, "- ### fake-class", `${T}register-form`)]);
});

// The todos.

test("a todo with a second marker in its prose is a todo-class-count at the second", () => {
  const changes = edit(TODO, ["Body of the marked todo.", "Body of the marked todo, whose **Class:** is above."]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "whose **Class:**", `${T}todo-class-count`)]);
});

test("a marker that does not follow the Next line directly is a todo-class-place", () => {
  const changes = edit(TODO, ["2027-01-01\n**Class:** [foo-bar]", "2027-01-01\n\n**Class:** [foo-bar]"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "**Class:** [foo-bar]", `${T}todo-class-place`)]);
});

test("a marker on the line before the Next line is a todo-class-place", () => {
  const changes = edit(TODO, ["**Next:** 2027-01-01\n**Class:** [foo-bar](problem-classes.md#foo-bar)", "**Class:** [foo-bar](problem-classes.md#foo-bar)\n**Next:** 2027-01-01"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "**Class:** [foo-bar]", `${T}todo-class-place`)]);
});

test("a near spelling of the marker on a listed todo is a todo-class-place", () => {
  for (const near of ["**Class**: none (not a defect: x)", "**class:** none (not a defect: x)", "** Class:** none (not a defect: x)"]) {
    const changes = edit(TODO, ["**Next:** 2027-01-01\n\nBody of the listed todo.", `**Next:** 2027-01-01\n${near}\n\nBody of the listed todo.`]);
    assert.deepEqual(findings(changes), [at(changes, TODO, near, `${T}todo-class-place`)], near);
  }
});

test("a listed todo retitled is no longer listed: todo-class-missing", () => {
  const changes = edit(TODO, ["**A listed todo with no marker.**", "**A listed todo, retitled.**"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "## todo-listed", `${T}todo-class-missing`)]);
});

test("a todo heading indented by a space is a todo-form, and the todo above it gets two Next lines", () => {
  const changes = edit(TODO, ["Body of the last todo.", "Body of the last todo.\n\n ## todo-spaced\n\n**Spaced.**\n\n**Next:** 2027-01-01\n**Class:** none (not a defect: x)"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "## todo-none", `${T}todo-form`), at(changes, TODO, " ## todo-spaced", `${T}todo-form`)]);
});

test("a second todo of the same slug is a todo-form", () => {
  const changes = edit(TODO, ["Body of the last todo.", "Body of the last todo.\n\n## todo-marked\n\n**Again.**\n\n**Next:** 2027-01-01\n**Class:** none (not a defect: x)"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "## todo-none", `${T}todo-form`), at(changes, TODO, "## todo-marked", `${T}todo-form`, 2)]);
});

test("a todo whose first line is its Next line has no title: todo-form", () => {
  const changes = edit(TODO, ["Body of the last todo.", "Body of the last todo.\n\n## todo-untitled\n\n**Next:** 2027-01-01\n**Class:** none (not a defect: x)"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "## todo-untitled", `${T}todo-form`)]);
});

test("a todo with no Next line is a todo-form", () => {
  const changes = edit(TODO, ["**Next:** 2027-01-01\n\nBody of the listed todo.", "Body of the listed todo."]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "## todo-listed", `${T}todo-form`)]);
});

test("a heading other than a todo's is a todo-form", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "### Notes\n\nBody of the listed todo."]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "### Notes", `${T}todo-form`)]);
});

test("text after a todo's value is a class-value", () => {
  const changes = edit(TODO, ["(problem-classes.md#foo-bar)", "(problem-classes.md#foo-bar) and more"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "and more", `${T}class-value`)]);
});

test("a link whose text is not its anchor is a class-value", () => {
  const changes = edit(TODO, ["[foo-bar](problem-classes.md#foo-bar)", "[foo-bar](problem-classes.md#baz-qux)"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "#baz-qux", `${T}class-value`)]);
});

test("a link to a slug that is no class is a class-unknown", () => {
  const changes = edit(TODO, ["[foo-bar](problem-classes.md#foo-bar)", "[no-such](problem-classes.md#no-such)"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "#no-such", `${T}class-unknown`)]);
});

for (const [value, why] of [
  ["none (not a defect: )", "an empty reason"],
  ["none (design question)", "a reason not in the form"],
  ["none (not a defect:  a plan )", "spaces around the reason"],
  ["none", "no reason"],
] as const) {
  test(`a value with ${why} is a class-value`, () => {
    const changes = edit(TODO, ["**Class:** none (not a defect: a plan)", `**Class:** ${value}`]);
    assert.deepEqual(findings(changes), [at(changes, TODO, `**Class:** ${value}`, `${T}class-value`)]);
  });
}

test("a fence in todo.md is a todo-form on each of its lines, and the heading it holds is read", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo.\n\n```\n## todo-fenced\n```"]);
  assert.deepEqual(findings(changes), [
    at(changes, TODO, "```", `${T}todo-form`),
    at(changes, TODO, "## todo-fenced", `${T}todo-form`),
    at(changes, TODO, "```", `${T}todo-form`, 2),
  ]);
});

test("a comment opener in a code span of todo.md is a todo-form", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo, not `<!--`."]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "`<!--`", `${T}todo-form`)]);
});

test("a lone CR or a hidden character in a listed todo's body is a todo-form", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo.\r## todo-hidden\n\u200B## todo-hidden"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "\r## todo-hidden", `${T}todo-form`), at(changes, TODO, "\u200B##", `${T}todo-form`)]);
});

test("a fence behind a quote marker in a todo's body is a todo-form", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo.\n\n> ```"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "> ```", `${T}todo-form`)]);
});

test("a footnote definition in a todo's body is a todo-form", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo.\n\n[^1]: <div>x</div>"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "[^1]", `${T}todo-form`)]);
});

test("a setext underline in a todo's body is a todo-form", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo.\n---"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "---", `${T}todo-form`)]);
});

test("a heading behind a quote marker in a todo's body is a todo-form", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo.\n\n> ## todo-fake"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "> ## todo-fake", `${T}todo-form`)]);
});

for (const [name, character] of [
  ["a tab, which HIDDEN alone catches,", "\t"],
  ["U+3164, which IGNORABLE alone catches,", "\u3164"],
] as const) {
  test(`${name} in a listed todo's body is a todo-form`, () => {
    const changes = edit(TODO, ["Body of the listed todo.", `Body of the${character}listed todo.`]);
    assert.deepEqual(findings(changes), [at(changes, TODO, "listed todo.", `${T}todo-form`)]);
  });
}

test("a second todo.md title is a todo-form", () => {
  const changes = edit(TODO, ["Body of the last todo.", "Body of the last todo.\n\n# Todo"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "# Todo", `${T}todo-form`, 2)]);
});

test("a reason of no defect that holds parentheses is a class-value", () => {
  const changes = edit(TODO, ["**Class:** none (not a defect: a plan)", "**Class:** none (not a defect: a (b))"]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "(not a defect: a (b))", `${T}class-value`)]);
});

test("a marker split over a line end in a listed todo's prose is a todo-class-place at the line it starts on", () => {
  const changes = edit(TODO, ["Body of the listed todo.", "Body of the listed todo, **Class\n:** none (not a defect: x)."]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "Body of the listed todo", `${T}todo-class-place`)]);
});

test("a second marker split over a line end in a todo's prose is a todo-class-count at the line it starts on", () => {
  const changes = edit(TODO, ["Body of the marked todo.", "Body of the marked todo, see\nits **class\n:** here."]);
  assert.deepEqual(findings(changes), [at(changes, TODO, "its **class", `${T}todo-class-count`)]);
});

// A line of list markers, each followed by two spaces, has two ways to split each pair of spaces between
// a marker and the blanks after it: a pattern that allows both backtracks through every split, which with
// forty markers runs for hours. Each reader takes such a line, which holds nothing it refuses, at once.
const MARKERS = `*${"  *".repeat(40)}x`;

test("a long run of list markers and spaces is read at once in a todo, the register and a record", () => {
  const changes = edit(TODO, ["Body of the listed todo.", `Body of the listed todo.\n\n${MARKERS}`]);
  Object.assign(changes, edit(REG, ["- **Member if:** a foo.", `- **Member if:** a foo.\n\n${MARKERS}`]));
  Object.assign(changes, edit(NEW, ["The decision.\n", `The decision.\n\n${MARKERS}\n`]));
  assert.deepEqual(findings(changes), []);
});

// The ledger rows.

const LAST_ROW = "(problem-classes.md#baz-qux) | r | open |\n";
const ROW_FIVE = '| <a id="k-five"></a>`k-five` | ';

test("a row with markers in two cells is a row-class-count", () => {
  const changes = edit(LEDGER, [LAST_ROW, `${LAST_ROW}${ROW_FIVE}**Class:** none (not a defect: x). A problem. | **Class:** none (not a defect: y). | open |\n`]);
  assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-five", `${T}row-class-count`)]);
});

for (const [cell, resolution, why] of [
  ["A problem.", "**Class:** none (not a defect: x).", "in the resolution cell"],
  ["x.**Class:** none (not a defect: y).", "r", "after no space"],
  ["A problem. **Class:**none (not a defect: y).", "r", "with no space after it"],
  ["A problem. **class:** none (not a defect: y).", "r", "in a near spelling"],
] as const) {
  test(`a row's marker ${why} is a row-class-place`, () => {
    const changes = edit(LEDGER, [LAST_ROW, `${LAST_ROW}${ROW_FIVE}${cell} | ${resolution} | open |\n`]);
    assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-five", `${T}row-class-place`)]);
  });
}

for (const [value, why] of [
  ["[foo-bar](problem-classes.md#foo-bar), [baz-qux](problem-classes.md#baz-qux). A problem.", "a second class after a comma"],
  ["[foo-bar](problem-classes.md#foo-bar).y", "a full stop with no space after it"],
  ["[foo-bar](problem-classes.md#foo-bar) and a problem.", "a word"],
] as const) {
  test(`a row's value followed by ${why} is a class-value`, () => {
    const changes = edit(LEDGER, [LAST_ROW, `${LAST_ROW}${ROW_FIVE}**Class:** ${value} | r | open |\n`]);
    assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-five", `${T}class-value`)]);
  });
}

test("an unlisted row with no marker is a row-class-missing, whatever its status", () => {
  const changes = edit(LEDGER, [LAST_ROW, `${LAST_ROW}${ROW_FIVE}A problem. | r | done |\n`]);
  assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-five", `${T}row-class-missing`)]);
});

test("a listed row key that is not present is a written-before at line 1 of the ledger", () => {
  const changes = edit(LEDGER, ['| <a id="k-two"></a>`k-two` | A listed problem. | r | open |\n', ""]);
  assert.deepEqual(findings(changes), [`${LEDGER}:1: ${T}written-before`]);
});

test("a row outside register-form's form is a ledger-form", () => {
  const changes = edit(LEDGER, [LAST_ROW, `${LAST_ROW}${ROW_FIVE}**Class:** none (not a defect: x). A problem. | r | open | extra |\n`]);
  assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-five", `${T}ledger-form`)]);
});

test("a lone CR in a ledger line is a ledger-form", () => {
  const changes = edit(LEDGER, [LAST_ROW, `${LAST_ROW}${ROW_FIVE}**Class:** none (not a defect: x). A problem.\r| r | open |\n`]);
  assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-five", `${T}ledger-form`)]);
});

test("a listed row that gains a marker is checked like any other", () => {
  for (const [value, sub] of [
    ["[x](../problem-classes.md#no-such)", "class-value"],
    ["[no-such](problem-classes.md#no-such)", "class-unknown"],
  ] as const) {
    const changes = edit(LEDGER, ["A listed problem.", `A listed problem. **Class:** ${value}.`]);
    assert.deepEqual(findings(changes), [at(changes, LEDGER, "k-two", `${T}${sub}`)], value);
  }
});

// The decision records.

test("an unlisted record with no Premises section is a premises-missing, whatever its date", () => {
  const changes = { "docs/records/2026-12-01-x.md": lines("# A decision", "", "The decision.") };
  assert.deepEqual(findings(changes), [`docs/records/2026-12-01-x.md:1: ${P}premises-missing`]);
});

test("an unlisted record with no Premises section and a comment opener is a premises-missing and a record-form", () => {
  const changes = { "docs/records/2026-12-01-x.md": lines("# A decision", "", "<!-- x -->", "The decision.") };
  assert.deepEqual(findings(changes), [`docs/records/2026-12-01-x.md:1: ${P}premises-missing`, `docs/records/2026-12-01-x.md:3: ${P}record-form`]);
});

test("a listed record that does not exist is a written-before at its line 1", () => {
  const list = { ...LIST, records: [...LIST.records, "2026-12-02-gone.md"] };
  assert.deepEqual(findings({}, list), [`docs/records/2026-12-02-gone.md:1: ${P}written-before`]);
});

test("a listed record dated on or after the rule is a written-before, and is not read further", () => {
  const changes = { "docs/records/2026-12-20-x.md": lines("# A decision", "", "The decision.") };
  const list = { ...LIST, records: [...LIST.records, "2026-12-20-x.md"] };
  assert.deepEqual(findings(changes, list), [`docs/records/2026-12-20-x.md:1: ${P}written-before`]);
});

test("an entry of docs/records that is no record file is a record-name", () => {
  const changes = {
    "docs/records/README.md": lines("# Records"),
    "docs/records/2026-12-20-x.md.bak": lines("# A copy"),
    "docs/records/2026-12-22-folder.md/": "",
  };
  assert.deepEqual(findings(changes), [
    `docs/records/2026-12-20-x.md.bak:1: ${P}record-name`,
    `docs/records/2026-12-22-folder.md:1: ${P}record-name`,
    `docs/records/README.md:1: ${P}record-name`,
  ]);
});

for (const [line, why] of [
  ["<!-- a comment -->", "a comment"],
  ["The decision, not `<!--`.", "a comment opener in a code span"],
  ["<div>", "an HTML block"],
  ["> ```", "a fence behind a quote marker"],
  ["- [^n]: x", "a footnote definition behind a list marker"],
] as const) {
  test(`${why} in a checked record, after its premises, is a record-form`, () => {
    const changes = edit(NEW, ["The decision.\n", `The decision.\n\n${line}\n`]);
    assert.deepEqual(findings(changes), [at(changes, NEW, line, `${P}record-form`)]);
  });
}

test("a lone CR or a hidden character in a listed record is a record-form", () => {
  for (const hidden of ["The decision.\r## Premises", "\u200B## Premises"]) {
    const changes = edit(OLD, ["The decision.\n", `The decision.\n${hidden}\n`]);
    assert.deepEqual(findings(changes), [at(changes, OLD, hidden, `${P}record-form`)], JSON.stringify(hidden));
  }
});

test("a lone CR after the last premise bullet of a checked record is a record-form", () => {
  const changes = edit(NEW, ["checked against its preamble.", "checked against its preamble.\r- The tree holds w."]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "\r- The tree holds w.", `${P}record-form`)]);
});

test("a listed record that has a Premises section is checked like any other", () => {
  const changes = edit(OLD, ["The decision.\n", "The decision.\n\n## Premises\n\n- The tree holds x.\n"]);
  assert.deepEqual(findings(changes), [at(changes, OLD, "- The tree holds x.", `${P}premise-check`)]);
});

for (const bullet of ["- The tree holds x.", "- It was rechecked by nobody.", "- It was checked."] as const) {
  test(`the bullet "${bullet}" names no check: premise-check`, () => {
    const changes = edit(NEW, ["- The ledger holds y: checked by reading it.", bullet]);
    assert.deepEqual(findings(changes), [at(changes, NEW, bullet, `${P}premise-check`)]);
  });
}

test("a line after the bullets that is no bullet is a premises-form", () => {
  const changes = edit(NEW, ["checked against its preamble.", "checked against its preamble.\n\nEach premise holds."]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "Each premise holds.", `${P}premises-form`)]);
});

test("a heading after the bullets is a premises-form, as any line that is no bullet", () => {
  const changes = edit(NEW, ["checked against its preamble.", "checked against its preamble.\n\n### Notes"]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "### Notes", `${P}premises-form`)]);
});

test("a lead line that is no sentence, as a setext underline, is a premises-form", () => {
  const changes = edit(NEW, ["## Premises\n", "## Premises\n\nNotes\n===\n"]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "===", `${P}premises-form`)]);
});

test("a lead line behind a quote marker is a premises-form", () => {
  const changes = edit(NEW, ["## Premises\n", "## Premises\n\n> ### Notes\n"]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "> ### Notes", `${P}premises-form`)]);
});

// The two tests above are refused as lead lines; these two reach the heading test of the bullets.
test("a premise bullet that is a heading behind its list marker is a premises-form", () => {
  const changes = edit(NEW, ["- The tree holds x: `npm test`.", "- ### The tree holds x: `npm test`."]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "- ### The tree", `${P}premises-form`)]);
});

test("a bare list marker that underlines the bullet above it is a premises-form", () => {
  const changes = edit(NEW, ["- The tree holds x: `npm test`.", "- The tree holds x: `npm test`.\n- "]);
  const line = (changes[NEW] ?? "").split(/\r?\n/).indexOf("- ") + 1;
  assert.ok(line > 0);
  assert.deepEqual(findings(changes), [`${NEW}:${line}: ${P}premises-form`]);
});

test("a bare ## line ends the premises section", () => {
  const changes = edit(NEW, ["## Decision", "##"]);
  assert.deepEqual(findings(changes), []);
});

test("a lead line that does not start with a capital letter is a premises-form", () => {
  const changes = edit(NEW, ["Each premise was checked", "each premise was checked"]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "each premise was checked", `${P}premises-form`)]);
});

test("the no-premise sentence with more after it is no bullet and no sentence of its own: premises-form", () => {
  const changes = edit(NONE, ["This record rests on no factual premise.", "This record rests on no factual premise. Mostly."]);
  assert.deepEqual(findings(changes), [at(changes, NONE, "## Premises", `${P}premises-form`)]);
});

test("a premises section with no bullet is a premises-form at its heading", () => {
  const changes = edit(NEW, ["- The tree holds x: `npm test`.\n- The ledger holds y: checked by reading it.\n- The register holds z: checked against its preamble.\n", ""]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "## Premises", `${P}premises-form`)]);
});

test("a second Premises section is a premises-count", () => {
  const changes = edit(NEW, ["## Decision", "## Premises\n\n- The tree holds w: `npm test`.\n\n## Decision"]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "## Premises", `${P}premises-count`, 2)]);
});

test("a second Premises section and a fence are a premises-count and a record-form", () => {
  const changes = edit(NEW, ["## Decision", "## Premises\n\n- The tree holds w: `npm test`.\n\n## Decision"], ["The decision.", "```\nThe decision.\n```"]);
  assert.deepEqual(findings(changes), [at(changes, NEW, "## Premises", `${P}premises-count`, 2), at(changes, NEW, "```", `${P}record-form`)]);
});
