// Tests that the entries of the three registers named by slug are defined only by their slugs: the
// oracle's readings in test/oracle/AMBIGUITIES.md (`reading-…`), the audit reproductions in
// docs/design-review.md (`repro-…`) and the rows of the audit table in spec/metatheory.md
// (`tension-…`). dev-method.json declares where these entries are, as `anchorSources`, which
// dev-method's slugs-resolve check reads as slugs, and the shapes they had while they were
// numbered, as `registers`, which its no-serial-ids check refuses on every line of the tree.
// Neither says which prefix an entry takes or where in its file it stands. This test is the
// allowlist beside them, closed by construction:
// - In AMBIGUITIES.md and design-review.md, every heading GitHub renders is read: an ATX heading
//   indented 0 to 3 spaces, as CommonMark has it; a setext underline; an HTML heading; and a `#`
//   heading inside a block quote, a list or indented code. Only the first kind may stand, and only
//   in the shapes listed for its level: the register's own level holds slugs of the register and
//   nothing else, the levels above it hold the listed section headings, and the levels below it
//   hold nothing. A new section is a new line in the list.
// - Each register has a line that only an entry carries: a reading's bold title with its status, a
//   reproduction's "At commit" line. Any line that looks like one, backticks or not, must be that
//   entry's own line, in the strict form, under the entry's heading, once.
// - In spec/metatheory.md, the audit table is the only table of its section, no heading divides
//   that section, each row's first cell is an explicit anchor and its slug,
//   `<a id="tension-…"></a>` and the same slug in a code span, and no row elsewhere in the file
//   starts with a `tension-` slug, anchored or not.

import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";

const root = new URL("../", import.meta.url);

/**
 * dev-method's slug: lowercase ASCII words joined by single hyphens, at least two of them, starting
 * with a letter, with no later word made only of digits, and 3 to 40 characters in all. Each later
 * word is its digits, then its first letter, then the rest, so a word matches in one way only.
 */
const SLUG = /^(?=[a-z0-9-]{3,40}$)[a-z][a-z0-9]*(?:-[0-9]*[a-z][a-z0-9]*)+$/;

interface Section {
  /** The heading's level, 1 to 6; 0 for the lines above the first heading. */
  level: number;
  /** The heading's text, without its marks. */
  text: string;
  /** The heading's line number, from 1. */
  line: number;
  /** The section's own lines up to the next heading of any level, each with its line number. */
  body: { line: number; text: string }[];
}

interface Parsed {
  sections: Section[];
  /** The lines in fenced code or in the frontmatter, which hold no heading and no entry. */
  skipped: Set<number>;
  /** Headings of a shape no home file may use, each as `line: shape`. */
  foreign: string[];
}

/** An ATX heading as CommonMark reads it: 0 to 3 spaces, 1 to 6 marks, then a space, a tab or the end. */
const ATX = /^ {0,3}(#{1,6})(?:[ \t]+(.*?))?[ \t]*$/;
/** A `#` heading behind a block quote marker, a list marker or deeper indent: GitHub renders it too. */
const NESTED = /^(?: {4,}|\t|[ \t]*>|[ \t]*(?:[-*+]|[0-9]{1,9}[.)])[ \t]+)[ \t>]*(?:(?:[-*+]|[0-9]{1,9}[.)])[ \t]+)?#{1,6}(?:[ \t]|$)/;
/** A setext underline, which makes the line above it a heading. */
const SETEXT = /^ {0,3}(?:=+|-+)[ \t]*$/;
/** An HTML heading. */
const HTML = /^[ \t>]*<h[1-6](?:[\s>]|$)/i;

/**
 * The sections of a Markdown file, one for each ATX heading outside fenced code and the
 * frontmatter. A line in fenced code is part of the section's body and is marked as skipped, so a
 * `#` at the start of a code line is never a heading and never an entry. Every other heading shape
 * is listed as foreign.
 */
function parse(path: string, source: string = read(path)): Parsed {
  const lines = source.split(/\r?\n/);
  const sections: Section[] = [{ level: 0, text: "", line: 0, body: [] }];
  const skipped = new Set<number>();
  const foreign: string[] = [];
  let fence: string | null = null;
  let frontmatter = lines[0] === "---";
  let previous = "";
  lines.forEach((text, index) => {
    const line = index + 1;
    const body = () => sections.at(-1)!.body.push({ line, text });
    if (frontmatter) {
      skipped.add(line);
      if (line > 1 && text === "---") frontmatter = false;
      body();
      return;
    }
    const marker = /^ {0,3}(`{3,}|~{3,})/.exec(text)?.[1];
    if (fence !== null) {
      skipped.add(line);
      if (marker !== undefined && marker[0] === fence[0] && marker.length >= fence.length && text.trim() === marker) fence = null;
      body();
      previous = "";
      return;
    }
    if (marker !== undefined) {
      fence = marker;
      skipped.add(line);
      body();
      previous = "";
      return;
    }
    const heading = ATX.exec(text);
    if (heading) {
      const raw = heading[2] ?? "";
      const closed = /^#+$/.test(raw) ? "" : raw.replace(/[ \t]+#+$/, "");
      sections.push({ level: heading[1]!.length, text: closed, line, body: [] });
    } else {
      if (NESTED.test(text)) foreign.push(`${line}: a heading inside a block quote, a list or indented code`);
      if (HTML.test(text)) foreign.push(`${line}: an HTML heading`);
      if (SETEXT.test(text) && previous.trim() !== "") foreign.push(`${line}: a setext underline, which makes line ${line - 1} a heading`);
      body();
    }
    previous = heading ? "" : text;
  });
  assert.equal(fence, null, `${path}: a fenced code block is never closed`);
  assert.equal(frontmatter, false, `${path}: the frontmatter is never closed`);
  return { sections, skipped, foreign };
}

/** A home file's text. */
function read(path: string): string {
  return fs.readFileSync(new URL(path, root), "utf8");
}

/** The first line of a section's body that is not blank. */
function firstLine(section: Section): { line: number; text: string } | undefined {
  return section.body.find((each) => each.text.trim() !== "");
}

/** Holds a register's slugs: each has its prefix and the slug's form, and none is written twice. */
function holdSlugs(path: string, prefix: string, slugs: { slug: string; line: number }[]): void {
  assert.ok(slugs.length > 0, `${path}: no entry of the register ${prefix}… was found`);
  const seen = new Map<string, number>();
  for (const { slug, line } of slugs) {
    assert.ok(slug.startsWith(prefix) && SLUG.test(slug), `${path}:${line}: "${slug}" is not a slug of the form ${prefix}…`);
    const first = seen.get(slug);
    assert.equal(first, undefined, `${path}:${line}: ${slug} is already defined at line ${first}`);
    seen.set(slug, line);
  }
}

/**
 * Holds every heading of a home file to its allowlist: `allowed(section, parents)` names what a
 * heading may be, given the headings it stands under, nearest first, or returns undefined to refuse
 * it. Foreign heading shapes are refused, and the one level-1 heading is the file's first.
 */
function holdHeadings(path: string, parsed: Parsed, allowed: (section: Section, parents: Section[]) => boolean): void {
  assert.deepEqual(parsed.foreign, [], `${path}: a heading of a shape this file does not allow`);
  const headings = parsed.sections.slice(1);
  assert.ok(headings.length > 0 && headings[0]!.level === 1 && headings.filter((each) => each.level === 1).length === 1, `${path}: the file does not open with its one level-1 heading`);
  const stack: Section[] = [];
  const refused: string[] = [];
  for (const section of headings) {
    while (stack.length > 0 && stack.at(-1)!.level >= section.level) stack.pop();
    if (section.level > 1 && !allowed(section, [...stack].reverse())) refused.push(`${section.line}: ${"#".repeat(section.level)} ${section.text}`);
    stack.push(section);
  }
  assert.deepEqual(refused, [], `${path}: a heading outside this file's list of headings`);
}

/** A line that looks like a reading's title with its status, backticks or not. */
const LOOKS_TITLED = /^[ \t>]*\*\*.+\*\*[ \t]*`?\[[A-Za-z]+\]`?/;
/** A reading's first line, strictly: its title in bold, then its status in brackets, as `[Decided]`. */
const TITLED = /^\*\*.+\*\*[ \t]+`\[[A-Z][a-z]+\]`[ \t]*$/;
/** A line that looks like a reproduction's commit, backticks, period or not. */
const LOOKS_COMMIT = /^[ \t>]*At commit\b/i;
/** A reproduction's commit line, strictly. */
const COMMIT = /^At commit `[0-9a-f]{7,40}`\.[ \t]*$/;

/** The readings of AMBIGUITIES.md, after its headings pass: its level-3 sections. */
function holdReadings(path: string, parsed: Parsed): void {
  const { sections: all, skipped } = parsed;
  holdHeadings(path, parsed, (section, parents) => {
    if (section.level === 2) return /^(?:Universe|Rules|Reporting)$/.test(section.text) || /^Readings of /.test(section.text);
    if (section.level === 3) return parents[0]?.level === 2;
    return false;
  });
  const readings = all.filter((section) => section.level === 3);
  holdSlugs(path, "reading-", readings.map((section) => ({ slug: section.text, line: section.line })));
  const starts = new Set<number>();
  for (const reading of readings) {
    const first = firstLine(reading);
    assert.ok(first !== undefined && TITLED.test(first.text), `${path}:${reading.line}: ${reading.text} is not followed by its title in bold and its status, as **Title.** \`[Decided]\``);
    starts.add(first.line);
  }
  for (const section of all) {
    for (const { line, text } of section.body) {
      if (!skipped.has(line) && LOOKS_TITLED.test(text)) assert.ok(starts.has(line), `${path}:${line}: a line like a reading's title and status stands outside a reading's own first line`);
    }
  }
}

/** The reproductions of design-review.md, after its headings pass: its level-4 sections. */
function holdReproductions(path: string, parsed: Parsed): void {
  const { sections: all, skipped } = parsed;
  holdHeadings(path, parsed, (section, parents) => {
    if (section.level === 2) return /^[0-9]+\. ./.test(section.text) || section.text === "Status & Entry Rules";
    if (section.level === 3) return section.text === "Audit Reproductions" && parents[0]?.level === 2;
    if (section.level === 4) return parents[0]?.level === 3 && parents[0].text === "Audit Reproductions";
    return false;
  });
  assert.equal(all.filter((section) => section.level === 3).length, 1, `${path}: Audit Reproductions is not the one level-3 heading`);
  const reproductions = all.filter((section) => section.level === 4);
  holdSlugs(path, "repro-", reproductions.map((section) => ({ slug: section.text, line: section.line })));
  for (const reproduction of reproductions) {
    const first = firstLine(reproduction);
    assert.ok(first !== undefined && /^\*\*[^*].*\*\*[ \t]*$/.test(first.text), `${path}:${reproduction.line}: ${reproduction.text} is not followed by its title in bold`);
    const lines = reproduction.body.filter(({ line, text }) => !skipped.has(line) && LOOKS_COMMIT.test(text));
    const strict = lines.filter(({ text }) => COMMIT.test(text));
    assert.ok(lines.length === 1 && strict.length === 1, `${path}:${reproduction.line}: ${reproduction.text} gives ${lines.length} "At commit" lines, ${strict.length} of them as \`At commit \\\`sha\\\`.\`, not one`);
  }
  for (const section of all.filter((each) => each.level !== 4)) {
    for (const { line, text } of section.body) {
      if (!skipped.has(line) && LOOKS_COMMIT.test(text)) assert.fail(`${path}:${line}: an "At commit" line stands outside a reproduction's own heading`);
    }
  }
}

/** The audit table of spec/metatheory.md: the rows of its section, which no heading divides. */
function holdTensions(path: string, parsed: Parsed): void {
  const all = parsed.sections;
  const found = all.filter((section) => section.level === 2 && section.text.includes("Open Metatheoretic Tensions"));
  assert.equal(found.length, 1, `${path}: ${found.length} sections are called Open Metatheoretic Tensions, not one`);
  const home = found[0]!;
  const after = all.slice(all.indexOf(home) + 1);
  const next = after.findIndex((section) => section.level <= 2);
  const inside = next < 0 ? after : after.slice(0, next);
  assert.deepEqual(inside.map((section) => `${section.line}: ${section.text}`), [], `${path}: a heading divides the section of the audit table`);
  for (const section of all.filter((each) => each !== home)) {
    for (const { line, text } of section.body) {
      if (!parsed.skipped.has(line)) assert.ok(!TENSION_ROW_START.test(text), `${path}:${line}: a row that starts with a tension- slug stands outside the audit table`);
    }
  }
  const rows = home.body.filter(({ line, text }) => !parsed.skipped.has(line) && /^[ \t>]*\|/.test(text));
  const header = rows[0];
  const delimiter = rows[1];
  assert.ok(header !== undefined && /^\| *ID *\|/.test(header.text), `${path}: the audit table does not start with its ID column`);
  assert.ok(delimiter !== undefined && /^\|(?: *:?-{3,}:? *\|)+ *$/.test(delimiter.text), `${path}:${header.line}: the audit table has no delimiter row under its header`);
  const entries = rows.slice(2).map(({ line, text }) => {
    const cell = /^\| *<a id="([^"|]*)"><\/a>`([^`|]*)` *\|/.exec(text);
    assert.ok(cell, `${path}:${line}: a row of the audit table whose ID cell is not an explicit anchor and its slug in a code span`);
    assert.equal(cell[1], cell[2], `${path}:${line}: a row of the audit table whose anchor's id is not its slug`);
    return { slug: cell[2]!, line };
  });
  holdSlugs(path, "tension-", entries);
}

/**
 * A table row whose first cell starts with a `tension-` slug: bare, in a code span or in bold, or
 * after an explicit anchor, or as an explicit anchor's id.
 */
const TENSION_ROW_START = /^[ \t>]*\|[ \t]*(?:<a\s[^>]*?tension-|(?:<a\s[^>]*>(?:<\/a>)?[ \t]*)?(?:`|\*\*)?tension-)/;

test("each oracle reading is a level-3 heading that is its slug, under a listed section, with its title and status under it", () => {
  holdReadings("test/oracle/AMBIGUITIES.md", parse("test/oracle/AMBIGUITIES.md"));
});

test("each audit reproduction is a level-4 heading that is its slug, under Audit Reproductions, with its title and its commit under it", () => {
  holdReproductions("docs/design-review.md", parse("docs/design-review.md"));
});

test("each row of the audit table of spec/metatheory.md is named by its slug", () => {
  holdTensions("spec/metatheory.md", parse("spec/metatheory.md"));
});

const AMBIGUITIES = "test/oracle/AMBIGUITIES.md";
const LEDGER = "docs/design-review.md";
const METATHEORY = "spec/metatheory.md";

/** A home file's text with `added` lines at its end. */
function appended(path: string, ...added: string[]): string {
  return `${read(path).replace(/\s*$/, "")}\n\n${added.join("\n")}\n`;
}

/** A home file's text with `added` lines before the first line that starts with `before`. */
function inserted(path: string, before: string, ...added: string[]): string {
  const lines = read(path).split(/\r?\n/);
  const at = lines.findIndex((line) => line.startsWith(before));
  assert.ok(at >= 0, `${path}: no line starts with ${before}`);
  lines.splice(at, 0, ...added, "");
  return lines.join("\n");
}

test("an entry written in any shape but its register's own fails, the reviewer's cases among them", () => {
  const cases: readonly [string, (path: string, parsed: Parsed) => void, string, string, RegExp][] = [
    ["a numbered reading at level 2, with its status out of backticks", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "## A45. A new reading", "", "**Foo holds.** [Decided]"), /outside this file's list of headings/],
    ["a reading's title and status with no heading", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "**Foo holds.** [Decided]"), /a line like a reading's title and status/],
    ["a reading at level 3 indented three spaces", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "   ### A45. A new reading", "", "**Foo holds.** `[Decided]`"), /"A45\. A new reading" is not a slug of the form reading-/],
    ["a reading at level 4", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "#### reading-new-case", "", "**Foo holds.** `[Decided]`"), /outside this file's list of headings/],
    ["a reading under a setext underline", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "A45. A new reading", "---"), /a setext underline/],
    ["a reading in a block quote", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "> ### A45. A new reading"), /inside a block quote, a list or indented code/],
    ["a reading in a list", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "- ### A45. A new reading"), /inside a block quote, a list or indented code/],
    ["a reading as an HTML heading", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "<h3>A45. A new reading</h3>"), /an HTML heading/],
    ["a second title inside a reading", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "### reading-new-case", "", "**Foo holds.** `[Decided]`", "", "**Bar holds.** [Decided]"), /a line like a reading's title and status/],
    ["a numbered reproduction at level 3, with its commit out of backticks", holdReproductions, LEDGER, inserted(LEDGER, "## 8.", "### R56: A new reproduction", "", "**Foo.**", "", "At commit 1234567."), /outside this file's list of headings/],
    ["a reproduction at level 4 outside Audit Reproductions", holdReproductions, LEDGER, inserted(LEDGER, "## 9.", "#### repro-new-case", "", "**Foo.**", "", "At commit `1234567`."), /outside this file's list of headings/],
    ["a reproduction at level 4 indented three spaces", holdReproductions, LEDGER, inserted(LEDGER, "## 8.", "   #### R56: A new reproduction", "", "**Foo.**", "", "At commit `1234567`."), /"R56: A new reproduction" is not a slug of the form repro-/],
    ["a reproduction whose commit is out of backticks", holdReproductions, LEDGER, inserted(LEDGER, "## 8.", "#### repro-new-case", "", "**Foo.**", "", "At commit 1234567."), /gives 1 "At commit" lines, 0 of them/],
    ["a reproduction under a setext underline", holdReproductions, LEDGER, inserted(LEDGER, "## 8.", "R56: A new reproduction", "---"), /a setext underline/],
    ["an \"At commit\" line outside a reproduction", holdReproductions, LEDGER, inserted(LEDGER, "## 9.", "At commit 1234567."), /outside a reproduction's own heading/],
    ["a heading that divides the audit table's section", holdTensions, METATHEORY, appended(METATHEORY, "### More tensions", "", '| <a id="tension-new-case"></a>`tension-new-case` | x |'), /a heading divides the section of the audit table/],
    ["a tension row outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "| `tension-new-case` | x |"), /a row that starts with a tension- slug stands outside the audit table/],
    ["an anchored tension row outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", '| <a id="tension-new-case"></a>`tension-new-case` | x |'), /a row that starts with a tension- slug stands outside the audit table/],
    ["a tension anchor outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", '| <a id="tension-new-case"></a> | x |'), /a row that starts with a tension- slug stands outside the audit table/],
    ["a tension row with no explicit anchor", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n| \`tension-new-case\` | x |\n`, /whose ID cell is not an explicit anchor and its slug in a code span/],
    ["a tension row whose anchor names another slug", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n| <a id="tension-other-case"></a>\`tension-new-case\` | x |\n`, /whose anchor's id is not its slug/],
  ];
  for (const [name, hold, path, source, why] of cases) {
    assert.throws(() => hold(path, parse(path, source)), { message: why }, name);
  }
});
