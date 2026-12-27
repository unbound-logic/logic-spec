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
// - In spec/metatheory.md, the section of the audit table holds that table and nothing else, and no
//   heading divides it: the header, the delimiter row and the rows, with no blank line or other
//   text among or after them, so every line GitHub would add to the table as a row, with a leading
//   pipe or not, must be a row in the strict form. Each row's first cell is an explicit anchor and
//   its slug, `<a id="tension-…"></a>` and the same slug in a code span. Nothing else in the file
//   names a tension: an `id` or `name` attribute that holds `tension-`, in any tag, case or
//   quoting, fenced or not, stands only as a row's anchor, and the text `tension-` stands, outside
//   fenced code, only in a row's first cell.
// - In all three files, no heading, no `id` or `name` attribute and no first cell of the audit table
//   holds a character reference, decimal, hexadecimal or named: GitHub decodes one into the name it
//   renders, so `&#116;ension-…` would name a tension that no check reads.

import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";
import { ATX, HTML, NESTED, SETEXT, SLUG } from "../scripts/class-tags.ts";

const root = new URL("../", import.meta.url);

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
  /** Every line of the file, headings, fenced code and frontmatter included; line n is lines[n - 1]. */
  lines: string[];
}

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
  return { sections, skipped, foreign, lines };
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

/**
 * A character reference: `&#` and whatever follows, since HTML decodes a numeric reference even
 * without its semicolon, or a named reference such as `&dash;`.
 */
const CHARACTER_REFERENCE = /&(?:#|[A-Za-z][A-Za-z0-9]*;)/;

/**
 * Holds that no name a home file renders is spelled with a character reference: no heading of any
 * shape, the line above a setext underline included, and no `id` or `name` attribute, fenced or
 * not, holds one.
 */
function holdReferences(path: string, parsed: Parsed): void {
  const refused: string[] = [];
  parsed.lines.forEach((text, index) => {
    const line = index + 1;
    const below = parsed.lines[index + 1];
    const heading = !parsed.skipped.has(line) && (ATX.test(text) || NESTED.test(text) || HTML.test(text) || (text.trim() !== "" && below !== undefined && SETEXT.test(below)));
    const named = [...text.matchAll(ID_ATTRIBUTE)].some((match) => CHARACTER_REFERENCE.test(match[1] ?? match[2] ?? match[3] ?? ""));
    if ((heading && CHARACTER_REFERENCE.test(text)) || named) refused.push(`${line}: ${text.trim()}`);
  });
  assert.deepEqual(refused, [], `${path}: a heading or an id or name attribute that holds a character reference, which GitHub decodes into the name it renders`);
}

/** The readings of AMBIGUITIES.md, after its headings pass: its level-3 sections. */
function holdReadings(path: string, parsed: Parsed): void {
  const { sections: all, skipped } = parsed;
  holdReferences(path, parsed);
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
  holdReferences(path, parsed);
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
  holdReferences(path, parsed);
  const all = parsed.sections;
  const found = all.filter((section) => section.level === 2 && section.text.includes("Open Metatheoretic Tensions"));
  assert.equal(found.length, 1, `${path}: ${found.length} sections are called Open Metatheoretic Tensions, not one`);
  const home = found[0]!;
  const after = all.slice(all.indexOf(home) + 1);
  const next = after.findIndex((section) => section.level <= 2);
  const inside = next < 0 ? after : after.slice(0, next);
  assert.deepEqual(inside.map((section) => `${section.line}: ${section.text}`), [], `${path}: a heading divides the section of the audit table`);
  const body = home.body;
  const first = body.findIndex(({ text }) => text.trim() !== "");
  const last = body.findLastIndex(({ text }) => text.trim() !== "");
  const table = first < 0 ? [] : body.slice(first, last + 1);
  const [header, delimiter] = table;
  assert.ok(header !== undefined && !parsed.skipped.has(header.line) && /^\| *ID *\|/.test(header.text), `${path}: the section of the audit table does not open with the table's ID column`);
  assert.ok(delimiter !== undefined && !parsed.skipped.has(delimiter.line) && /^\|(?: *:?-{3,}:? *\|)+ *$/.test(delimiter.text), `${path}:${header.line}: the audit table has no delimiter row under its header`);
  const entries = table.slice(2).map(({ line, text }) => {
    const cell = parsed.skipped.has(line) ? null : TENSION_ROW.exec(text);
    assert.ok(cell, `${path}:${line}: a line of the audit table's section that is not one of its rows, each an explicit anchor and its slug in a code span in its ID cell, with no blank line or other text among or after them`);
    assert.ok(!CHARACTER_REFERENCE.test(cell[0]), `${path}:${line}: a row of the audit table whose ID cell holds a character reference`);
    assert.equal(cell[1], cell[2], `${path}:${line}: a row of the audit table whose anchor's id is not its slug`);
    return { slug: cell[2]!, line, cell: cell[0].length };
  });
  holdSlugs(path, "tension-", entries);
  const rows = new Map(entries.map((entry) => [entry.line, entry]));
  parsed.lines.forEach((text, index) => {
    const line = index + 1;
    const row = rows.get(line);
    const names = [...text.matchAll(ID_ATTRIBUTE)].map((match) => match[1] ?? match[2] ?? match[3] ?? "").filter((name) => /tension-/i.test(name));
    assert.deepEqual(names, row === undefined ? [] : [row.slug], `${path}:${line}: an id or name that holds tension- and is not the anchor in an audit table row's ID cell`);
    if (!parsed.skipped.has(line)) assert.ok(!/tension-/i.test(row === undefined ? text : text.slice(row.cell)), `${path}:${line}: tension- outside the ID cell of an audit table row, the one place a tension is named; a form that cites one is added to this test first`);
  });
}

/** A row of the audit table, strictly: its first cell an explicit anchor, then the same slug in a code span. */
const TENSION_ROW = /^\| *<a id="([^"|]*)"><\/a>`([^`|]*)` *\|/;

/** An `id` or `name` attribute of any tag, in any case, quoted either way or not at all; its value is group 1, 2 or 3. */
const ID_ATTRIBUTE = /\b(?:id|name)[ \t]*=[ \t]*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))/gi;

test("each oracle reading is a level-3 heading that is its slug, under a listed section, with its title and status under it", () => {
  holdReadings("test/oracle/AMBIGUITIES.md", parse("test/oracle/AMBIGUITIES.md"));
});

test("each audit reproduction is a level-4 heading that is its slug, under Audit Reproductions, with its title and its commit under it", () => {
  holdReproductions("docs/design-review.md", parse("docs/design-review.md"));
});

test("each row of the audit table of spec/metatheory.md is named by its slug", () => {
  holdTensions("spec/metatheory.md", parse("spec/metatheory.md"));
});

/** What dev-method.json must hold for the ledger's rows: their anchor source, and links bound as the forges render them. */
function holdLinkAnchors(config: string): void {
  const parsed = JSON.parse(config) as { anchorSources?: unknown; linkAnchors?: unknown };
  // method-pinned-and-run: links-resolve binds a link's anchor only to what GitHub and Forgejo render.
  assert.equal(parsed.linkAnchors, "rendered", "dev-method.json: linkAnchors must be \"rendered\"");
  // register-entries-take-slugs: the ledger's rows are anchors of the namespace, read by their Key column.
  const sources = Array.isArray(parsed.anchorSources) ? parsed.anchorSources : [];
  const ledger = sources.filter((source: unknown) => {
    const s = source as { files?: unknown; firstColumn?: unknown };
    return Array.isArray(s.files) && s.files.length === 1 && s.files[0] === "docs/design-review.md" && s.firstColumn === "Key";
  });
  assert.equal(ledger.length, 1, "dev-method.json: one anchor source reads the ledger's rows, firstColumn \"Key\" in [\"docs/design-review.md\"]");
}

test("dev-method.json binds links as the forges render them and reads the ledger's rows by their Key column", () => {
  holdLinkAnchors(fs.readFileSync(new URL("dev-method.json", root), "utf8"));
});

test("the check of dev-method.json fails without rendered links or without the ledger's Key source", () => {
  const config = fs.readFileSync(new URL("dev-method.json", root), "utf8");
  const parsed = JSON.parse(config) as { anchorSources: { files: string[]; firstColumn?: string }[]; linkAnchors?: string };
  const without = (change: (c: typeof parsed) => void): string => {
    const copy = JSON.parse(config) as typeof parsed;
    change(copy);
    return JSON.stringify(copy);
  };
  assert.throws(() => holdLinkAnchors(without((c) => delete c.linkAnchors)), /linkAnchors must be "rendered"/);
  assert.throws(() => holdLinkAnchors(without((c) => { c.linkAnchors = "any"; })), /linkAnchors must be "rendered"/);
  assert.throws(() => holdLinkAnchors(without((c) => { c.anchorSources = c.anchorSources.filter((s) => s.firstColumn !== "Key"); })), /one anchor source reads the ledger's rows/);
  assert.throws(() => holdLinkAnchors(without((c) => { for (const s of c.anchorSources) if (s.firstColumn === "Key") s.files = ["docs/other.md"]; })), /one anchor source reads the ledger's rows/);
});

/** The versions of the vendored dev-method that a text names by path, but the one dev-method.json pins; a text that names none is refused. */
function otherVersions(text: string, config: string): string[] {
  const { version } = JSON.parse(config) as { version: string };
  const named = [...text.matchAll(/\.dev-method\/([^/\s]+)\//g)].map((match) => match[1] ?? "");
  assert.ok(named.length > 0, "the text names the vendored copy");
  return named.filter((name) => name !== version);
}

test("the pull request template names the vendored copy of the pinned version, and of no other", () => {
  const template = fs.readFileSync(new URL(".github/pull_request_template.md", root), "utf8");
  // method-pinned-and-run: no check of dev-method reads this file for the version it names.
  assert.deepEqual(otherVersions(template, fs.readFileSync(new URL("dev-method.json", root), "utf8")), []);
  assert.notDeepEqual(otherVersions(template, '{ "version": "0.0.0" }'), [], "a pin moved without the template is seen");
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
    ["prose before the audit table in its section", holdTensions, METATHEORY, inserted(METATHEORY, "| ID |", "Each row is an open tension."), /does not open with the table's ID column/],
    ["a tension row with no explicit anchor", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n| \`tension-new-case\` | x |\n`, /not one of its rows/],
    ["a tension row whose anchor names another slug", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n| <a id="tension-other-case"></a>\`tension-new-case\` | x |\n`, /whose anchor's id is not its slug/],
    ["a row with no leading pipe after the table's last row, which GitHub renders as a row", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n\`tension-new-case\` | x | y | z\n`, /not one of its rows/],
    ["an anchored row with no leading pipe after the table's last row", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n<a id="tension-new-case"></a>\`tension-new-case\` | x | y | z\n`, /not one of its rows/],
    ["an anchored row after a blank line that ends the table", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n\n| <a id="tension-new-case"></a>\`tension-new-case\` | x |\n`, /not one of its rows/],
    ["a tension row outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "| `tension-new-case` | x |"), /tension- outside the ID cell of an audit table row/],
    ["a tension in bold code outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "| **`tension-new-case`** | x |"), /tension- outside the ID cell of an audit table row/],
    ["a tension in italics outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "| *tension-new-case* | x |"), /tension- outside the ID cell of an audit table row/],
    ["a tension as a link's text outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "| [tension-new-case](#x) | x |"), /tension- outside the ID cell of an audit table row/],
    ["an anchored tension row outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", '| <a id="tension-new-case"></a>`tension-new-case` | x |'), /an id or name that holds tension-/],
    ["a tension anchor outside the audit table", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", '| <a id="tension-new-case"></a> | x |'), /an id or name that holds tension-/],
    ["a tension anchor in capitals", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", '| <A ID="tension-new-case"></A>`tension-new-case` | x |'), /an id or name that holds tension-/],
    ["a tension id on a span", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", '| <span id="tension-new-case"></span>`tension-new-case` | x |'), /an id or name that holds tension-/],
    ["a tension anchor in a row's second cell", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", '| foo | <a id="tension-new-case"></a>`tension-new-case` |'), /an id or name that holds tension-/],
    ["a tension anchor in prose", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", 'Text <a id="tension-new-case"></a> more.'), /an id or name that holds tension-/],
    ["a tension name attribute in fenced code", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "```html", "<a name='tension-new-case'></a>", "```"), /an id or name that holds tension-/],
    ["a second tension anchor in another cell of an audit row", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n| <a id="tension-a-case"></a>\`tension-a-case\` | <a id="tension-b-case"></a> | y | z |\n`, /an id or name that holds tension-/],
    ["a tension anchor spelled with a decimal character reference", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", 'Text <a id="&#116;ension-new-case"></a> more.'), /holds a character reference/],
    ["a tension anchor spelled with a decimal reference that has no semicolon", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "Text <a name='&#116ension-new-case'></a> more."), /holds a character reference/],
    ["a tension heading spelled with a hexadecimal character reference", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "### &#x74;ension-new-case"), /holds a character reference/],
    ["a tension heading under a setext underline, spelled with a character reference", holdTensions, METATHEORY, inserted(METATHEORY, "## 6.", "&#116;ension-new-case", "---"), /holds a character reference/],
    ["a row of the audit table whose ID cell holds a named character reference", holdTensions, METATHEORY, `${read(METATHEORY).replace(/\s*$/, "")}\n| <a id="tension-new-case"></a>\`tension&dash;new-case\` | x |\n`, /whose ID cell holds a character reference/],
    ["a section of the readings spelled with a character reference", holdReadings, AMBIGUITIES, appended(AMBIGUITIES, "## Readings of &#114;eading-new-case"), /holds a character reference/],
    ["a reproduction's anchor spelled with a character reference", holdReproductions, LEDGER, inserted(LEDGER, "## 9.", '<a id="&#114;epro-new-case"></a>'), /holds a character reference/],
  ];
  for (const [name, hold, path, source, why] of cases) {
    assert.throws(() => hold(path, parse(path, source)), { message: why }, name);
  }
});
