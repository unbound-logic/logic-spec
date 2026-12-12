// Tests of the places rules live (docs/rules/project-records.md): history-rows-closed holds the
// rows of §8–§10 of the design review ledger, whose rules moved to docs/rules/ or which decided no
// rule, to what they were at the move, and instruction-load-within-budget holds what a session loads through CLAUDE.md, its imports
// included, to dev-method's instruction budget.

import assert from "node:assert/strict";
import { readFileSync, existsSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

const root = fileURLToPath(new URL("../", import.meta.url));
const read = (p: string): string => readFileSync(root + p, "utf8").replace(/\r\n/g, "\n");

// ------------------------------------------------------------------------- history-rows-closed

/** What each history row held at the move: the pointer's date, the ISO dates outside the pointer, in order, and its bold spans. */
interface Closed { readonly date: string; readonly dates: readonly string[]; readonly bold: number }

/** Fixed at the move; never read from the rows this test guards. */
const HISTORY: Readonly<Record<string, Closed>> = {
  "mutation-triage-and-sharding": { date: "2026-12-13", dates: ["2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-12-07", "2026-12-08", "2026-12-08"], bold: 9 },
  "milestone-v1-evidence": { date: "2026-12-13", dates: ["2026-11-30", "2026-11-30", "2026-11-30"], bold: 3 },
  "governance-pr-flow": { date: "2026-12-13", dates: ["2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-12-08", "2026-11-29", "2026-11-29"], bold: 6 },
  "governance-release-blockers": { date: "2026-12-13", dates: ["2026-11-30", "2026-11-30"], bold: 3 },
  "governance-release-frontmatter": { date: "2026-12-13", dates: ["2026-12-05", "2026-11-30", "2026-12-06", "2026-12-06", "2026-12-06"], bold: 3 },
  "governance-license": { date: "2026-12-13", dates: ["2026-12-06", "2026-12-06", "2026-12-06"], bold: 3 },
  "governance-formal-fast-path": { date: "2026-12-13", dates: ["2026-12-06"], bold: 3 },
  "governance-zenodo-archiving": { date: "2026-12-13", dates: ["2026-12-07", "2026-12-07"], bold: 3 },
  "governance-dev-method": { date: "2026-12-13", dates: ["2026-12-07", "2026-12-08"], bold: 5 },
  "governance-verify-once": { date: "2026-12-13", dates: ["2026-12-07"], bold: 3 },
  "formal-lean-sealing": { date: "2026-12-13", dates: ["2026-11-29", "2026-12-06", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-30", "2026-11-30", "2026-11-30", "2026-11-30", "2026-11-30", "2026-11-30", "2026-12-05", "2026-12-06", "2026-12-05", "2026-12-06", "2026-12-06", "2026-12-06", "2026-12-06", "2026-12-06"], bold: 5 },
  "audit-lean-theorem-values": { date: "2026-12-13", dates: ["2026-11-30", "2026-12-05", "2026-12-06", "2026-12-06", "2026-11-30", "2026-12-05"], bold: 5 },
};

const SLUG = "[a-z0-9]+(?:-[a-z0-9]+)*";
const LINK = `\\[\`${SLUG}\`\\]\\(rules/${SLUG}\\.md#${SLUG}\\)`;
/** The pointer at the end of a row's status cell, which closes the row. */
const POINTER = new RegExp(`; rules in force since (\\d{4}-\\d{2}-\\d{2}): (?:none|${LINK}(?:, ${LINK})*) \\|$`);

/** A ledger row: its key, after the explicit anchor its key cell opens with, and the row's text. */
function rowsOf(ledger: string): Map<string, string> {
  const rows = new Map<string, string>();
  for (const line of ledger.split("\n")) {
    const m = /^\| (?:<a id="[a-z0-9-]+"><\/a>)?`([a-z0-9-]+)` \| /.exec(line);
    if (m?.[1] !== undefined) rows.set(m[1], line);
  }
  return rows;
}

/** What a row holds, as HISTORY records it, or why it cannot be read so. */
function closedOf(row: string): Closed | string {
  const m = POINTER.exec(row);
  if (m?.[1] === undefined) return "no pointer `; rules in force since YYYY-MM-DD: …` closes its status cell";
  const rest = row.slice(0, m.index);
  if (rest.includes("rules in force since")) return "it holds a second pointer";
  return { date: m[1], dates: rest.match(/\d{4}-\d{2}-\d{2}/g) ?? [], bold: (rest.match(/\*\*/g) ?? []).length / 2 };
}

/** Every way the ledger departs from HISTORY. */
function historyFindings(ledger: string, history: Readonly<Record<string, Closed>>): string[] {
  const out: string[] = [];
  const rows = rowsOf(ledger);
  for (const [key, want] of Object.entries(history)) {
    const row = rows.get(key);
    if (row === undefined) { out.push(`${key}: no such row`); continue; }
    const got = closedOf(row);
    if (typeof got === "string") { out.push(`${key}: ${got}`); continue; }
    if (got.date !== want.date) out.push(`${key}: the pointer is dated ${got.date}, not ${want.date}`);
    if (got.dates.join(" ") !== want.dates.join(" ")) out.push(`${key}: holds the dates ${got.dates.join(", ")}, not ${want.dates.join(", ")}; a row of history takes no new dated amendment`);
    if (got.bold !== want.bold) out.push(`${key}: holds ${got.bold} bold spans, not ${want.bold}; a row of history takes no new lead`);
  }
  for (const [key, row] of rows) if (!(key in history) && row.includes("rules in force since")) out.push(`${key}: carries a pointer but is not a row of history`);
  return out;
}

test("each row of history keeps its pointer, its dates and its bold spans, and no other row carries a pointer", () => {
  assert.deepEqual(historyFindings(read("docs/design-review.md"), HISTORY), []);
});

test("the guard of the rows of history fails on a new amendment, a new lead, a lost pointer and a pointer elsewhere", () => {
  const row = (rest: string, ptr = "; rules in force since 2026-12-15: [`a-b`](rules/t-u.md#a-b)"): string => `| \`k-r\` | **P.** x | y (2026-11-29) | \`done\`${ptr} |`.replace("y (2026-11-29)", rest);
  const want = { "k-r": { date: "2026-12-15", dates: ["2026-11-29"], bold: 1 } };
  assert.deepEqual(historyFindings(row("y (2026-11-29)"), want), []);
  assert.deepEqual(historyFindings(row("y (2026-11-29)").replace("| `k-r`", '| <a id="k-r"></a>`k-r`'), want), []);
  assert.deepEqual(historyFindings(row("y (2026-11-29)", "; rules in force since 2026-12-15: none"), want), []);
  assert.match(historyFindings(row("y (2026-11-29) z (Norman, 2027-01-02)"), want).join(), /dates/);
  assert.match(historyFindings(row("y (2026-11-29) **Amended.** z"), want).join(), /bold spans/);
  assert.match(historyFindings(row("y (2026-11-29)", ""), want).join(), /no pointer/);
  assert.match(historyFindings(row("y (2026-11-29)", "; rules in force since 2026-12-16: none"), want).join(), /dated 2026-12-16/);
  assert.match(historyFindings(`${row("y (2026-11-29)")}\n${row("y").replace("k-r", "o-r")}`, want).join(), /o-r: carries a pointer/);
  assert.match(historyFindings(row("y (2026-11-29)", "; rules in force since 2026-12-15: [`a-b`](elsewhere.md#a-b)"), want).join(), /no pointer/);
});

// --------------------------------------------------------------- instruction-load-within-budget

/** dev-method's instruction budget, in characters. */
const BUDGET = 16384;

/** The files a session loads through CLAUDE.md: it and every file it imports with `@path`, recursively, whatever
 * the file's kind, since Claude Code imports any path: a path ends at the last word character, so a sentence's
 * full stop is no part of it. */
function loaded(readFile: (p: string) => string | undefined, start = "CLAUDE.md"): { files: string[]; missing: string[] } {
  const files: string[] = []; const missing: string[] = [];
  const visit = (p: string): void => {
    if (files.includes(p) || missing.includes(p)) return;
    const text = readFile(p);
    if (text === undefined) { missing.push(p); return; }
    files.push(p);
    const dir = p.includes("/") ? p.slice(0, p.lastIndexOf("/") + 1) : "";
    for (const m of text.replace(/`[^`\n]*`/g, "").matchAll(/(?<![\w`])@((?:\.{1,2}\/)*[\w-]+(?:[./][\w-]+)*)/g)) {
      const target = new URL(m[1] ?? "", `file:///${dir}`).pathname.slice(1);
      visit(target);
    }
  };
  visit(start);
  return { files, missing };
}

/** Characters as instruction-budget counts them: every match of `[\s\S]`, on the text as git holds it. */
const charsOf = (text: string): number => (text.match(/[\s\S]/g) ?? []).length;

test("CLAUDE.md with every file it imports stays within the instruction budget", () => {
  const { files, missing } = loaded((p) => (existsSync(root + p) ? read(p) : undefined));
  assert.deepEqual(missing, [], "every import names a file");
  assert.ok(files.includes("AGENTS.md"), "CLAUDE.md imports AGENTS.md");
  const total = files.reduce((n, p) => n + charsOf(read(p)), 0);
  assert.ok(total <= BUDGET, `${files.join(" + ")} hold ${total} characters, over the budget of ${BUDGET}`);
});

test("the imports are followed from each file's own directory, once each, and a missing one is named", () => {
  const tree: Record<string, string> = { "CLAUDE.md": "@AGENTS.md\n@docs/a.md\n`@not/an-import.md` and mail@example.md", "AGENTS.md": "x, as @notes.txt says.", "docs/a.md": "@b.md @../AGENTS.md @gone.md @tool/config", "docs/b.md": "@a.md", "notes.txt": "y", "docs/tool/config": "z" };
  assert.deepEqual(loaded((p) => tree[p]), { files: ["CLAUDE.md", "AGENTS.md", "notes.txt", "docs/a.md", "docs/b.md", "docs/tool/config"], missing: ["docs/gone.md"] });
  assert.equal(charsOf("ab\n€"), 4);
});
