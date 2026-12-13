// Tests of the places rules live (docs/rules/project-records.md): history-rows-closed holds
// §8–§10 of the design review ledger, whose rows' rules moved to docs/rules/ or which decided no
// rule, row by row and as a whole, to what it was at the move, and instruction-load-within-budget holds what a session loads through CLAUDE.md, its imports
// included, to dev-method's instruction budget.

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, existsSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { test } from "node:test";
import { parseRegister } from "../scripts/release-blockers.ts";

const root = fileURLToPath(new URL("../", import.meta.url));
const read = (p: string): string => readFileSync(root + p, "utf8").replace(/\r\n/g, "\n");

// ------------------------------------------------------------------------- history-rows-closed

/**
 * What each history row held at the move: the pointer's date, the ISO dates outside the pointer, in order, its bold spans,
 * and the sha256 of its whole line as it stood at f20e850, where the move ended, before any anchor.
 */
interface Closed { readonly date: string; readonly dates: readonly string[]; readonly bold: number; readonly sha256: string }

/** Fixed at the move, the sums computed from `git show f20e850:docs/design-review.md`; never read from the rows this test guards. */
const HISTORY: Readonly<Record<string, Closed>> = {
  "mutation-triage-and-sharding": { date: "2026-12-13", dates: ["2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-12-07", "2026-12-08", "2026-12-08"], bold: 9,
    sha256: "e5b1b9dc653c12a60dbd4d1a704188659960d0f8402688e21eb826a62b67047c" },
  "milestone-v1-evidence": { date: "2026-12-13", dates: ["2026-11-30", "2026-11-30", "2026-11-30"], bold: 3,
    sha256: "cce97700aad38f61da7167654420c71fa7eea9ba7911b40d4eb2915369cdfae3" },
  "governance-pr-flow": { date: "2026-12-13", dates: ["2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-12-08", "2026-11-29", "2026-11-29"], bold: 6,
    sha256: "b9d022be5c48d35553c3b1fceed38f15db3f8277d742ec2687a086387e30cf32" },
  "governance-release-blockers": { date: "2026-12-13", dates: ["2026-11-30", "2026-11-30"], bold: 3,
    sha256: "26e7427ac1ff4c48bdf6ea5b67d9d49f226c159c15e1065a64e162b54cd215a2" },
  "governance-release-frontmatter": { date: "2026-12-13", dates: ["2026-12-05", "2026-11-30", "2026-12-06", "2026-12-06", "2026-12-06"], bold: 3,
    sha256: "de058523edc4645733f8a9bd5239a221855786ccfbeee3944bf20bf9b9ecd063" },
  "governance-license": { date: "2026-12-13", dates: ["2026-12-06", "2026-12-06", "2026-12-06"], bold: 3,
    sha256: "ff1cac211be5062e6f0c93ff6a9d32edc2556fab06a85fed1d7261d48f20e74e" },
  "governance-formal-fast-path": { date: "2026-12-13", dates: ["2026-12-06"], bold: 3,
    sha256: "d1d099d7acfa0cb797550e21755186ef3579dc11c3f3763f01b488c5237dfbb3" },
  "governance-zenodo-archiving": { date: "2026-12-13", dates: ["2026-12-07", "2026-12-07"], bold: 3,
    sha256: "9bef140d344c0af93e6c1d4a624e54ca66e1cac8a5624b662ac48b4f74011873" },
  "governance-dev-method": { date: "2026-12-13", dates: ["2026-12-07", "2026-12-08"], bold: 5,
    sha256: "a2d082e08065c2a38781fa4ed9e98d674945e9bf5f490b0a399c51b5152b464b" },
  "governance-verify-once": { date: "2026-12-13", dates: ["2026-12-07"], bold: 3,
    sha256: "0413738859a0f1d423f2431dac787e3180977ce8da53cf0580997528d1e9ffe6" },
  "formal-lean-sealing": { date: "2026-12-13", dates: ["2026-11-29", "2026-12-06", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-29", "2026-11-30", "2026-11-30", "2026-11-30", "2026-11-30", "2026-11-30", "2026-11-30", "2026-12-05", "2026-12-06", "2026-12-05", "2026-12-06", "2026-12-06", "2026-12-06", "2026-12-06", "2026-12-06"], bold: 5,
    sha256: "8514e6a9da3ec63d0639ab5033e2d7e0af9e7ccc113cccf39ed1a140d7afb0e3" },
  "audit-lean-theorem-values": { date: "2026-12-13", dates: ["2026-11-30", "2026-12-05", "2026-12-06", "2026-12-06", "2026-11-30", "2026-12-05"], bold: 5,
    sha256: "59c8e83bd15fdca88d9d922d46edbaefadf1ea25628fcda7bdf6f20f239d95be" },
};

const SLUG = "[a-z0-9]+(?:-[a-z0-9]+)*";
const LINK = `\\[\`${SLUG}\`\\]\\(rules/${SLUG}\\.md#${SLUG}\\)`;
/** The pointer at the end of a row's status cell, which closes the row. */
const POINTER = new RegExp(`; rules in force since (\\d{4}-\\d{2}-\\d{2}): (?:none|${LINK}(?:, ${LINK})*) \\|$`);
/** A row of a Key table in the one form an anchor source reads: `<a id="key"></a>` and the same key in backticks. */
const ANCHORED_ROW = /^\| <a id="([a-z0-9-]+)"><\/a>`([a-z0-9-]+)` \| /;

const sha256 = (text: string): string => createHash("sha256").update(text).digest("hex");

/** The ledger's rows in the anchored form whose anchor is their key, by key; a row in any other form is not read. */
function rowsOf(ledger: string): Map<string, string> {
  const rows = new Map<string, string>();
  for (const line of ledger.split("\n")) {
    const m = ANCHORED_ROW.exec(line);
    if (m?.[1] !== undefined && m[1] === m[2]) rows.set(m[1], line);
  }
  return rows;
}

/** A row's line without the one anchor that opens its key cell, as the row stood at the move. */
function unanchored(key: string, row: string): string {
  return `| ${row.slice(`| <a id="${key}"></a>`.length)}`;
}

/** What a row holds, as HISTORY records it, or why it cannot be read so. */
function closedOf(row: string): Omit<Closed, "sha256"> | string {
  const m = POINTER.exec(row);
  if (m?.[1] === undefined) return "no pointer `; rules in force since YYYY-MM-DD: …` closes its status cell";
  const rest = row.slice(0, m.index);
  if (rest.includes("rules in force since")) return "it holds a second pointer";
  return { date: m[1], dates: rest.match(/\d{4}-\d{2}-\d{2}/g) ?? [], bold: (rest.match(/\*\*/g) ?? []).length / 2 };
}

/**
 * Every way the ledger departs from HISTORY. Default-deny: a history row is read only in the anchored form whose anchor is
 * its key, and the rest of its line must be, byte for byte, its line at the move; any line elsewhere that carries a pointer
 * is a finding, whatever its form.
 */
function historyFindings(ledger: string, history: Readonly<Record<string, Closed>>): string[] {
  const out: string[] = [];
  const rows = rowsOf(ledger);
  const guarded = new Set<string>();
  for (const [key, want] of Object.entries(history)) {
    const row = rows.get(key);
    if (row === undefined) { out.push(`${key}: no such row whose key cell is exactly <a id="${key}"></a> and the key in backticks`); continue; }
    guarded.add(row);
    if (sha256(unanchored(key, row)) !== want.sha256) out.push(`${key}: apart from its anchor, the row differs from its text at the move; a row of history is not amended`);
    const got = closedOf(row);
    if (typeof got === "string") { out.push(`${key}: ${got}`); continue; }
    if (got.date !== want.date) out.push(`${key}: the pointer is dated ${got.date}, not ${want.date}`);
    if (got.dates.join(" ") !== want.dates.join(" ")) out.push(`${key}: holds the dates ${got.dates.join(", ")}, not ${want.dates.join(", ")}; a row of history takes no new dated amendment`);
    if (got.bold !== want.bold) out.push(`${key}: holds ${got.bold} bold spans, not ${want.bold}; a row of history takes no new lead`);
  }
  ledger.split("\n").forEach((line, i) => {
    if (!guarded.has(line) && line.includes("rules in force since")) out.push(`line ${i + 1}: carries a pointer but is not a row of history: ${line.slice(0, 60)}`);
  });
  return out;
}

/** The headings §8–§10 open and close on, each written once, in this order. */
const REGION_HEADINGS = ["## 8. Verification Process", "## 9. Repository Governance", "## 10. Machine-Checked Metatheory"] as const;
/** The sha256 of §8–§10 at f20e850, where the move ended, as `historyRegion` reads it; never read from the file it guards. */
const REGION_SHA256 = "6816bebb66e8deec9e3b1674f7db72a20532c530d703c9030045e72c2060cc41";

/**
 * §8–§10 of the ledger: it starts at the first of `headings`, takes in the others, each written exactly once and in this order,
 * and ends before the first level-2 heading after the last of them (`^## \S`, as GFM reads one at the start of a line), or at
 * the end of the file; with only the anchor `<a id="K"></a>` taken off each row whose key is K; or why it
 * cannot be read so. Lines are split at LF alone, so a lone CR stays in the text the sum covers.
 */
function historyRegion(ledger: string, headings: readonly string[] = REGION_HEADINGS): string | { readonly problem: string } {
  const lines = ledger.split("\n");
  let previous = -1;
  for (const heading of headings) {
    const at = lines.flatMap((line, i) => (line === heading ? [i] : []));
    if (at.length !== 1) return { problem: `the heading "${heading}" is written ${at.length} times, not once` };
    if (at[0]! < previous) return { problem: `the heading "${heading}" is not written after "${headings[headings.indexOf(heading) - 1]}"` };
    previous = at[0]!;
  }
  const first = lines.indexOf(headings[0]!);
  const close = previous;
  let end = lines.length;
  for (let i = close + 1; i < lines.length; i += 1) {
    if (/^## \S/.test(lines[i]!)) { end = i; break; }
  }
  return lines.slice(first, end).map((line) => {
    const m = ANCHORED_ROW.exec(line);
    return m?.[1] !== undefined && m[1] === m[2] ? unanchored(m[1], line) : line;
  }).join("\n");
}

/** Default-deny: any change to §8–§10 but the anchor of a key fails, a line added, removed or moved included. */
function historyRegionFindings(ledger: string, want = REGION_SHA256, headings: readonly string[] = REGION_HEADINGS): string[] {
  const region = historyRegion(ledger, headings);
  if (typeof region !== "string") return [`§8–§10: ${region.problem}`];
  return sha256(region) === want ? [] : ["§8–§10: apart from the anchors of the keys, the region differs from its text at the move; the history is not amended"];
}

test("§8–§10 as a whole is its text at the move, apart from the anchors of the keys", () => {
  assert.deepEqual(historyRegionFindings(read("docs/design-review.md")), []);
});

test("each row of history is a row of a register table as GitHub renders the ledger, not text inside a fence", () => {
  // The sums hold the text of §8–§10, not how it renders: a fence opened above §8 and closed below §10 keeps them. release-blockers
  // reads the ledger as GitHub renders it, so every key of HISTORY must be one of its rows.
  const ledger = read("docs/design-review.md");
  const rowsOf = (text: string): Set<string> => new Set(parseRegister(text, "docs/design-review.md").rows.map((row) => row.key));
  const keys = rowsOf(ledger);
  assert.deepEqual(Object.keys(HISTORY).filter((key) => !keys.has(key)), []);
  const fenced = ledger.replace("\n## 8. Verification Process\n", "\n```\n## 8. Verification Process\n").replace(/\n*$/, "\n\n## 11. Notes\n\n```\n");
  assert.deepEqual(historyRegionFindings(fenced), [], "the fence leaves the text of §8–§10 as it was");
  const hidden = rowsOf(fenced);
  assert.ok(Object.keys(HISTORY).some((key) => !hidden.has(key)), "so this test, and not the sums, refuses it");
});

test("the guard of §8–§10 fails on any line added, removed, moved or changed there, and on a lost or doubled heading", () => {
  const S = "## 8. S";
  const M = "## 9. M";
  const L = "## 10. L";
  const r1 = "| `k-r` | **P.** x | y | `done` |";
  const r2 = "| `k-s` | **Q.** x | y | `done` |";
  const head = "| Key | Problem | Resolution | Status |\n|---|---|---|---|";
  const base = `# Ledger\n\n${S}\n\n${head}\n${r1}\n${r2}\n\n${M}\n\nText.\n\n${L}\n\n${head}\n${r1.replace("k-r", "k-t")}\n`;
  const want = sha256(historyRegion(base, [S, M, L]) as string);
  const findings = (ledger: string): string[] => historyRegionFindings(ledger, want, [S, M, L]);
  const anchored = (line: string): string => line.replace(/^\| `([a-z0-9-]+)`/, '| <a id="$1"></a>`$1`');
  assert.deepEqual(findings(base), []);
  assert.deepEqual(findings(base.split("\n").map(anchored).join("\n")), []);
  // A section added after the region is no part of it.
  assert.deepEqual(findings(`${base}\n## 11. N\n\nNew text.\n`), []);
  const fails = (ledger: string, why: RegExp): void => assert.match(findings(ledger).join(), why);
  const differs = /region differs from its text at the move/;
  fails(base.replace(`${r2}\n`, `${r2}\n**Amended 2027-01-02.** The rule now says Y.\n`), differs);
  fails(base.replace(`${r1}\n`, `\n${head}\n${r1}\n`), differs);
  fails(base.replace("## 9. M", "Note.\n\n## 9. M"), differs);
  fails(base.replace(/\n$/, `\n${r2.replace("k-s", "k-u")}\n`), differs);
  fails(base.replace(`${r2}\n`, ""), differs);
  fails(base.replace(`${r1}\n${r2}`, `${r2}\n${r1}`), differs);
  fails(base.replace("| `k-r`", '| <a id="k-x"></a>`k-r`'), differs);
  fails(base.replace(/\n$/, "\n##x | open |\n"), differs);
  fails(base.replace("Text.", "Te\rxt."), differs);
  fails(base.replace(S, "## 8. Renamed"), /written 0 times, not once/);
  fails(`${S}\n${base}`, /written 2 times, not once/);
  fails(base.replace(M, "## 9. Renamed"), /"## 9\. M" is written 0 times, not once/);
  fails(base.replace(L, "## 10. Renamed"), /"## 10\. L" is written 0 times, not once/);
  fails(base.replace("Text.", `Text.\n\n${M}`), /"## 9\. M" is written 2 times, not once/);
  fails(base.replace(`\n\n${M}\n\nText.`, "").replace(/\n$/, `\n\n${M}\n\nText.\n`), /"## 10\. L" is not written after "## 9\. M"/);
  // On the ledger itself: a line changed in §9, and one in §10, each fails.
  const ledger = read("docs/design-review.md");
  const lines = ledger.split("\n");
  for (const [from, to] of [["## 9. Repository Governance", "## 10. Machine-Checked Metatheory"], ["## 10. Machine-Checked Metatheory", undefined]] as const) {
    const start = lines.indexOf(from);
    const stop = to === undefined ? lines.length : lines.indexOf(to);
    const i = lines.findIndex((line, j) => j > start && j < stop && line.startsWith("| ") && !line.startsWith("| Key"));
    assert.ok(i > start, `${from} holds a row`);
    const changed = [...lines];
    changed[i] = changed[i]!.replace(" | ", " | Amended. ");
    assert.notEqual(changed[i], lines[i]);
    assert.match(historyRegionFindings(changed.join("\n")).join(), differs, from);
  }
});

test("each row of history is its text at the move, apart from the anchor of its key, and no other line carries a pointer", () => {
  assert.deepEqual(historyFindings(read("docs/design-review.md"), HISTORY), []);
});

test("the guard of the rows of history fails on any change but the anchor of the key, and on a pointer elsewhere", () => {
  const row = (rest: string, ptr = "; rules in force since 2026-12-15: [`a-b`](rules/t-u.md#a-b)"): string => `| \`k-r\` | **P.** x | y (2026-11-29) | \`done\`${ptr} |`.replace("y (2026-11-29)", rest);
  const anchored = (line: string): string => line.replace(/^\| `([a-z0-9-]+)`/, '| <a id="$1"></a>`$1`');
  const base = row("y (2026-11-29)");
  const want = { "k-r": { date: "2026-12-15", dates: ["2026-11-29"], bold: 1, sha256: sha256(base) } };
  assert.deepEqual(historyFindings(anchored(base), want), []);
  const none = row("y (2026-11-29)", "; rules in force since 2026-12-15: none");
  assert.deepEqual(historyFindings(anchored(none), { "k-r": { ...want["k-r"], sha256: sha256(none) } }), []);
  // The anchor is the only change allowed: none, one that is not the key, or two are no row of history.
  assert.match(historyFindings(base, want).join(), /k-r: no such row/);
  assert.match(historyFindings(base.replace("| `k-r`", '| <a id="k-q"></a>`k-r`'), want).join(), /k-r: no such row/);
  assert.match(historyFindings(base.replace("| `k-r`", '| <a id="k-r"></a><a id="k-r"></a>`k-r`'), want).join(), /k-r: no such row/);
  assert.match(historyFindings(anchored(base).replace("| <a", "|  <a"), want).join(), /k-r: no such row/);
  // Any other change fails, an undated sentence in plain text included.
  assert.match(historyFindings(anchored(row("y (2026-11-29) A later note.")), want).join(), /differs from its text at the move/);
  assert.match(historyFindings(anchored(row("y (2026-11-29) z (Norman, 2027-01-02)")), want).join(), /dates/);
  assert.match(historyFindings(anchored(row("y (2026-11-29) **Amended.** z")), want).join(), /bold spans/);
  assert.match(historyFindings(anchored(row("y (2026-11-29)", "")), want).join(), /no pointer/);
  assert.match(historyFindings(anchored(row("y (2026-11-29)", "; rules in force since 2026-12-16: none")), want).join(), /dated 2026-12-16/);
  assert.match(historyFindings(anchored(row("y (2026-11-29)", "; rules in force since 2026-12-15: [`a-b`](elsewhere.md#a-b)")), want).join(), /no pointer/);
  // A pointer on any other line, anchored or not, is a finding.
  assert.match(historyFindings(`${anchored(base)}\n${anchored(row("y").replace("k-r", "o-r"))}`, want).join(), /line 2: carries a pointer/);
  assert.match(historyFindings(`${anchored(base)}\n${row("y").replace("k-r", "o-r")}`, want).join(), /line 2: carries a pointer/);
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
