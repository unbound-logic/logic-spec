// The check of class tags and premises: the rules `problem-class-tags` and `decisions-list-premises` of
// docs/rules/project-records.md, held by test/class-tags.test.ts over the tree.
//
// It reads three files and one folder, each whole, and checks each by an allowlist:
// - docs/problem-classes.md: the register of problem classes. Its classes are the `### <slug>` headings
//   under the four family sections; each is live, with one definition, one membership test and one
//   coverage, or split into live classes. Any other heading or construct is refused.
// - docs/todo.md: each `## <slug>` entry has a title, one `**Next:**` line and, unless the list below
//   names it, exactly one `**Class:**` marker, on the line directly after `**Next:**`.
// - docs/design-review.md: each row that register-form's reader returns has, unless the list names it,
//   exactly one `**Class:**` marker in its problem cell. Rows are checked whatever their status.
// - docs/records/: each entry is a record file, and each record the list does not name has one
//   `## Premises` section of the form decisions-list-premises gives.
// A marker counts in any spelling in `**` bold, so a near miss is read, not skipped; a value is a link
// to a live class, `[S](problem-classes.md#S)`, or `none (not a defect: R)`.
//
// Nothing reads git or a diff: "new" is "not in WRITTEN_BEFORE", the entries that carried no marker,
// or no Premises section, when the check was added. The list only shrinks, under the code owner.
//
// Lines split on `\r?\n`, as the working tree has CRLF on the laptop and LF on the runners. A line of the
// register, of docs/todo.md or of a record that still holds a CR, which GitHub reads as a line end, or a
// character a reader may not see, is refused: either could hide an entry or fake one. The ledger is read
// by register-form, which refuses the same in its own lines.
//
// What stays with review: that the class named is the one whose membership test the entry meets, that a
// finding of a review names a class, that a premise list is complete, and that each named check was made.

import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { HIDDEN } from "./check-lines.ts";
import { IGNORABLE, LITERAL, readRegisters, splitRow } from "./register-form.ts";

/**
 * dev-method's slug: lowercase ASCII words joined by single hyphens, at least two of them, starting
 * with a letter, with no later word made only of digits, and 3 to 40 characters in all. Each later
 * word is its digits, then its first letter, then the rest, so a word matches in one way only.
 */
export const SLUG = /^(?=[a-z0-9-]{3,40}$)[a-z][a-z0-9]*(?:-[0-9]*[a-z][a-z0-9]*)+$/;
/** An ATX heading as CommonMark reads it: 0 to 3 spaces, 1 to 6 marks, then a space, a tab or the end. */
export const ATX = /^ {0,3}(#{1,6})(?:[ \t]+(.*?))?[ \t]*$/;
/** A `#` heading behind a block quote marker, a list marker or deeper indent: GitHub renders it too. */
export const NESTED = /^(?: {4,}|\t|[ \t]*>|[ \t]*(?:[-*+]|[0-9]{1,9}[.)])[ \t]+)[ \t>]*(?:(?:[-*+]|[0-9]{1,9}[.)])[ \t]+)?#{1,6}(?:[ \t]|$)/;
/** A setext underline, which makes the line above it a heading. */
export const SETEXT = /^ {0,3}(?:=+|-+)[ \t]*$/;
/** An HTML heading. */
export const HTML = /^[ \t>]*<h[1-6](?:[\s>]|$)/i;

/**
 * A line that, after a run of spaces, `>` and list markers each followed by a space or the end, opens a
 * fence, starts with `<` or opens a footnote definition with `[^`, or that holds `<!--` anywhere, a code
 * span included: each can hide a heading or an entry, or fake one. A marker takes the one blank after
 * it and the first alternative any blanks that follow, so that a line splits into these parts in one
 * way only: a marker that took a run of blanks would leave two ways to split each run, and a line of
 * many markers would backtrack through all of them.
 */
const UNMODELLED = /^(?:[ \t>]|(?:[-*+]|[0-9]{1,9}[.)])(?:[ \t]|$))*(?:```|~~~|<|\[\^)|<!--/;
/** The family sections of the register, where a class may live. A new family is a change of this check. */
const FAMILIES: readonly string[] = ["Spec semantics", "Kernel against spec", "Evidence and text", "Process and governance"];
/** The register's other `## ` section, which holds no class. */
const OTHER_H2: readonly string[] = ["Review questions"];
/**
 * The anchors of the register's admitted headings above its classes. GitHub resolves a link to an
 * anchor to the first heading that has it, so no class takes one as its slug.
 */
const RESERVED: ReadonlySet<string> = new Set([
  "problem-classes",
  "spec-semantics",
  "kernel-against-spec",
  "evidence-and-text",
  "process-and-governance",
  "review-questions",
]);
/** A class's definition: one line in bold. */
const DEFINITION = /^\*\*(?!\s).*\S\*\*$/;
const MEMBER = "- **Member if:** ";
const COVERED = "- **Covered now:**";
/** A class's coverage, in the words the register's preamble gives. */
const COVERAGE = /^- \*\*Covered now:\*\* (?:none|review only|catches some|closes by construction)(?:[ .,;:]|$)/;
const SPLIT = "- **Split into:** ";
/** The marker, in the one spelling the check accepts. */
const MARK = "**Class:**";
/**
 * Any spelling of the marker in `**` bold, in any case, with spaces inside the asterisks and the colon
 * inside or just after them: each counts as a marker, so a near miss on a listed entry is read, not skipped.
 */
const MARK_ANY = /\*\*\s*class\s*(?::\s*\*\*|\*\*\s*:)/gi;
/** What may follow a row's value: the end of the cell, or a full stop or a colon and then a space or the end. */
const ROW_TAIL = /^(?:[.:](?: |$)|$)/;
const NEXT = "**Next:** ";
const PREMISES = "## Premises";
/** The line that ends the premises section: one starting `# ` or `## `, or exactly `#` or `##`. */
const SECTION_END = /^#{1,2}(?: |$)/;
/** The one sentence of a record with no factual premise. */
const NO_PREMISE = "This record rests on no factual premise.";
/** How a premise bullet names its check: `checked by` or `checked against` after no letter, or a colon, a space and a code span. */
const PREMISE_CHECK = /(?<![A-Za-z])checked (?:by|against) |: `[^`]+`/;
const RECORD_NAME = /^\d{4}-\d{2}-\d{2}-[a-z0-9-]+\.md$/;
/** The day decisions-list-premises was adopted: a record named on or after it cannot be listed. */
const PREMISES_ADOPTED = "2026-12-15";

const REGISTER = "docs/problem-classes.md";
const TODOS = "docs/todo.md";
const LEDGER = "docs/design-review.md";
const RECORDS = "docs/records";

const TAGS = "problem-class-tags";
const PREMISE_RULE = "decisions-list-premises";

export interface Finding {
  /** The file, relative to the root, with `/`. */
  readonly path: string;
  /** The line, from 1; line 1 for a finding on a whole file. */
  readonly line: number;
  readonly rule: typeof TAGS | typeof PREMISE_RULE;
  readonly sub: string;
  readonly message: string;
}

/** Entries the check names by identity: todos by slug and the sha256 of their title line, rows by key, records by file name. */
export interface EntryList {
  readonly todos: readonly (readonly [slug: string, title: string])[];
  readonly rows: readonly string[];
  readonly records: readonly string[];
}

/**
 * The entries written before the check that carry no marker, or no Premises section: the todos and rows
 * present with no marker at 8374f09, which adopted the rules, and still present when the check was
 * added, and the records written before 2026-12-15 with no section. The list only waives a missing
 * marker or section; a listed entry that has one is checked like any other. It only shrinks, under the
 * code owner, and test/class-tags.test.ts pins its sha256.
 */
export const WRITTEN_BEFORE = {
  todos: [
    ["case-2a-grounding-steps", "ac29511954feae32892a42fc5a0c937314dd5fb7686183e72bae53857e394ac1"],
    ["certify-spec-graph-bump", "0f27ec1804c9f0da440d8b0f100c49f944cf961f19f232a18378e2c5ea7116bc"],
    ["check-agents-orientation", "ba6eb4083af48b5b255c86d7fb1bd179b2e4bfb82d864d3e0234af1f1a707c6f"],
    ["check-bare-slug-citations", "4ff9ad42c4c95f46d06e86882d8b5cf5fcab3fdb48381ad6028a7d10d3d11123"],
    ["check-commit-titles", "bf033d76b1b3f7e0f039833ccf2842b4c50f2ff974348f0bbbc4bd51b89451f1"],
    ["check-core-unsure-sentences", "062148e117a8704ffd563319829f34bc4c36c1eddfb5012893913eef4c0c898c"],
    ["check-license-field", "33f13e06ee8c999aac9e4f6fe94362bde6ec498429972151b2031d9a3f3ae4f5"],
    ["check-workflow-hardening", "9094d653afaa6a73caf6831868665099c0d72fd343bdd0f903bb8182c1d0e6bc"],
    ["cite-sections-by-heading", "bddf4be0dd17038102228d39ac432847e9df6940898af7e46606ddbfb96dee1c"],
    ["delimiter-row-reasons-open", "6a0bd21c6dfedac92e5f162ea2e7273c57e08d94034a3d645aedde91e6ba3d18"],
    ["evaluate-boundary-system-model", "67b9ead9a570d3e201d620b63ba75a4d8810aabe3043bbb06d2a6b87643a73f4"],
    ["formal-readme-conflict-kind", "feaa97e5a34e6bae6850539c25f4a4183ba78541c91df73d94ae13da9f8650a0"],
    ["git-graft-file-warning-on-windows", "6393d642856123fbbd6ad72d74ea37360b92bb6d17619164234706cf3911c660"],
    ["glossary-conflict-kinds", "855fcb9e5ddbf1b49346349ab9956292972bf11fe6e9622e8a8ccefb376abd64"],
    ["link-text-backtick-rule", "7babeec942e919491adca6911115281fd7fc0c6f9f0575e9c75c3850fecb61d5"],
    ["main-guard-through-link", "337d82c613424af983affc08c4cb5a829b565af8e9036899b128877ca74fc5b8"],
    ["mutation-base-release-tags", "10b078c1816f9736bdcf983acd49cd144bcf848c98726ac5fd5ff140b35c9262"],
    ["pin-main-branch-protection", "5e9219f8efc6d7ee9e22b67a70aea3d647dfacae7612f18fe620e52f0f889c9b"],
    ["prove-mt9-in-lean", "1cbd9cff0e8b496de63481a1058f8729307eb80e8775528ad68d1a1e224ee99d"],
    ["prove-tested-core-claims", "b82e2336bc418548742295562a22782d16fe8714b4efb936aaf417ab280273b1"],
    ["records-link-no-todo-anchor", "f14cd95e387bce89e0d84f1198770bb9e32d764e401dcc324bc17cdd33ba1ef9"],
    ["reduce-lean-build-memory", "0abc428232eb56cb4aece792610a7426f9431fa72a6ba920470e3b04ba17b46f"],
    ["replay-lean-in-checkers", "ecce774e1b25f008a96e20ce936f476bfdf683d22852a175fc582b304901d80b"],
    ["scheduled-fresh-inputs", "54cf88d6b1a2ae72cf59281e61239330e686141c26fe712ba11498a27b0eec09"],
    ["scripts-tests-out-of-mutation", "0733428d9f0b00874bc495e20b38c505aa076147d7a230eb901226db7ef26023"],
    ["shallow-checkout-guard", "508a81d825602679266e481d18c71e3be75075ed1a95c00622a780a59993fee8"],
    ["spec-adequacy-checks", "9b16ffb723ca9102f8ea0ef7a9a52bca0f7f1f48ecadcfae18149b56b9b4da09"],
    ["tags-checked-from-main", "cbf4068513aca813c4a50e293b98b176385649f83ede4887f8940497c2cae270"],
    ["test-gate-spawn-timeouts", "fe093bbb3306490027de660a073db266ceb70591cb2d84c54f9cfb5a26890b9a"],
    ["tighten-forge-data", "a3b96e4dc341c49c4c130c978573df38d6f62d2fd34cd2e2b9f6377fa16d1d9f"],
    ["verify-release-step-pinned", "80f0baf8099ba3fccb40434509ade789c0db8ba8e3dd05f44f60e5bc2d8367bb"],
    ["write-overview", "ed332956580916db8cb60ad6b5041cf4dde5999dddaea8c66f5fe4c6d98dd818"],
  ],
  rows: [
    "audit-admission-throws",
    "audit-alpha-equivalent-items",
    "audit-boundary-mutation-staging",
    "audit-boundary-sync-reads",
    "audit-chosen-derived-erasure",
    "audit-classical-check-completeness",
    "audit-closure-pass-bound",
    "audit-composite-key-collision",
    "audit-constraint-foreign-handles",
    "audit-cover-id-reuse",
    "audit-cover-non-vacuity-drift",
    "audit-declare-monotone-revocation",
    "audit-deduction-freshness-and-congruence",
    "audit-definition-min-level",
    "audit-eager-ambiguous-meet",
    "audit-eigenvariable-reflection",
    "audit-equiv-subst-eigenvariable",
    "audit-evidence-label-integrity",
    "audit-formal-layer-observed-values",
    "audit-free-handle-policy",
    "audit-identifier-reuse",
    "audit-item-key-injectivity",
    "audit-item-key-role-order",
    "audit-lean-anonymous-examples",
    "audit-lean-seams",
    "audit-lean-theorem-values",
    "audit-m1-criterion-decoupling",
    "audit-m1-guard-bypasses",
    "audit-m1-indirect-overblocking",
    "audit-m1-lawful-entailment-overblocking",
    "audit-metatheorem-overclaim",
    "audit-mt2-statement",
    "audit-mt4-selective-survival",
    "audit-mt6-retraction-overclaim",
    "audit-mt7-statement",
    "audit-mt8a-statement",
    "audit-mt8b-statement",
    "audit-mt9b-statement",
    "audit-native-relation-inheritance",
    "audit-oracle-readings-promotion",
    "audit-query-conservativity-cycles",
    "audit-refinement-foreign-handles",
    "audit-reflection-authority-flattening",
    "audit-reflection-first-values",
    "audit-reflection-level-domain",
    "audit-reflection-reduction-strata",
    "audit-spec-kernel-coupling",
    "audit-stale-descriptions",
    "audit-stale-texts-at-v1",
    "audit-status-obstruction-mismatch",
    "audit-terminology-drift",
    "audit-theorem-dependency-gaps",
    "audit-top-boundary-kind",
    "audit-top-boundary-meet",
    "audit-top-domain-quantifiers",
    "audit-undeclared-boundary-queries",
    "audit-undeclared-boundary-references",
    "audit-unexecuted-syntax",
    "audit-universal-existential-import",
    "audit-unregistered-meet-closed-world",
    "audit-unverified-cover-authority",
    "audit-wfs-collision-over-report",
    "formal-derivations-chained",
    "formal-lean-sealing",
    "formal-query-stratification-provisos",
    "governance-dev-method",
    "governance-formal-fast-path",
    "governance-license",
    "governance-pr-flow",
    "governance-release-blockers",
    "governance-release-frontmatter",
    "governance-verify-once",
    "governance-zenodo-archiving",
    "kernel-meet-replacement",
    "layer1-collision-quarantine",
    "layer1-dual-polarity",
    "layer1-scope-factorization",
    "layer2-classical-boundary-recovery",
    "layer3-boundary-composition",
    "layer3-structural-rules-and-cut",
    "layer4-conjunction-disjunction-covers",
    "layer4-implication-and-curry-barrier",
    "layer4-negation-vs-exclusion",
    "layer5-content-and-coreference",
    "milestone-v1-evidence",
    "mutation-triage-and-sharding",
    "org-charter",
    "scope-anchor-unified-core",
    "zetetic-friction-source",
  ],
  records: [
    "2026-12-08-rules-in-topic-documents.md",
    "2026-12-12-settled-and-possible-conflicts.md",
    "2026-12-13-core-summary-wording.md",
    "2026-12-13-dev-method-1-10-0-and-spec-graph-0-29-0.md",
    "2026-12-13-dev-method-1-9-0-and-ledger-anchors.md",
    "2026-12-13-forge-settings-compared.md",
    "2026-12-14-release-gate-on-every-tag.md",
    "2026-12-14-release-gate-on-spec-graph.md",
    "2026-12-14-spec-graph-0-30-0-and-spec-guard-0-37-0.md",
  ],
} as const satisfies EntryList;

/** A finding as the repo's other checks print one: `path:line: rule/sub: message`. */
export function format(finding: Finding): string {
  return `${finding.path}:${finding.line}: ${finding.rule}/${finding.sub}: ${finding.message}`;
}

/** Every finding of the check on the tree at `root`, with `list` as the entries written before it, sorted by path, line, rule, sub and message. */
export function classTagFindings(root: string, list: EntryList = WRITTEN_BEFORE): Finding[] {
  return inspect(root, list).findings;
}

/** The entries of the tree at `root` that carry no marker, or no Premises section, sorted as WRITTEN_BEFORE is. */
export function derive(root: string): { todos: [string, string][]; rows: string[]; records: string[] } {
  return inspect(root, { todos: [], rows: [], records: [] }).derived;
}

const compare = (a: string, b: string): number => (a < b ? -1 : a > b ? 1 : 0);
const sha256 = (text: string): string => createHash("sha256").update(text, "utf8").digest("hex");
const markers = (text: string): number => (text.match(MARK_ANY) ?? []).length;

/**
 * The line numbers at which the markers of `lines` start, read over the lines joined by `\n`, so that a
 * marker split over a line end counts.
 */
function markerLines(lines: readonly (readonly [number, string])[]): number[] {
  const text = lines.map(([, line]) => line).join("\n");
  const found: number[] = [];
  let k = 0;
  let start = 0;
  for (const match of text.matchAll(MARK_ANY)) {
    // Line k starts at offset start; move to the line that holds the match's first character.
    while (k + 1 < lines.length && start + (lines[k]?.[1].length ?? 0) + 1 <= match.index) {
      start += (lines[k]?.[1].length ?? 0) + 1;
      k += 1;
    }
    found.push(lines[k]?.[0] ?? 0);
  }
  return found;
}

/** A line that a heading pattern or the refusals of UNMODELLED catch: what no allowlisted file holds but in its admitted form. */
function unmodelled(line: string): boolean {
  return UNMODELLED.test(line) || SETEXT.test(line) || HTML.test(line) || NESTED.test(line);
}

/** Why a line is refused whatever it holds: a CR left after the split, or a character a reader may not see; null if neither. */
function unseen(line: string): string | null {
  if (line.includes("\r")) return "holds a lone CR, which GitHub reads as a line end";
  const hidden = HIDDEN.exec(line) ?? IGNORABLE.exec(line);
  if (hidden === null) return null;
  const code = hidden[0].codePointAt(0) ?? 0;
  return `the character U+${code.toString(16).toUpperCase().padStart(4, "0")}, which a reader may not see`;
}

/** A file's lines: decoded as UTF-8, fatally and keeping a leading U+FEFF, as register-form reads, and split on `\r?\n`. */
function readLines(root: string, file: string): string[] {
  let text: string;
  try {
    text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(fs.readFileSync(path.join(root, file)));
  } catch (error) {
    if (error instanceof TypeError) throw new Error(`${file} is not valid UTF-8`);
    throw error;
  }
  return text.split(/\r?\n/);
}

/**
 * The slugs `- **Split into:** ` links, `[S](#S)` each, joined by `, `, ` and ` or `, and `, with an optional full
 * stop; null if the line has another form. This is stricter than a line that holds one or more links:
 * prose around the links is refused, which fails closed.
 */
function splitTargets(line: string): string[] | null {
  if (!line.startsWith(SPLIT)) return null;
  let rest = line.slice(SPLIT.length);
  const targets: string[] = [];
  for (;;) {
    const link = /^\[([^\]]*)\]\(#([^)]*)\)/.exec(rest);
    if (link === null || link[1] !== link[2] || !SLUG.test(link[2] ?? "")) return null;
    targets.push(link[2] ?? "");
    rest = rest.slice(link[0].length);
    if (rest === "" || rest === ".") return targets;
    const separator = /^(?:, and |, | and )/.exec(rest);
    if (separator === null) return null;
    rest = rest.slice(separator[0].length);
  }
}

interface Inspection {
  findings: Finding[];
  derived: { todos: [string, string][]; rows: string[]; records: string[] };
}

function inspect(root: string, list: EntryList): Inspection {
  const findings: Finding[] = [];
  const report = (file: string, line: number, rule: Finding["rule"], sub: string, message: string): void => {
    findings.push({ path: file, line, rule, sub, message });
  };
  const derived: Inspection["derived"] = { todos: [], rows: [], records: [] };

  const classes = readRegister(root, report);

  // A marker's value: a link to a live class, or the marker of no defect. Returns the sub of its finding, or null, and the text after it.
  const value = (text: string): [string | null, string] => {
    const link = /^\[([^\]]*)\]\(problem-classes\.md#([^)]*)\)/.exec(text);
    if (link !== null) {
      const slug = link[2] ?? "";
      if (link[1] !== slug || !SLUG.test(slug)) return ["class-value", ""];
      return [classes.has(slug) ? null : "class-unknown", text.slice(link[0].length)];
    }
    const none = /^none \(not a defect: ([^()]*)\)/.exec(text);
    const reason = none?.[1] ?? "";
    if (none !== null && reason.length > 0 && reason === reason.trim()) return [null, text.slice(none[0].length)];
    return ["class-value", ""];
  };

  // The todos.
  {
    const lines = readLines(root, TODOS);
    const heads: { slug: string; index: number }[] = [];
    lines.forEach((line, index) => {
      const n = index + 1;
      const why = unseen(line);
      if (why !== null) report(TODOS, n, TAGS, "todo-form", why);
      if (unmodelled(line)) return report(TODOS, n, TAGS, "todo-form", "unmodelled construct");
      if (!ATX.test(line)) return;
      if (n === 1 && line === "# Todo") return;
      const slug = line.startsWith("## ") ? line.slice(3) : null;
      if (slug !== null && SLUG.test(slug) && !heads.some((h) => h.slug === slug)) return void heads.push({ slug, index });
      report(TODOS, n, TAGS, "todo-form", "heading outside the allowed form");
    });
    heads.forEach((head, k) => {
      const end = heads[k + 1]?.index ?? lines.length;
      const at = head.index + 1;
      const body = lines.slice(head.index + 1, end).map((text, j): [number, string] => [head.index + 2 + j, text]);
      const title = body.find(([, text]) => text.trim() !== "");
      const next = body.filter(([, text]) => text.startsWith(NEXT));
      if (title === undefined || title[1].startsWith("**Next:**") || next.length !== 1) {
        return report(TODOS, at, TAGS, "todo-form", "no title, or not one **Next:** line");
      }
      const marked = markerLines(body);
      const count = marked.length;
      if (count === 0) {
        const entry: [string, string] = [head.slug, sha256(title[1])];
        derived.todos.push(entry);
        if (!list.todos.some(([slug, hash]) => slug === entry[0] && hash === entry[1])) report(TODOS, at, TAGS, "todo-class-missing", head.slug);
        return;
      }
      const n = marked[count > 1 ? 1 : 0] ?? at;
      const text = lines[n - 1] ?? "";
      if (count > 1) return report(TODOS, n, TAGS, "todo-class-count", `${head.slug}: ${count} markers`);
      if (n !== (next[0]?.[0] ?? 0) + 1 || !text.startsWith(`${MARK} `)) return report(TODOS, n, TAGS, "todo-class-place", head.slug);
      const [sub, rest] = value(text.slice(MARK.length + 1));
      if (sub !== null) return report(TODOS, n, TAGS, sub, head.slug);
      if (rest !== "") report(TODOS, n, TAGS, "class-value", `${head.slug}: text after the value`);
    });
  }

  // The ledger rows, read only through register-form.
  {
    const cache = new Map<string, string[]>();
    const relative = (file: string): string => (path.isAbsolute(file) ? path.relative(root, file) : file).split(path.sep).join("/");
    const lineOf = (file: string, line: number): string => {
      let lines = cache.get(file);
      if (lines === undefined) {
        lines = readLines(root, file);
        cache.set(file, lines);
      }
      return lines[line - 1] ?? "";
    };
    const ledger = readRegisters(root, LITERAL);
    for (const warning of ledger.warnings) report(relative(warning.file), warning.line, TAGS, "ledger-form", warning.message);
    for (const key of list.rows) {
      const found = ledger.rows.filter((row) => row.key === key).length;
      if (found !== 1) report(LEDGER, 1, TAGS, "written-before", `${key}: listed, found ${found} times`);
    }
    for (const row of ledger.rows) {
      const file = relative(row.file);
      const raw = lineOf(file, row.line);
      const count = markers(raw);
      if (count === 0) {
        derived.rows.push(row.key);
        if (!list.rows.includes(row.key)) report(file, row.line, TAGS, "row-class-missing", row.key);
        continue;
      }
      if (count > 1) {
        report(file, row.line, TAGS, "row-class-count", row.key);
        continue;
      }
      const cell = splitRow(raw)[1] ?? "";
      const at = cell.indexOf(MARK);
      if (at < 0 || (at > 0 && cell[at - 1] !== " ") || cell[at + MARK.length] !== " ") {
        report(file, row.line, TAGS, "row-class-place", row.key);
        continue;
      }
      const [sub, rest] = value(cell.slice(at + MARK.length + 1));
      if (sub !== null) report(file, row.line, TAGS, sub, row.key);
      else if (!ROW_TAIL.test(rest)) report(file, row.line, TAGS, "class-value", `${row.key}: a marker names one class`);
    }
  }

  // The decision records.
  for (const name of list.records) {
    const file = `${RECORDS}/${name}`;
    if (!(name < PREMISES_ADOPTED)) report(file, 1, PREMISE_RULE, "written-before", `listed, not before ${PREMISES_ADOPTED}`);
    if (!fs.existsSync(path.join(root, RECORDS, name))) report(file, 1, PREMISE_RULE, "written-before", "listed, not found");
  }
  for (const entry of fs.readdirSync(path.join(root, RECORDS), { withFileTypes: true })) {
    const file = `${RECORDS}/${entry.name}`;
    if (!entry.isFile() || !RECORD_NAME.test(entry.name)) {
      report(file, 1, PREMISE_RULE, "record-name", "not a record file name");
      continue;
    }
    const lines = readLines(root, file);
    const hidden = lines.findIndex((line) => unseen(line) !== null);
    if (hidden >= 0) {
      report(file, hidden + 1, PREMISE_RULE, "record-form", unseen(lines[hidden] ?? "") ?? "");
      continue;
    }
    const heads = lines.flatMap((line, index) => (line === PREMISES ? [index] : []));
    const head = heads[0];
    if (head === undefined) derived.records.push(entry.name);
    if (head === undefined && list.records.includes(entry.name)) continue;
    // The three refusals of the record's frame are each reported; the section is read only if none holds.
    const bad = lines.findIndex((line) => UNMODELLED.test(line));
    if (bad >= 0) report(file, bad + 1, PREMISE_RULE, "record-form", "unmodelled construct");
    if (head === undefined) report(file, 1, PREMISE_RULE, "premises-missing", entry.name);
    if (heads.length > 1) report(file, (heads[1] ?? 0) + 1, PREMISE_RULE, "premises-count", entry.name);
    if (bad >= 0 || head === undefined || heads.length > 1) continue;
    let end = lines.findIndex((line, index) => index > head && SECTION_END.test(line));
    if (end < 0) end = lines.length;
    const body = lines
      .slice(head + 1, end)
      .map((text, j): [number, string] => [head + 2 + j, text])
      .filter(([, text]) => text.trim() !== "");
    if (body.length === 1 && body[0]?.[1] === NO_PREMISE) continue;
    let bullets = 0;
    for (const [n, text] of body) {
      if (ATX.test(text) || SETEXT.test(text) || HTML.test(text) || NESTED.test(text)) {
        report(file, n, PREMISE_RULE, "premises-form", "heading in the section");
        continue;
      }
      if (text.startsWith("- ")) {
        bullets += 1;
        if (!PREMISE_CHECK.test(text)) report(file, n, PREMISE_RULE, "premise-check", "names no check");
        continue;
      }
      if (bullets > 0) report(file, n, PREMISE_RULE, "premises-form", "a line after the bullets is no bullet");
      else if (!/^[A-Z]/.test(text)) report(file, n, PREMISE_RULE, "premises-form", "a lead line is no sentence");
    }
    if (bullets === 0) report(file, head + 1, PREMISE_RULE, "premises-form", "no premise bullet");
  }

  findings.sort(
    (a, b) => compare(a.path, b.path) || a.line - b.line || compare(a.rule, b.rule) || compare(a.sub, b.sub) || compare(a.message, b.message),
  );
  derived.todos.sort((a, b) => compare(a[0], b[0]));
  derived.rows.sort(compare);
  derived.records.sort(compare);
  return { findings, derived };
}

/** The register's live classes, reporting each line and class section outside its form. */
function readRegister(root: string, report: (file: string, line: number, rule: Finding["rule"], sub: string, message: string) => void): Set<string> {
  const lines = readLines(root, REGISTER);
  const classes = new Set<string>();
  const splitSlugs = new Set<string>();
  const splits: { slug: string; line: number; targets: string[] }[] = [];
  let family: string | null = null;
  let open: { slug: string; line: number } | null = null;
  // Closes the class section from its heading, at line `open.line`, up to the line before index `end`.
  const close = (end: number): void => {
    if (open === null) return;
    const body = lines.slice(open.line, end);
    const definitions = body.filter((line) => DEFINITION.test(line)).length;
    const members = body.filter((line) => line.startsWith(MEMBER)).length;
    const covered = body.filter((line) => line.startsWith(COVERED)).length;
    const coverage = body.filter((line) => COVERAGE.test(line)).length;
    const split = body.filter((line) => line.startsWith("- **Split into:**"));
    if (split.length === 0) {
      if (definitions !== 1 || members !== 1 || covered !== 1 || coverage !== 1) {
        report(REGISTER, open.line, TAGS, "class-form", `${open.slug}: definition ${definitions}, membership test ${members}, coverage ${coverage}/${covered}`);
      }
    } else {
      const targets = split.length === 1 ? splitTargets(split[0] ?? "") : null;
      const tests = body.filter((line) => line.startsWith(MEMBER.trimEnd())).length;
      if (targets === null || tests !== 0 || covered !== 0) report(REGISTER, open.line, TAGS, "class-form", `${open.slug}: split form`);
      else splits.push({ slug: open.slug, line: open.line, targets });
      classes.delete(open.slug);
      splitSlugs.add(open.slug);
    }
    open = null;
  };
  lines.forEach((line, index) => {
    const n = index + 1;
    const why = unseen(line);
    if (why !== null) report(REGISTER, n, TAGS, "register-form", why);
    if (unmodelled(line)) return report(REGISTER, n, TAGS, "register-form", "unmodelled construct");
    if (!ATX.test(line)) return;
    close(index);
    if (n === 1 && line === "# Problem classes") return;
    if (line.startsWith("## ") && [...FAMILIES, ...OTHER_H2].includes(line.slice(3))) {
      family = line.slice(3);
      return;
    }
    const slug = line.startsWith("### ") ? line.slice(4) : null;
    if (slug !== null && SLUG.test(slug) && !RESERVED.has(slug) && family !== null && FAMILIES.includes(family) && !classes.has(slug) && !splitSlugs.has(slug)) {
      classes.add(slug);
      open = { slug, line: n };
      return;
    }
    report(REGISTER, n, TAGS, "register-form", "heading outside the allowed form");
    // A refused `#` or `##` heading ends the family above it: on GitHub a `###` below it is under it.
    if (!/^ {0,3}###/.test(line)) family = null;
  });
  close(lines.length);
  for (const split of splits) {
    for (const target of split.targets) {
      if (!classes.has(target)) report(REGISTER, split.line, TAGS, "class-form", `${split.slug}: split into ${target}, not a live class`);
    }
  }
  return classes;
}
