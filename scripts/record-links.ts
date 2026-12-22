// The check of the rule `records-outlive-todos` of docs/rules/project-records.md, held by
// test/record-links.test.ts over the tree.
//
// A todo's entry is deleted when its work is done, and a decision record is not edited once merged, so a
// link from a record to an entry breaks. Two readings refuse one (`link`):
//
// - By name, for whoever follows the link on GitHub. A link to an entry of the file has to name the file,
//   and then an anchor. So a line of a record that names `todo.md` and then an anchor is refused wherever
//   it stands, a code span included: which text GitHub makes a link is not asked. A name can be written
//   with escapes, so each line is read as Markdown and then a browser read an address. What a line cannot
//   show, a character reference and the value of an HTML attribute, which may run over lines, is refused
//   (`hidden`).
// - By spec-graph, whose reading decides whether `links-resolve` of dev-method passes: it reads docs/ as
//   it stands and again with docs/todo.md cut down to its title, and a reference of a record that resolves
//   only in the first reading is refused, however it is written.
//
// The one address admitted is that of the file at a commit, whose text never changes. The working tree has
// CRLF on the laptop and LF on the runners: every reading here takes both. Paths are written with `/` on
// every system.

import fs from "node:fs";
import path from "node:path";
import { analyseSources, type Source } from "@spec-family/spec-graph";

const TODO = "docs/todo.md";
const RECORDS = "docs/records/";
const RULE = "records-outlive-todos";

export interface Finding {
  readonly path: string;
  readonly line: number;
  readonly sub: string;
  readonly message: string;
}
export const format = (f: Finding): string => `${f.path}:${f.line}: ${RULE}/${f.sub}: ${f.message}`;

/**
 * The file's name, all that an address may put between it and its anchor, and the anchor, unless it is
 * the title's; or the name and then a text fragment, which needs no anchor. A blank ends the query, since
 * it ends an address but for one in angle brackets, which the rule leaves to review. %23 is no anchor's #
 * but part of the address, or the # of an address within another, so both readings are tried.
 */
const NAMED = /(?<![\w-])todo\.md(?:(?:[?/][^# \t]*?)?(?:#|%23)(?!todo(?![\w:-]))[\w:-]+(?:~:text)?|[?/#].*?:~:)/gi;
/** The one form of name and anchor that an address at a commit admits. */
const EXACT = /^todo\.md(?:\?plain=1)?#[\w:-]+(?:~:text)?$/;
/** What stands before the name in an address of docs/todo.md at a commit. */
const AT_COMMIT = /https:\/\/github\.com\/[\w-]+\/[\w-][\w.-]*\/blob\/[0-9a-f]{40}\/docs\/$/;
/**
 * A line as an address is read: Markdown's escapes first, then the percent signs, all but that of a #, for
 * the reason above, and that of a blank, which ends no address when it is written %20.
 */
const plain = (line: string): string =>
  line.replace(/\\([!-/:-@[-`{-~])/g, "$1").replace(/%(?!2[03])([2-7][0-9a-f])/gi, (_, hex: string) => String.fromCharCode(parseInt(hex, 16)));
/** What can hide a name from its line. GitHub makes a link of two attributes, `href` and an image's `src`. */
const HIDDEN: readonly (readonly [RegExp, string])[] = [
  [/&(?:#\d{1,7}|#x[\da-f]{1,6}|[a-z][a-z\d]*);/gi, "reads as a character reference: write the character, or part the & from the ;"],
  [/(?<![\w.$-])(?:href|src)[\s>]*=(?![=>])/gi, "reads as an HTML attribute that takes an address: write the link in Markdown, or name the attribute without its ="],
];

/**
 * The Markdown files of docs/. The others are left out: a reference to one is left to links-resolve, though
 * one to an entry of a second todo.md outside docs/, written without its .md, would be refused here too.
 */
function readDocs(root: string): Source[] {
  const found: string[] = [];
  const walk = (folder: string): void => {
    for (const entry of fs.readdirSync(path.join(root, folder), { withFileTypes: true })) {
      const at = `${folder}/${entry.name}`;
      if (entry.isDirectory()) walk(at);
      else if (entry.name.endsWith(".md")) found.push(at);
    }
  };
  walk("docs");
  return found.sort().map((at) => ({ path: at, text: fs.readFileSync(path.join(root, at), "utf8") }));
}

/** The findings of the tree at `root`, by path and line. */
export function recordLinkFindings(root: string): Finding[] {
  const findings: Finding[] = [];
  const docs = readDocs(root);
  const records = docs.filter((source) => source.path.startsWith(RECORDS));

  /** A record's line that names or links an entry, once for each line. */
  const named = new Set<string>();
  const link = (file: string, line: number, target: string): void => {
    if (named.has(`${file}:${line}`)) return;
    named.add(`${file}:${line}`);
    findings.push({ path: file, line, sub: "link", message: `${target} breaks when the todo closes: name the todo by its slug in backticks, or link it at a commit of main, https://github.com/<owner>/<repository>/blob/<40 hex digits>/docs/todo.md#<slug> (a code span counts too)` });
  };

  // By name.
  for (const { path: file, text } of records) {
    text.split("\n").forEach((line, i) => {
      const read = plain(line);
      for (const { 0: name, index } of read.matchAll(NAMED)) {
        if (!AT_COMMIT.test(read.slice(0, index)) || !EXACT.test(name)) link(file, i + 1, name);
      }
    });
    for (const [pattern, what] of HIDDEN) {
      for (const { 0: found, index } of text.matchAll(pattern)) {
        findings.push({ path: file, line: text.slice(0, index).split("\n").length, sub: "hidden", message: `${found.replace(/\s+/g, " ")} ${what} (it can hide a link to a todo, and a code span counts too)` });
      }
    }
  }

  // By spec-graph: the records' references that dangle, by the anchors GitHub renders, only once the entries are gone.
  const dangling = (sources: Source[]) =>
    analyseSources(sources, { anchors: "rendered" })
      .corpus.dangling.filter((r) => r.declaredAt.file.startsWith(RECORDS))
      .map(({ declaredAt: { file, span }, target }) => ({ file, line: span.start.line, target, key: `${file}:${span.start.line}:${span.start.column} ${target}` }));
  const already = new Set(dangling(docs).map((r) => r.key));
  for (const r of dangling(docs.map((source) => (source.path === TODO ? { path: TODO, text: "# Todo\n" } : source)))) {
    if (!already.has(r.key)) link(r.file, r.line, r.target);
  }

  return findings.sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : a.line - b.line));
}
