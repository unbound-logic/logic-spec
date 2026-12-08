// The check of every rule's Check line (check-lines-name-checks in docs/rules/project-records.md),
// run by test/check-lines.test.ts.
//
// dev-method 1.8.0's rule-checks accepts any `**Check:**` line with a non-space on it, wherever it
// stands, and its runner reads only the top-level `*.md` files of docs/rules/. This check holds what
// those leave open, default-deny:
// - docs/rules/ holds only regular files named `<slug>.md`, the method's names of topic documents,
//   and a directory or file it cannot read is a finding;
// - a topic document holds only the Markdown a reader sees as the check reads it: text with no
//   control or format character and no carriage return but before a line end, and only these
//   blocks: headings at the start of their line, paragraphs, lists of paragraphs, tables, and
//   fenced code at the start of its line. Anything else is a finding: raw HTML, a block quote, an
//   indented line that continues no list item, a heading in a list, a thematic break or setext
//   underline, and a link reference definition;
// - no `**Check:**`, `**Status:**` or `**Depends on:**` line stands in fenced code or anywhere but its
//   place, and no `## ` line stands in fenced code;
// - each rule is in the template's order: its `## <slug>` heading, its title in bold,
//   `**Status:** active` or `pending`, `**Check:**` on the next line, any `**Depends on:**` lines
//   each on the next, then a blank line and the rule's text;
// - a pending rule links its todo, `../todo.md#<slug>`, which docs/todo.md has, so the todo's trigger
//   is the rule's clock;
// - each Check line is in the closed grammar below, and each check it names exists and is run by CI.
//
// The grammar of a Check line's value; anything else is a finding:
//   Value     := Unchecked | Holder { "; " Holder } [ "; " Unchecked ]
//   Unchecked := "unchecked: " Text                     (Text: what a reviewer looks at)
//   Holder    := Ref [ " (" Note ")" ]                  (Note: no "(", ")" or ";")
//   Ref       := "`npm run <script>`"                                a script of package.json CI runs
//              | "`<path>`"                                          a file CI runs
//              | "job `<id>` of `.github/workflows/<name>.yml`"      a job of a workflow CI runs
//              | "dev-method `<check>`"                              a check of dev-method that runs
//              | "forge `<setting>`"                                 a setting of FORGE below
//
// What CI runs is read from the files alone, never from git, so that the check runs as well in
// Stryker's sandbox, which copies the tree without .git:
// - a workflow of .github/workflows/ runs when its `on:` names pull_request, push or schedule, or
//   when a job of a workflow that runs calls it, `uses: ./.github/workflows/<name>.yml`, and its own
//   `on:` names workflow_call; workflow_dispatch alone runs nothing;
// - each `run:` block of a workflow that runs is read as bash reads it: a command substitution
//   `$(…)` holds commands, and quoted text, a comment, an arithmetic `$((…))` and a redirection's
//   target do not; `npm test` and `npm run <script>` run that script of package.json, with its pre
//   and post scripts, whose commands are read the same way; `node <file>` runs the file, from the
//   step's working-directory, and `node --test <pattern>…` runs each file a pattern names or
//   matches, `*` in its last segment only;
// - after a `cd`, `pushd` or `popd`, a block runs nothing more that this check counts.
// The reading fails closed: an option of node it does not know, a word with an expansion in it, and
// any command but node and npm run nothing it counts, and a form of YAML or bash it does not read is
// a finding on its file, so a check is never counted as run that might not be.

import fs from "node:fs";
import path from "node:path";

/** One entry of a directory, and whether it is a regular file, a directory, or anything else, a link included. */
export interface Entry {
  readonly name: string;
  readonly kind: "file" | "dir" | "other";
}

/**
 * The files the check reads, by paths from the repository's root with `/` between segments. Each
 * method gives undefined for a path that names no such thing, and throws when it cannot read one.
 */
export interface Tree {
  /** A regular file's text. */
  file(p: string): string | undefined;
  /** A directory's entries by name. */
  dir(p: string): readonly Entry[] | undefined;
}

/** A form this check does not read, and the line of its file when it has one. */
export class ReadError extends Error {
  readonly line: number | undefined;
  constructor(why: string, line?: number) {
    super(why);
    this.line = line;
  }
}

/** The tree on disk under root. A link is never followed: it is an entry of kind "other". */
export function fsTree(root: string): Tree {
  const at = (p: string): string => path.join(root, ...p.split("/"));
  // The entry's status, or undefined when nothing is there.
  const status = (p: string): fs.Stats | undefined => {
    try {
      return fs.lstatSync(at(p));
    } catch (e) {
      const code = (e as { code?: unknown }).code;
      if (code === "ENOENT" || code === "ENOTDIR") return undefined;
      throw new ReadError(`cannot be read: ${String(code)}`);
    }
  };
  const read = <T>(f: () => T): T => {
    try {
      return f();
    } catch (e) {
      throw new ReadError(`cannot be read: ${String((e as { code?: unknown }).code)}`);
    }
  };
  return {
    file: (p) => (status(p)?.isFile() === true ? read(() => fs.readFileSync(at(p), "utf8")) : undefined),
    dir: (p) =>
      status(p)?.isDirectory() === true
        ? read(() => fs.readdirSync(at(p), { withFileTypes: true }))
            .map((d): Entry => ({ name: d.name, kind: d.isFile() ? "file" : d.isDirectory() ? "dir" : "other" }))
            .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))
        : undefined,
  };
}

const why = (e: unknown): string => (e instanceof Error ? e.message : String(e));

const located = (file: string, e: unknown): string => (e instanceof ReadError && e.line !== undefined ? `${file}:${e.line}: ${why(e)}` : `${file}: ${why(e)}`);

// ---------------------------------------------------------------------------------------------
// The forge settings a Check line may name. Each was read through the GitHub App on 2026-12-08, by
// the call in shownBy. The App cannot read the Actions policy of the repository or the organization
// (both calls answer 403), so no setting of it is here: a rule it holds says unchecked until the
// maintainer confirms it.

export interface ForgeSetting {
  /** What the setting makes true. */
  readonly says: string;
  /** The read-only call that shows it, and the fields to look at. */
  readonly shownBy: string;
}

const MAIN_RULES = "GET repos/unbound-logic/logic-spec/rules/branches/main";

export const FORGE: ReadonlyMap<string, ForgeSetting> = new Map<string, ForgeSetting>([
  ["main-requires-pull-request", { says: "a change reaches main only through a pull request", shownBy: `${MAIN_RULES}: a rule of type pull_request` }],
  [
    "main-requires-code-owner-review",
    { says: "a pull request that changes a file .github/CODEOWNERS assigns merges only once a code owner approves it", shownBy: `${MAIN_RULES}: pull_request, require_code_owner_review true` },
  ],
  [
    "main-requires-checks",
    {
      says: "a pull request merges only when verify (22), verify (24), mutation gate and formal pass",
      shownBy: `${MAIN_RULES}: required_status_checks, with the contexts verify (22), verify (24), mutation gate and formal`,
    },
  ],
  [
    "main-requires-up-to-date",
    { says: "the required checks pass on the pull request brought up to date with main", shownBy: `${MAIN_RULES}: required_status_checks, strict_required_status_checks_policy true` },
  ],
  ["main-requires-linear-history", { says: "main holds no merge commit", shownBy: `${MAIN_RULES}: a rule of type required_linear_history` }],
  ["main-blocks-force-push", { says: "main is never force-pushed", shownBy: `${MAIN_RULES}: a rule of type non_fast_forward` }],
  ["main-blocks-deletion", { says: "main is never deleted", shownBy: `${MAIN_RULES}: a rule of type deletion` }],
  [
    "merge-method-rebase",
    {
      says: "a pull request merges by rebase only",
      shownBy: `GET repos/unbound-logic/logic-spec: allow_rebase_merge true, allow_squash_merge false, allow_merge_commit false; and ${MAIN_RULES}: pull_request, allowed_merge_methods [rebase]`,
    },
  ],
  [
    "release-tags-restricted",
    {
      says: "a v* tag is created only by a bypass actor of the ruleset release-tags-create, the GitHub App among them",
      shownBy:
        "GET repos/unbound-logic/logic-spec/rulesets/28298545: enforcement active, a rule of type creation on refs/tags/v*, and current_user_can_bypass always when the App reads it; the App cannot read the other bypass actors",
    },
  ],
  [
    "release-tags-immutable",
    {
      says: "a v* tag is never moved or deleted",
      shownBy: "GET repos/unbound-logic/logic-spec/rulesets/28298503: enforcement active, rules of type deletion, non_fast_forward and update on refs/tags/v*",
    },
  ],
]);

// ---------------------------------------------------------------------------------------------
// YAML: the subset the workflows use.

export type Yaml = string | readonly Yaml[] | YamlMap;
export type YamlMap = ReadonlyMap<string, Yaml>;

// The escapes of a double-quoted value that the workflows may use.
const ESCAPES: ReadonlyMap<string, string> = new Map([
  ["\\", "\\"],
  ['"', '"'],
  ["/", "/"],
  ["n", "\n"],
  ["t", "\t"],
]);

const isMap = (y: Yaml | undefined): y is YamlMap => y instanceof Map;
const isList = (y: Yaml | undefined): y is readonly Yaml[] => Array.isArray(y);

/**
 * Reads block mappings and sequences, literal block scalars (`|`, `|-`, `|+`), plain and quoted
 * scalars on one line, flow sequences of scalars, and comments. Anything else, such as a flow
 * mapping, a folded scalar, an anchor, an alias, a tag or a key given twice, throws a ReadError.
 */
export function readYaml(source: string): Yaml {
  const lines = source.split("\n").map((line) => (line.endsWith("\r") ? line.slice(0, -1) : line));
  let at = 0;
  const error = (index: number, why: string): ReadError => new ReadError(why, index + 1);
  const spaces = (line: string): number => line.length - line.replace(/^ +/, "").length;
  const isItem = (text: string): boolean => text === "-" || text.startsWith("- ");
  const KEY = /^([A-Za-z0-9_][A-Za-z0-9_.-]*):(?: +(.*))?$/;

  // The index of the next line that holds a node, past blank lines and comments.
  const next = (): number | undefined => {
    while (at < lines.length) {
      const line = lines[at] ?? "";
      if (/^[ \t]*(?:#.*)?$/.test(line)) {
        at++;
        continue;
      }
      if (/^ *\t/.test(line)) throw error(at, "a tab in indentation");
      return at;
    }
    return undefined;
  };

  const node = (min: number): Yaml => {
    const index = next();
    if (index === undefined) return "";
    const line = lines[index] ?? "";
    const indent = spaces(line);
    if (indent < min) return "";
    return isItem(line.slice(indent)) ? sequence(indent) : mapping(indent);
  };

  const mapping = (indent: number): YamlMap => {
    const map = new Map<string, Yaml>();
    for (;;) {
      const index = next();
      if (index === undefined) break;
      const line = lines[index] ?? "";
      const own = spaces(line);
      if (own < indent) break;
      if (own > indent) throw error(index, "a line indented deeper than its mapping");
      const text = line.slice(own);
      if (isItem(text)) throw error(index, "a sequence item where a key belongs");
      const match = KEY.exec(text);
      if (match === null) throw error(index, "a line this reader cannot read as `key: value`");
      const key = match[1] ?? "";
      if (map.has(key)) throw error(index, `the key ${key} given twice`);
      at = index + 1;
      map.set(key, value(index, own, match[2] ?? ""));
    }
    return map;
  };

  // The value after `key:` on line index, the key standing at indent.
  const value = (index: number, indent: number, rest: string): Yaml => {
    const header = /^\|([+-]?) *(?:#.*)?$/.exec(rest);
    if (header !== null) return block(indent, header[1] ?? "");
    if (rest === "" || rest.startsWith("#")) {
      const following = next();
      if (following === undefined) return "";
      const line = lines[following] ?? "";
      const own = spaces(line);
      if (own > indent) return node(indent + 1);
      if (own === indent && isItem(line.slice(own))) return sequence(indent);
      return "";
    }
    return scalar(index, rest);
  };

  const block = (indent: number, chomp: string): string => {
    const body: string[] = [];
    let width: number | undefined;
    while (at < lines.length) {
      const line = lines[at] ?? "";
      if (/^[ \t]*$/.test(line)) {
        body.push("");
        at++;
        continue;
      }
      const own = spaces(line);
      if (own <= indent || (width !== undefined && own < width)) break;
      width ??= own;
      body.push(line.slice(width));
      at++;
    }
    let end = body.length;
    while (end > 0 && body[end - 1] === "") end--;
    const content = body.slice(0, end).join("\n");
    if (chomp === "-") return content;
    if (chomp === "+") return `${body.join("\n")}\n`;
    return content === "" ? "" : `${content}\n`;
  };

  const sequence = (indent: number): Yaml[] => {
    const items: Yaml[] = [];
    for (;;) {
      const index = next();
      if (index === undefined) break;
      const line = lines[index] ?? "";
      const own = spaces(line);
      if (own < indent) break;
      if (own > indent) throw error(index, "a line indented deeper than its sequence");
      const text = line.slice(own);
      if (!isItem(text)) break;
      const rest = text.slice(1).replace(/^ +/, "");
      const column = own + text.length - rest.length;
      if (rest === "" || rest.startsWith("#")) {
        at = index + 1;
        const following = next();
        items.push(following !== undefined && spaces(lines[following] ?? "") > indent ? node(indent + 1) : "");
      } else if (KEY.test(rest) || isItem(rest)) {
        // The item's first line, read again as if the dash were a space.
        lines[index] = " ".repeat(column) + rest;
        items.push(isItem(rest) ? sequence(column) : mapping(column));
      } else {
        at = index + 1;
        items.push(scalar(index, rest));
      }
    }
    return items;
  };

  // A quoted scalar starting at text[start]: its value and the index after its closing quote.
  const quoted = (index: number, text: string, start: number): [string, number] => {
    const quote = text.charAt(start);
    let out = "";
    for (let i = start + 1; i < text.length; i++) {
      const c = text.charAt(i);
      if (quote === "'") {
        if (c !== "'") out += c;
        else if (text.charAt(i + 1) !== "'") return [out, i + 1];
        else {
          out += "'";
          i++;
        }
      } else if (c === "\\") {
        const escaped = ESCAPES.get(text.charAt(i + 1));
        if (escaped === undefined) throw error(index, "an escape this reader does not read");
        out += escaped;
        i++;
      } else if (c === '"') return [out, i + 1];
      else out += c;
    }
    throw error(index, "a quoted value that goes past its line");
  };

  const trailing = (index: number, rest: string): void => {
    if (!/^[ \t]*(?:#.*)?$/.test(rest)) throw error(index, "text after a quoted value or a flow sequence");
  };

  const scalar = (index: number, raw: string): Yaml => {
    const text = raw.trimEnd();
    const first = text.charAt(0);
    if (first === "") return "";
    if (first === '"' || first === "'") {
      const [result, end] = quoted(index, text, 0);
      trailing(index, text.slice(end));
      return result;
    }
    if (first === "[") return flow(index, text);
    if ("{&*!%@`|>".includes(first)) throw error(index, `a value that starts with ${first}`);
    const cut = text.search(/[ \t]#/);
    const plain = (cut < 0 ? text : text.slice(0, cut)).trimEnd();
    if (/:(?:[ \t]|$)/.test(plain) || isItem(plain)) throw error(index, "a plain value this reader cannot tell from a key or an item");
    return plain;
  };

  const flow = (index: number, text: string): Yaml[] => {
    const items: Yaml[] = [];
    let i = 1;
    const skip = (): void => {
      while (text.charAt(i) === " ") i++;
    };
    skip();
    if (text.charAt(i) === "]") {
      trailing(index, text.slice(i + 1));
      return items;
    }
    for (;;) {
      skip();
      const c = text.charAt(i);
      if (c === '"' || c === "'") {
        const [item, end] = quoted(index, text, i);
        items.push(item);
        i = end;
      } else {
        const match = /^[^,\][{}#"']+/.exec(text.slice(i));
        const item = match === null ? "" : match[0].trim();
        if (item === "" || /:(?:[ \t]|$)/.test(item)) throw error(index, "a flow sequence item this reader does not read");
        items.push(item);
        i += match?.[0].length ?? 0;
      }
      skip();
      const separator = text.charAt(i++);
      if (separator === "]") break;
      if (separator !== ",") throw error(index, "a flow sequence this reader does not read");
    }
    trailing(index, text.slice(i));
    return items;
  };

  const root = node(0);
  const left = next();
  if (left !== undefined) throw error(left, "a line this reader cannot place");
  return root;
}

// ---------------------------------------------------------------------------------------------
// Workflows.

export interface Step {
  readonly run: string | undefined;
  /** The step's working-directory, from the root; "" for the root. */
  readonly cwd: string;
}

export interface Job {
  readonly uses: string | undefined;
  readonly steps: readonly Step[];
}

export interface Workflow {
  readonly on: ReadonlySet<string>;
  readonly jobs: ReadonlyMap<string, Job>;
}

const text = (y: Yaml | undefined, what: string): string | undefined => {
  if (y === undefined || typeof y === "string") return y;
  throw new ReadError(`${what} that is not text`);
};

/** A workflow's triggers and jobs. `defaults:` and a step's `shell:`, which change how a step runs, throw. */
export function readWorkflow(source: string): Workflow {
  const top = readYaml(source);
  if (!isMap(top)) throw new ReadError("a workflow that is not a mapping");
  if (top.has("defaults")) throw new ReadError("defaults:, which changes how a step runs; this check does not read it");
  const on = top.get("on");
  const events = isMap(on) ? [...on.keys()] : isList(on) ? on.map((each) => text(each, "an event") ?? "") : [text(on, "on:") ?? ""];
  const jobs = new Map<string, Job>();
  const all = top.get("jobs");
  if (all !== undefined && !isMap(all)) throw new ReadError("jobs: that is not a mapping");
  for (const [id, job] of all ?? []) {
    if (!isMap(job)) throw new ReadError(`the job ${id}, which is not a mapping`);
    if (job.has("defaults")) throw new ReadError(`defaults: in the job ${id}, which changes how a step runs; this check does not read it`);
    const steps: Step[] = [];
    const listed = job.get("steps");
    if (listed !== undefined && !isList(listed)) throw new ReadError(`the steps of the job ${id}, which are not a sequence`);
    for (const step of listed ?? []) {
      if (!isMap(step)) throw new ReadError(`a step of the job ${id} that is not a mapping`);
      if (step.has("shell")) throw new ReadError(`shell: in a step of the job ${id}; this check reads run blocks as bash only`);
      steps.push({ run: text(step.get("run"), "a run:"), cwd: text(step.get("working-directory"), "a working-directory:") ?? "" });
    }
    jobs.set(id, { uses: text(job.get("uses"), "a uses:"), steps });
  }
  return { on: new Set(events), jobs };
}

// ---------------------------------------------------------------------------------------------
// Commands: bash, as a run block or an npm script holds it.

/** A word of a simple command: its text once quotes are removed, and where its first quote or expansion stands. */
interface Word {
  readonly text: string;
  /** The index in text where quoted or expanded text starts; text.length + 1 when there is none. */
  readonly literalUpTo: number;
  readonly dynamic: boolean;
}

const KEYWORDS = new Set(["if", "then", "elif", "else", "do", "while", "until", "!", "{", "time"]);
const ASSIGNMENT = /^[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?\+?=/;

/** The simple commands of a command list, each without the keywords and assignments before its name. */
function lex(source: string): Word[][] {
  const out: Word[][] = [];
  list(source, 0, false, out);
  return out;
}

// Reads commands from start; in a substitution (inner), up to the `)` that closes it, returning the
// index after it.
function list(src: string, start: number, inner: boolean, out: Word[][]): number {
  let i = start;
  let words: Word[] = [];
  let word = "";
  let started = false;
  let literalUpTo = Infinity;
  let dynamic = false;
  let target = false; // the next word is a redirection's target
  let depth = 0; // the parentheses of subshells inside a substitution
  const mark = (): void => {
    literalUpTo = Math.min(literalUpTo, word.length);
    started = true;
  };
  const endWord = (): void => {
    if (started) {
      if (target) target = false;
      else words.push({ text: word, literalUpTo: Math.min(literalUpTo, word.length + 1), dynamic });
    }
    word = "";
    started = false;
    literalUpTo = Infinity;
    dynamic = false;
  };
  const endCommand = (): void => {
    endWord();
    if (target) throw new ReadError("a redirection with no target");
    let k = 0;
    while (k < words.length) {
      const w = words[k] as Word;
      if (w.literalUpTo > w.text.length && KEYWORDS.has(w.text)) k++;
      else if ((ASSIGNMENT.exec(w.text)?.[0].length ?? Infinity) <= w.literalUpTo) k++;
      else break;
    }
    const command = words.slice(k);
    if (inner && command[0]?.text === "case" && command[0].literalUpTo > 4) throw new ReadError("a case inside $(…)");
    if (command.length > 0) out.push(command);
    words = [];
  };
  // The index after the parenthesis that closes the one at src[from].
  const closing = (from: number): number => {
    let level = 0;
    for (let j = from; j < src.length; j++) {
      const c = src.charAt(j);
      if (c === "\\") j++;
      else if (c === "(") level++;
      else if (c === ")" && --level === 0) return j + 1;
    }
    throw new ReadError("an unclosed (");
  };
  const dollar = (quotedText: boolean): void => {
    const d = src.charAt(i + 1);
    if (src.startsWith("$((", i)) {
      i = closing(i + 1);
    } else if (d === "(") {
      i = list(src, i + 2, true, out);
    } else if (d === "{") {
      let level = 0;
      let j = i + 1;
      for (; j < src.length; j++) {
        const c = src.charAt(j);
        if (c === "\\") j++;
        else if (c === "{") level++;
        else if (c === "}" && --level === 0) break;
      }
      if (j >= src.length) throw new ReadError("an unclosed ${");
      i = j + 1;
    } else if (/[A-Za-z_]/.test(d)) {
      i += 1 + (/^[A-Za-z0-9_]+/.exec(src.slice(i + 1))?.[0].length ?? 0);
    } else if (/[0-9@*#?$!-]/.test(d)) {
      i += 2;
    } else if (!quotedText && (d === "'" || d === '"')) {
      throw new ReadError("a $'…' or $\"…\" string");
    } else {
      word += "$";
      started = true;
      i++;
      return;
    }
    mark();
    dynamic = true;
  };
  const redirect = (): void => {
    if (started && literalUpTo > word.length && /^[0-9]+$/.test(word)) {
      word = "";
      started = false;
    } else endWord();
    const op = /^(?:&>>|&>|<<<|<<-|<<|<>|<&|>>|>&|>\||<|>)/.exec(src.slice(i))?.[0] ?? "";
    if (op === "<<" || op === "<<-") throw new ReadError("a here-document");
    i += op.length;
    if (src.charAt(i) === "(") throw new ReadError("a process substitution");
    if (op === "<&" || op === ">&") {
      const fd = /^(?:[0-9]+|-)(?=[\s;&|()<>]|$)/.exec(src.slice(i));
      if (fd !== null) {
        i += fd[0].length;
        return;
      }
    }
    target = true;
  };
  while (i < src.length) {
    const c = src.charAt(i);
    if (c === "\\") {
      if (src.charAt(i + 1) === "\n") i += 2;
      else {
        mark();
        word += src.charAt(i + 1);
        i += 2;
      }
    } else if (c === "'") {
      const end = src.indexOf("'", i + 1);
      if (end < 0) throw new ReadError("an unclosed single quote");
      mark();
      word += src.slice(i + 1, end);
      i = end + 1;
    } else if (c === '"') {
      mark();
      i++;
      for (;;) {
        if (i >= src.length) throw new ReadError("an unclosed double quote");
        const q = src.charAt(i);
        if (q === '"') break;
        if (q === "`") throw new ReadError("a backtick substitution");
        if (q === "$") dollar(true);
        else if (q === "\\" && src.charAt(i + 1) === "\n") i += 2;
        else if (q === "\\" && '$`"\\'.includes(src.charAt(i + 1))) {
          word += src.charAt(i + 1);
          i += 2;
        } else {
          word += q;
          i++;
        }
      }
      i++;
    } else if (c === "`") {
      throw new ReadError("a backtick substitution");
    } else if (c === "$") {
      dollar(false);
    } else if (c === " " || c === "\t") {
      endWord();
      i++;
    } else if (c === "\n") {
      endCommand();
      i++;
    } else if (c === "#" && !started) {
      while (i < src.length && src.charAt(i) !== "\n") i++;
    } else if (c === ";" || c === "|") {
      endCommand();
      i += src.charAt(i + 1) === c || (c === "|" && src.charAt(i + 1) === "&") ? 2 : 1;
    } else if (c === "&") {
      if (src.charAt(i + 1) === ">") redirect();
      else {
        endCommand();
        i += src.charAt(i + 1) === "&" ? 2 : 1;
      }
    } else if (c === "<" || c === ">") {
      redirect();
    } else if (c === "(") {
      if (started && literalUpTo > word.length && /^[A-Za-z_][A-Za-z0-9_]*\+?=$/.test(word)) {
        // An array assignment, name=(…), which runs nothing.
        i = closing(i);
        mark();
        dynamic = true;
      } else {
        endCommand();
        if (inner) depth++;
        i++;
      }
    } else if (c === ")") {
      endCommand();
      i++;
      if (inner && depth === 0) return i;
      if (inner) depth--;
    } else {
      word += c;
      started = true;
      i++;
    }
  }
  if (inner) throw new ReadError("an unclosed $(");
  endCommand();
  return i;
}

/** What a command list runs that this check counts: npm scripts by name, and files from the root. */
export interface Reaches {
  readonly scripts: readonly string[];
  readonly files: readonly string[];
}

// The options of node that take the next word as their value.
const NODE_VALUE_OPTIONS = new Set(
  "-r --require --import --loader --experimental-loader --input-type --test-reporter --test-reporter-destination --test-name-pattern --test-skip-pattern --test-concurrency --test-timeout --test-shard --test-isolation --env-file --conditions -C".split(" "),
);
// The options of node that take no value and leave what it runs as it is.
const NODE_FLAGS = new Set(
  "--test-only --test-force-exit --experimental-test-coverage --experimental-strip-types --experimental-transform-types --no-experimental-strip-types --no-warnings --enable-source-maps --expose-gc --trace-warnings --trace-uncaught --trace-deprecation --throw-deprecation --no-deprecation --pending-deprecation --abort-on-uncaught-exception --preserve-symlinks".split(" "),
);

// A path from cwd, from the root; undefined when it leaves the root.
function fromRoot(cwd: string, p: string): string | undefined {
  if (p.startsWith("/") || p.includes("\\")) return undefined;
  const joined = path.posix.normalize(cwd === "" ? p : `${cwd}/${p}`);
  if (joined === ".." || joined.startsWith("../") || joined === ".") return undefined;
  return joined.replace(/^\.\//, "");
}

// The files a pattern of `node --test` names: one file, or the files whose names match `*` in its last segment.
function matches(tree: Tree, pattern: string): string[] {
  if (!/[*?[{]/.test(pattern)) return tree.file(pattern) === undefined ? [] : [pattern];
  const slash = pattern.lastIndexOf("/");
  const dir = slash < 0 ? "" : pattern.slice(0, slash);
  const last = pattern.slice(slash + 1);
  if (/[*?[{]/.test(dir) || /[?[{]|\*\*/.test(last)) return [];
  const regex = new RegExp(`^${last.split("*").map((part) => part.replace(/[.+^$()|\\\]]/g, "\\$&")).join("[^/]*")}$`);
  return (tree.dir(dir) ?? [])
    .filter((entry) => entry.kind === "file" && regex.test(entry.name) && (!entry.name.startsWith(".") || last.startsWith(".")))
    .map((entry) => (dir === "" ? entry.name : `${dir}/${entry.name}`));
}

function nodeReaches(args: readonly Word[], cwd: string, tree: Tree): string[] {
  let test = false;
  let k = 0;
  for (; k < args.length; k++) {
    const w = args[k] as Word;
    if (w.dynamic) return [];
    if (w.text === "--") {
      k++;
      break;
    }
    if (!w.text.startsWith("-") || w.text === "-") break;
    if (w.text === "--test") test = true;
    else if (w.text.startsWith("--") && w.text.includes("=")) {
      if (/^--(?:eval|print|check|run)=/.test(w.text)) return [];
    } else if (NODE_VALUE_OPTIONS.has(w.text)) k++;
    else if (!NODE_FLAGS.has(w.text)) return [];
  }
  const rest = args.slice(k);
  if (!test) {
    const script = rest[0];
    if (script === undefined || script.dynamic || script.text === "-" || /[*?[{]/.test(script.text)) return [];
    const file = fromRoot(cwd, script.text);
    return file !== undefined && tree.file(file) !== undefined ? [file] : [];
  }
  return rest.flatMap((w) => {
    const pattern = w.dynamic || w.text.startsWith("-") ? undefined : fromRoot(cwd, w.text);
    return pattern === undefined ? [] : matches(tree, pattern);
  });
}

function npmReaches(args: readonly Word[]): string[] {
  const [verb, name] = args;
  if (verb === undefined || verb.dynamic) return [];
  if (verb.text === "test" || verb.text === "t") return ["test"];
  if ((verb.text === "run" || verb.text === "run-script") && name !== undefined && !name.dynamic && !name.text.startsWith("-")) return [name.text];
  return [];
}

/**
 * What a command list run from cwd runs that this check counts: the npm scripts that `npm test` and
 * `npm run` name, and the files that node runs, which exist in tree. A GitHub expression `${{ … }}`
 * is read as an expansion. A form of bash this check does not read throws a ReadError.
 */
export function commandReaches(source: string, cwd: string, tree: Tree): Reaches {
  const scripts: string[] = [];
  const files: string[] = [];
  for (const command of lex(source.replace(/\$\{\{[\s\S]*?\}\}/g, "$GITHUB_EXPRESSION"))) {
    const [name, ...args] = command as [Word, ...Word[]];
    if (name.dynamic) continue;
    if (name.text === "cd" || name.text === "pushd" || name.text === "popd") break;
    if (name.text === "npm") scripts.push(...npmReaches(args));
    else if (name.text === "node") files.push(...nodeReaches(args, cwd, tree));
  }
  return { scripts, files };
}

// ---------------------------------------------------------------------------------------------
// What CI runs.

const WORKFLOWS = ".github/workflows";
const TRIGGERS = ["pull_request", "push", "schedule"];

export interface Reach {
  /** The workflows CI runs, by file name, with their jobs. */
  readonly workflows: ReadonlyMap<string, Workflow>;
  readonly scripts: ReadonlySet<string>;
  readonly files: ReadonlySet<string>;
  /** The files this check could not read, each a finding. */
  readonly findings: readonly string[];
}

/** The workflows, npm scripts and files that CI runs, read from the tree. */
export function ciReach(tree: Tree): Reach {
  const findings: string[] = [];
  const all = new Map<string, Workflow>();
  for (const entry of tree.dir(WORKFLOWS) ?? []) {
    if (entry.kind !== "file" || !/\.ya?ml$/.test(entry.name)) continue;
    const file = `${WORKFLOWS}/${entry.name}`;
    try {
      all.set(entry.name, readWorkflow(tree.file(file) ?? ""));
    } catch (e) {
      findings.push(located(file, e));
    }
  }
  const workflows = new Map<string, Workflow>();
  const queue = [...all].filter(([, w]) => TRIGGERS.some((t) => w.on.has(t))).map(([name]) => name);
  while (queue.length > 0) {
    const name = queue.shift() as string;
    const workflow = all.get(name);
    if (workflow === undefined || workflows.has(name)) continue;
    workflows.set(name, workflow);
    for (const job of workflow.jobs.values()) {
      const callee = /^\.\/\.github\/workflows\/([A-Za-z0-9._-]+\.ya?ml)$/.exec(job.uses ?? "")?.[1];
      if (callee !== undefined && all.get(callee)?.on.has("workflow_call") === true) queue.push(callee);
    }
  }
  const defined = new Map<string, string>();
  try {
    const parsed: unknown = JSON.parse(tree.file("package.json") ?? "{}");
    const listed = (parsed as { scripts?: unknown }).scripts;
    if (typeof listed === "object" && listed !== null) {
      for (const [key, command] of Object.entries(listed)) if (typeof command === "string") defined.set(key, command);
    }
  } catch (e) {
    findings.push(located("package.json", e));
  }
  const scripts = new Set<string>();
  const files = new Set<string>();
  const pending: string[] = [];
  const add = (reaches: Reaches): void => {
    pending.push(...reaches.scripts);
    for (const file of reaches.files) files.add(file);
  };
  for (const [name, workflow] of workflows) {
    for (const [id, job] of workflow.jobs) {
      for (const step of job.steps) {
        if (step.run === undefined) continue;
        // A working-directory that leaves the root runs nothing this check counts.
        const cwd = step.cwd === "" ? "" : fromRoot("", step.cwd);
        if (cwd === undefined) continue;
        try {
          add(commandReaches(step.run, cwd, tree));
        } catch (e) {
          findings.push(`${WORKFLOWS}/${name}: a run block of the job ${id}: ${e instanceof Error ? e.message : String(e)}`);
        }
      }
    }
  }
  while (pending.length > 0) {
    const script = pending.shift() as string;
    const command = defined.get(script);
    if (command === undefined || scripts.has(script)) continue;
    scripts.add(script);
    for (const around of [`pre${script}`, `post${script}`]) if (defined.has(around)) pending.push(around);
    try {
      add(commandReaches(command, "", tree));
    } catch (e) {
      findings.push(`package.json: the script ${script}: ${e instanceof Error ? e.message : String(e)}`);
    }
  }
  return { workflows, scripts, files, findings };
}

// ---------------------------------------------------------------------------------------------
// Check lines.

export type Holder =
  | { readonly kind: "npm"; readonly script: string }
  | { readonly kind: "file"; readonly path: string }
  | { readonly kind: "job"; readonly job: string; readonly workflow: string }
  | { readonly kind: "method"; readonly check: string }
  | { readonly kind: "forge"; readonly setting: string };

const SEGMENT = "(?!\\.\\.?(?:/|`))[A-Za-z0-9_.][A-Za-z0-9_.-]*";
const REFS: readonly (readonly [RegExp, (m: RegExpExecArray) => Holder])[] = [
  [/job `([A-Za-z_][A-Za-z0-9_-]*)` of `\.github\/workflows\/([A-Za-z0-9._-]+\.yml)`/y, (m) => ({ kind: "job", job: m[1] ?? "", workflow: m[2] ?? "" })],
  [/dev-method `([a-z][a-z0-9-]*)`/y, (m) => ({ kind: "method", check: m[1] ?? "" })],
  [/forge `([a-z][a-z0-9-]*)`/y, (m) => ({ kind: "forge", setting: m[1] ?? "" })],
  [/`npm run ([A-Za-z0-9:._-]+)`/y, (m) => ({ kind: "npm", script: m[1] ?? "" })],
  [new RegExp(`\`((?:${SEGMENT}/)*${SEGMENT})\``, "y"), (m) => ({ kind: "file", path: m[1] ?? "" })],
];

/** A Check line's value read by the grammar above: its holders, and why it is out of the grammar, if it is. */
export function readCheckValue(value: string): { readonly holders: readonly Holder[]; readonly why: string | undefined } {
  const holders: Holder[] = [];
  let i = 0;
  for (;;) {
    if (value.startsWith("unchecked: ", i)) {
      return { holders, why: /\S/.test(value.slice(i + "unchecked: ".length)) ? undefined : "`unchecked:` is followed by what a reviewer looks at" };
    }
    let holder: Holder | undefined;
    for (const [regex, make] of REFS) {
      regex.lastIndex = i;
      const match = regex.exec(value);
      if (match !== null) {
        holder = make(match);
        i = regex.lastIndex;
        break;
      }
    }
    if (holder === undefined) {
      return {
        holders,
        why: `the Check line cannot be read from \`${value.slice(i)}\`: it names \`npm run <script>\`, \`<file>\`, job \`<id>\` of \`.github/workflows/<name>.yml\`, dev-method \`<check>\` or forge \`<setting>\`, separated by "; ", each with an optional note in parentheses, or ends with "unchecked: <what a reviewer looks at>"`,
      };
    }
    holders.push(holder);
    const note = /( \([^();]+\))?/y;
    note.lastIndex = i;
    i += note.exec(value)?.[0].length ?? 0;
    if (i === value.length) return { holders, why: undefined };
    if (!value.startsWith("; ", i)) {
      return { holders, why: `the Check line cannot be read from \`${value.slice(i)}\`: holders are separated by "; ", and a note in parentheses holds no "(", ")" or ";"` };
    }
    i += 2;
  }
}

const METHOD_VERSION = "1.8.0";
const RUNNER = `.dev-method/${METHOD_VERSION}/checks/run.mjs`;

// Why a check of dev-method does not run, as run.mjs of 1.8.0 decides it in its step 5; undefined when it runs.
function methodWhy(tree: Tree, reach: Reach, check: string): string | undefined {
  let config: { version?: unknown; modules?: unknown; exceptions?: unknown };
  try {
    config = JSON.parse(tree.file("dev-method.json") ?? "") as typeof config;
  } catch {
    return "dev-method.json cannot be read";
  }
  if (config.version !== METHOD_VERSION) {
    return `dev-method.json pins ${String(config.version)}, and this check mirrors the runner of ${METHOD_VERSION} only: read the runner again and update the check with the upgrade`;
  }
  // The frontmatter as the runner's checkDocs reads it, byte for byte.
  const doc = tree.file(`.dev-method/${METHOD_VERSION}/checks/${check}.md`) ?? "";
  const front = /^---\n([\s\S]*?)\n---\n/.exec(doc);
  const fields = new Map<string, string>();
  for (const line of front?.[1]?.split("\n") ?? []) {
    const field = /^([a-z]+):\s*(\S+)\s*$/.exec(line);
    if (field !== null) fields.set(field[1] ?? "", field[2] ?? "");
  }
  const module = fields.get("module");
  if (module === undefined) return `dev-method ${METHOD_VERSION} has no check ${check}`;
  const modules = Array.isArray(config.modules) ? config.modules : [];
  if (module !== "core" && !modules.includes(module)) return `the check ${check} belongs to the module ${module}, which dev-method.json does not list`;
  const principle = fields.get("principle");
  const exceptions: unknown[] = Array.isArray(config.exceptions) ? config.exceptions : [];
  const off = exceptions.some((each) => {
    if (typeof each !== "object" || each === null) return false;
    const keys = Object.keys(each);
    return keys.length === 3 && ["rule", "why", "until"].every((key) => keys.includes(key)) && (each as { rule?: unknown }).rule === principle;
  });
  if (principle !== undefined && off) return `the check ${check} is switched off: dev-method.json excepts ${principle} as a whole`;
  const when = fields.get("when");
  if (when !== undefined && tree.file(when) === undefined && tree.dir(when) === undefined) return `the check ${check} runs only when ${when} exists, and it does not`;
  if (!reach.files.has(RUNNER)) return `CI does not run ${RUNNER}`;
  return undefined;
}

const NOT_RUN = "no workflow that a pull request, a push or the schedule starts runs it";

// Why a holder does not resolve; undefined when it does.
function holderWhy(tree: Tree, reach: Reach, holder: Holder): string | undefined {
  switch (holder.kind) {
    case "npm":
      return reach.scripts.has(holder.script) ? undefined : `\`npm run ${holder.script}\` is not run by CI: it is not a script of package.json, or ${NOT_RUN}`;
    case "file":
      if (tree.file(holder.path) === undefined) return `\`${holder.path}\` is not a file`;
      return reach.files.has(holder.path) ? undefined : `\`${holder.path}\` is not run by CI: ${NOT_RUN}, by node or node --test`;
    case "job": {
      const workflow = reach.workflows.get(holder.workflow);
      if (workflow === undefined) return `.github/workflows/${holder.workflow} is not run by CI: it does not exist, or ${NOT_RUN}`;
      return workflow.jobs.has(holder.job) ? undefined : `.github/workflows/${holder.workflow} has no job ${holder.job}`;
    }
    case "method":
      return methodWhy(tree, reach, holder.check);
    case "forge":
      return FORGE.has(holder.setting) ? undefined : `forge \`${holder.setting}\` is not a setting of FORGE in scripts/check-lines.ts, each of which says the call that shows it`;
  }
}

// ---------------------------------------------------------------------------------------------
// Topic documents.

const RULES = "docs/rules";
const TOPIC_NAME = /^(?=[a-z0-9-]{3,40}$)[a-z][a-z0-9]*(?:-[a-z0-9]+)+$/;
const RULE_SLUG = /^(?=[a-z0-9-]{3,40}$)[a-z][a-z0-9]*(?:-[0-9]*[a-z][a-z0-9]*)+$/;
const MARKER = /\*\*(?:Check|Status|Depends on):\*\*/;
const TITLE = /^\*\*(?![^*]*:\*\*$)[^*]+\*\*$/;
const STATUS = /^\*\*Status:\*\* (active|pending)$/;
const CHECK = /^\*\*Check:\*\* (.*)$/;
const DEPENDS = /^\*\*Depends on:\*\* /;
const HEADING = /^##(?:[ \t]|$)/;
const TODO_LINK = /\]\(\.\.\/todo\.md#([a-z0-9-]+)\)/g;
const FENCE = /^ {0,3}(`{3,}|~{3,})(.*)$/;
const ITEM = /^([-*+]|[0-9]{1,9}[.)]) (?=\S)/;
// A character a reader may not see: a control or format character other than a line end's, a line
// or paragraph separator, and the replacement character of a byte that is not UTF-8.
const HIDDEN = /(?!\r)[\p{Cc}\p{Cf}\p{Zl}\p{Zp}\uFFFD]/u;

interface Located {
  readonly at: string;
  readonly holder: Holder;
}

// The line with its code spans and backslash escapes blanked out: what is left is read as Markdown.
function outsideCode(line: string): string {
  let out = "";
  let i = 0;
  while (i < line.length) {
    const c = line.charAt(i);
    if (c === "\\" && i + 1 < line.length) {
      out += "  ";
      i += 2;
    } else if (c === "`") {
      const run = /^`+/.exec(line.slice(i))?.[0] ?? "`";
      let close = -1;
      for (let j = line.indexOf("`", i + run.length); j >= 0; j = line.indexOf("`", j + 1)) {
        const other = /^`+/.exec(line.slice(j))?.[0] ?? "";
        if (other.length === run.length) {
          close = j;
          break;
        }
        j += other.length - 1;
      }
      if (close < 0) {
        out += run;
        i += run.length;
      } else {
        out += " ".repeat(close + run.length - i);
        i = close + run.length;
      }
    } else {
      out += c;
      i++;
    }
  }
  return out;
}

// Why the content of a line, after its indent and any list marker, opens a block docs/rules does not
// hold; undefined for a paragraph's line.
function blockWhy(content: string): string | undefined {
  if (/^#{1,6}(?: |$)/.test(content)) return "a heading in a list item: a heading stands at the start of its line";
  if (content.startsWith(">")) return "a block quote: docs/rules holds headings, paragraphs, lists, tables and fenced code only";
  const fence = /^(`{3,}|~{3,})(.*)$/.exec(content);
  if (fence !== null && !((fence[1] ?? "").startsWith("`") && (fence[2] ?? "").includes("`"))) return "fenced code in a list item: fenced code stands at the start of its line";
  if (/^(?:([-*_])(?: *\1){2,}|=+|-+) *$/.test(content)) return "a thematic break or a setext heading's underline: a rule's heading is `## <slug>`, and docs/rules holds no thematic break";
  if (/^\[[^\]]*\]:/.test(content)) return "a link reference definition, which renders as nothing: write the link inline";
  if (/^(?:[-*+]|[0-9]{1,9}[.)])(?: |$)/.test(content)) return "a list item that opens with another list marker, or holds nothing";
  return undefined;
}

function readTopic(file: string, source: string, todos: ReadonlySet<string>, holders: Located[]): string[] {
  const findings: string[] = [];
  const say = (index: number, reason: string): void => {
    findings.push(`${file}:${index + 1}: ${reason}`);
  };
  const lines = source.split("\n").map((each) => (each.endsWith("\r") ? each.slice(0, -1) : each));
  const line = (index: number): string => lines[index] ?? "";

  // The characters, and the blocks: fenced code, whose lines the next passes read apart, and the
  // allowlist of every other line.
  const fenced: boolean[] = [];
  let fence: { readonly char: string; readonly length: number } | undefined;
  // The content offsets of the open list items, outermost first.
  let offsets: number[] = [];
  lines.forEach((each, index) => {
    if (each.includes("\r")) say(index, "a carriage return that does not end its line");
    const hidden = HIDDEN.exec(each);
    if (hidden !== null) say(index, `the character U+${(hidden[0].codePointAt(0) ?? 0).toString(16).toUpperCase().padStart(4, "0")}, which a reader may not see: docs/rules holds printing characters, spaces and line ends only`);
    const mark = FENCE.exec(each);
    const run = mark?.[1] ?? "";
    if (fence !== undefined) {
      fenced.push(true);
      if (each.includes("<!--")) say(index, "an HTML comment: nothing in docs/rules is hidden from a reader");
      if (mark !== null && run.charAt(0) === fence.char && run.length >= fence.length && (mark[2] ?? "").trim() === "") fence = undefined;
      return;
    }
    if (mark !== null && !(run.startsWith("`") && (mark[2] ?? "").includes("`"))) {
      fenced.push(true);
      if (!each.startsWith(run)) say(index, "an indented fence: fenced code stands at the start of its line");
      fence = { char: run.charAt(0), length: run.length };
      offsets = [];
      return;
    }
    fenced.push(false);
    if (each.trim() === "") return;
    const indent = each.length - each.replace(/^ +/, "").length;
    let content = each.slice(indent);
    if (indent === 0) {
      offsets = [];
      if (/^#{1,6}(?: |$)/.test(content) || content.startsWith("|")) content = "";
    } else {
      const level = offsets.indexOf(indent);
      if (level < 0) return say(index, "an indented line that continues no list item, which Markdown may read as code or as part of another block");
      offsets = offsets.slice(0, level + 1);
    }
    const item = ITEM.exec(content);
    if (item !== null) {
      offsets.push(indent + item[0].length);
      content = content.slice(item[0].length);
    }
    const block = blockWhy(content);
    if (block !== undefined) say(index, block);
    else if (/<[A-Za-z/!?]/.test(outsideCode(each))) say(index, "raw HTML, which may hide text from a reader: docs/rules holds Markdown only, and `<…>` stands in a code span");
  });

  const headings: number[] = [];
  lines.forEach((each, index) => {
    if (!HEADING.test(each)) return;
    headings.push(index);
    if (fenced[index] === true) say(index, "a rule heading in fenced code, which dev-method's runner reads as a rule");
    else if (!(each.startsWith("## ") && RULE_SLUG.test(each.slice(3)))) {
      say(index, "a rule heading is `## <slug>` and nothing else: two or more words of lowercase letters and digits joined by single hyphens, starting with a letter, 3 to 40 characters, no word only digits");
    }
  });

  const accepted = new Set<number>();
  headings.forEach((start, h) => {
    if (fenced[start] === true) return;
    const end = headings[h + 1] ?? lines.length;
    let i = start + 1;
    const blank = (): void => {
      while (i < end && line(i).trim() === "") i++;
    };
    const visible = (pattern: RegExp): RegExpExecArray | null => (i < end && fenced[i] !== true ? pattern.exec(line(i)) : null);
    blank();
    if (visible(TITLE) === null) return say(Math.min(i, end - 1), "a rule's title, one line in bold such as **Every image is pinned by digest.**, comes first below its heading");
    i++;
    blank();
    const status = visible(STATUS);
    if (status === null) return say(Math.min(i, end - 1), "`**Status:** active` or `**Status:** pending` comes below the rule's title");
    const statusLine = i;
    accepted.add(i++);
    const check = visible(CHECK);
    if (check === null) return say(Math.min(i, end - 1), "`**Check:**` stands on the line right after `**Status:**`");
    accepted.add(i);
    const value = readCheckValue(check[1] ?? "");
    if (value.why !== undefined) say(i, value.why);
    for (const holder of value.holders) holders.push({ at: `${file}:${i + 1}`, holder });
    i++;
    while (visible(DEPENDS) !== null) accepted.add(i++);
    if (i < end && line(i).trim() !== "") return say(i, "a blank line follows the rule's Status, Check and Depends on lines, and then its text");
    blank();
    if (i >= end) say(start, "a rule with no text below its Status and Check lines");
    if (status[1] === "pending") {
      const linked = lines.slice(start, end).some((each, k) => fenced[start + k] !== true && [...each.matchAll(TODO_LINK)].some((m) => todos.has(m[1] ?? "")));
      if (!linked) say(statusLine, "a pending rule links its todo, `../todo.md#<slug>`, which docs/todo.md has, so that the todo's trigger is the rule's clock");
    }
  });

  const first = headings[0] ?? lines.length;
  lines.forEach((each, index) => {
    if (!MARKER.test(each) || accepted.has(index)) return;
    if (fenced[index] === true) say(index, "a Status, Check or Depends on line in fenced code, where it holds nothing and a reader may take it for a rule's");
    else if (index < first) say(index, "a Status, Check or Depends on line above the first rule, where it belongs to no rule");
    else say(index, "a Status, Check or Depends on line out of its place, or quoted in a rule's text: they stand together right below the rule's title, and nowhere else");
  });
  return findings;
}

/**
 * Every finding of the check over tree, as `<path>:<line>: <why>` or `<path>: <why>`. A tree with no
 * docs/rules has none; one whose docs or docs/rules cannot be read has that as its finding.
 */
export function checkLines(tree: Tree): string[] {
  let rules: Entry | undefined;
  try {
    rules = tree.dir("docs")?.find((entry) => entry.name === "rules");
  } catch (e) {
    return [located("docs", e)];
  }
  if (rules === undefined) return [];
  if (rules.kind !== "dir") return [`${RULES}: not a directory; topic documents stand in the directory docs/rules`];
  let entries: readonly Entry[] | undefined;
  try {
    entries = tree.dir(RULES);
  } catch (e) {
    return [located(RULES, e)];
  }
  if (entries === undefined) return [`${RULES}: cannot be listed`];
  const findings: string[] = [];
  const todos = new Set<string>();
  try {
    for (const each of (tree.file("docs/todo.md") ?? "").split("\n")) {
      const entry = /^## (\S+)\s*$/.exec(each);
      if (entry !== null) todos.add(entry[1] ?? "");
    }
  } catch (e) {
    findings.push(located("docs/todo.md", e));
  }
  const holders: Located[] = [];
  for (const entry of entries) {
    const file = `${RULES}/${entry.name}`;
    try {
      const source = entry.kind === "file" ? tree.file(file) : undefined;
      if (entry.kind === "dir") findings.push(`${file}: a subdirectory; docs/rules holds topic documents only, each a regular file <slug>.md at its top level`);
      else if (source === undefined) findings.push(`${file}: not a regular file; docs/rules holds topic documents only, each a regular file <slug>.md at its top level`);
      else if (!entry.name.endsWith(".md") || !TOPIC_NAME.test(entry.name.slice(0, -3))) {
        findings.push(`${file}: not the name of a topic document, <slug>.md: two or more words of lowercase letters and digits joined by single hyphens, starting with a letter, 3 to 40 characters`);
      } else findings.push(...readTopic(file, source, todos, holders));
    } catch (e) {
      findings.push(located(file, e));
    }
  }
  if (holders.length === 0) return findings;
  const reach = ciReach(tree);
  findings.push(...reach.findings);
  for (const { at, holder } of holders) {
    try {
      const reason = holderWhy(tree, reach, holder);
      if (reason !== undefined) findings.push(`${at}: ${reason}`);
    } catch (e) {
      findings.push(`${at}: ${why(e)}`);
    }
  }
  return findings;
}
