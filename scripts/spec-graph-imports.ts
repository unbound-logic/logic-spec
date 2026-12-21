// What a spec-graph release imports ([[spec-graph-certified]]): the scan a re-certification runs over the installed package and
// explains in its record, line by line.
//
//   node --experimental-vm-modules scripts/spec-graph-imports.ts node_modules/@spec-family/spec-graph
//
// It reads the package's files and runs none of them: vm.SourceTextModule parses a module with V8, as Node does when it loads
// it, and is never linked or evaluated.
//
// - The static specifiers (import ... from, export ... from, a side-effect import) of every .js, .mjs and .cjs file that parses
//   as a module come from V8's parse; a .js or .mjs file that does not parse is flagged.
// - import('...') and require('...') with a literal specifier are found by text in every such file, comments and strings
//   included: this over-approximates, so a hit in a comment counts too.
//
// Each specifier must be a node: module or a relative path that stays inside the package's real path; any other is refused,
// which covers a relative or absolute path out of the folder, a bare or # specifier, and a side-effect import of either. A
// relative specifier must first have the shape RELATIVE: no %, \, ? or #, so that path.resolve gives what Node's resolver gives
// by URL rules (which read %2e%2e as .., and \ as / in a file: URL) on every system; and a .js, .mjs, .cjs or .json target, so
// that every module it names is a file this scan reads. Loading that no literal specifier shows (a non-literal import() or
// require(), createRequire, a module hook, dlopen, eval, new Function, a Worker, a .node file) is flagged. The flags are a
// denylist and cannot be complete (Module._load, node:vm and a spawned node pass unflagged); the code owner's review of the
// re-certification holds the rest.
//
// It prints a line `refused <file>:<where>: "<specifier>" <why>` for each refusal, then `flagged <file>:<line>: <what>` for
// each flag, then the node: modules imported, then the counts. It exits 0 only when nothing is refused or flagged, 1 otherwise,
// and 2 on a usage error or a folder it cannot read.

import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";
import { isMain } from "./register-form.ts";

/** What one scan found. */
export interface ImportScan {
  /** Each refusal, `<file>:<where>: "<specifier>" <why>`, in the order of the files and, within one, of the finds. */
  readonly refused: readonly string[];
  /** Each flag, `<file>:<line>: <what>`, in the same order. */
  readonly flagged: readonly string[];
  /** The node: modules imported, sorted. */
  readonly builtins: readonly string[];
  /** The files of the package, at any depth. */
  readonly files: number;
  /** The specifiers judged, a static one once per module and a literal import() or require() once per find. */
  readonly specifiers: number;
}

/** A dynamic import or require with a literal specifier; the specifier is the second group. */
const DYNAMIC = [/\bimport\s*\(\s*(['"`])([^'"`\n$]*)\1\s*[,)]/g, /\brequire\s*\(\s*(['"`])([^'"`\n$]*)\1\s*\)/g];

/** Loading that no literal specifier shows. A denylist, an aid to the reader of the record, not a guard. */
const FLAGGED = [
  /\bimport\s*\(\s*(?!['"`][^'"`\n$]*['"`]\s*[,)])/g,
  /\brequire\s*\(\s*(?!['"`][^'"`\n$]*['"`]\s*\))/g,
  /\bcreateRequire\b/g,
  /\bregisterHooks\b|\bmodule\.register\b/g,
  /\bdlopen\b/g,
  /\beval\s*\(|\bnew\s+Function\b/g,
  /\bWorker\s*\(/g,
];

/** The only shape of relative specifier admitted: plain folder and file names, to a .js, .mjs, .cjs or .json file. */
const RELATIVE = /^\.{1,2}\/([A-Za-z0-9_.-]+\/)*[A-Za-z0-9_.-]+\.(js|mjs|cjs|json)$/;

function lineOf(text: string, index: number): number {
  return text.slice(0, index).split("\n").length;
}

/** Scans the package at `folder`, by its real path. Needs node's --experimental-vm-modules, for vm.SourceTextModule. */
export function scanImports(folder: string): ImportScan {
  const root = fs.realpathSync(folder);
  const files: string[] = [];
  const walk = (dir: string, relative: string): void => {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
      const child = relative === "" ? entry.name : `${relative}/${entry.name}`;
      if (entry.isDirectory()) walk(`${dir}/${entry.name}`, child);
      else files.push(child);
    }
  };
  walk(root, "");
  files.sort();

  const refused: string[] = [];
  const flagged: string[] = [];
  const builtins = new Set<string>();
  let specifiers = 0;
  const judge = (at: string, specifier: string, file: string): void => {
    specifiers++;
    if (specifier.startsWith("node:")) {
      builtins.add(specifier);
      return;
    }
    if (specifier.startsWith(".")) {
      if (!RELATIVE.test(specifier)) {
        refused.push(`${at}: "${specifier}" is not a plain relative path to a .js, .mjs, .cjs or .json file`);
        return;
      }
      const target = path.resolve(path.dirname(`${root}/${file}`), specifier);
      if (target === root || target.startsWith(root + path.sep)) return;
      refused.push(`${at}: "${specifier}" resolves outside the package`);
      return;
    }
    refused.push(`${at}: "${specifier}" is neither node: nor relative`);
  };

  for (const file of files) {
    if (file.endsWith(".node")) flagged.push(`${file}:1: a native addon`);
    if (!/\.(js|mjs|cjs)$/.test(file)) continue;
    const text = fs.readFileSync(`${root}/${file}`, "utf8");
    // A hashbang line is legal in a module Node loads; V8's module parser accepts it too.
    let parsed: vm.SourceTextModule | undefined;
    try {
      parsed = new vm.SourceTextModule(text, { identifier: file });
    } catch {
      if (!file.endsWith(".cjs")) flagged.push(`${file}:1: does not parse as a module`);
    }
    if (parsed !== undefined) {
      const requests: readonly { readonly specifier: string }[] =
        parsed.moduleRequests ?? parsed.dependencySpecifiers.map((specifier) => ({ specifier }));
      for (const request of requests) judge(`${file}: static`, request.specifier, file);
    }
    for (const pattern of DYNAMIC) {
      for (const match of text.matchAll(pattern)) judge(`${file}:${lineOf(text, match.index)}`, match[2] ?? "", file);
    }
    for (const pattern of FLAGGED) {
      for (const match of text.matchAll(pattern)) flagged.push(`${file}:${lineOf(text, match.index)}: ${match[0].trim()}`);
    }
  }
  return { refused, flagged, builtins: [...builtins].sort(), files: files.length, specifiers };
}

/** The lines the command line prints for `scan`. */
export function printed(scan: ImportScan): string[] {
  return [
    ...scan.refused.map((line) => `refused ${line}`),
    ...scan.flagged.map((line) => `flagged ${line}`),
    `node: modules: ${scan.builtins.join(" ")}`,
    `${scan.files} files, ${scan.specifiers} specifiers, ${scan.refused.length} refused, ${scan.flagged.length} flagged`,
  ];
}

const USAGE = "usage: node --experimental-vm-modules scripts/spec-graph-imports.ts <package folder>";

if (isMain(import.meta.url)) {
  const argv = process.argv.slice(2);
  const folder = argv[0];
  if (argv.length !== 1 || folder === undefined) {
    console.error(USAGE);
    process.exit(2);
  }
  if (typeof vm.SourceTextModule !== "function") {
    console.error(`spec-graph-imports: vm.SourceTextModule is missing; ${USAGE}`);
    process.exit(2);
  }
  let scan: ImportScan;
  try {
    scan = scanImports(folder);
  } catch (error) {
    console.error(`spec-graph-imports: ${folder} cannot be read: ${error instanceof Error ? error.message : String(error)}`);
    process.exit(2);
  }
  for (const line of printed(scan)) console.log(line);
  process.exit(scan.refused.length + scan.flagged.length === 0 ? 0 : 1);
}
