#!/usr/bin/env node
// Renames a slug, and every citation of it, in one step. From a project's root:
//
//   node .dev-method/1.11.0/tools/rename-slug.mjs <document> <old-slug> <new-slug>
//
// <document> is the Markdown file that defines the slug: a register of the
// method, a topic document in docs/rules/, docs/todo.md or docs/quantities.md,
// by its heading "## <old-slug>"; or a file one of the project's anchorSources
// names, by a heading of the declared level or a row of a table whose first
// column is headed as declared. The anchor sources are read by
// checks/anchor-sources.mjs, as slugs-resolve reads them, and only where the
// runner applies them: the tool refuses when dev-method.json declares
// anchorSources and does not have the shape the runner reads, pins another
// version than this tool's, writes a key twice or with a JSON escape, has its
// keys out of order, or holds an anchor source the dev-method-json check
// refuses; when a declared file is no file of the one tree the checks read,
// which readGitTree and walkTree list as the runner lists it; and when a
// declared file has a line the checks cannot read.
//
// The tool rewrites that heading, or the row's id and its slug; every Markdown
// link in the project that reaches it ([text](docs/rules/supply-chain.md#old-slug), [text](#old-slug)
// inside the document, and reference definitions), and the text of such an
// inline link when it is exactly the old slug, [old-slug](...), as a
// **Depends on:** line writes it, while any other text, `old-slug` in
// backticks included, stays as it is; every [[old-slug]] outside
// Markdown, but a [[ that starts a line of a .toml or .lock file, which is
// TOML; for a todo, the "until" of every exception in dev-method.json that
// names it; and, for one of the project's own problem classes, its "name" in
// problemClasses. It leaves no alias. Then it lists every other place the old
// slug is still written as a word, for a person to look at: a mention that is
// not a citation may be about something else.
//
// It refuses, and changes nothing, when the new slug is not an anchor slug,
// when the document defines no such slug, or when the new slug already names
// something: a rule, a todo, a quantity, a principle of the method, an anchor
// the project declares, a topic document or, where the project lists the
// problem-records module, a shared class. Before it writes any file, it
// reads the renamed document again as slugs-resolve reads it, and refuses
// unless the new slug is read where the old one was and the old one is gone.
// The links-resolve and slugs-resolve checks fail on any citation a rename
// missed.
//
// Exit 0: renamed. 1: refused. 2: wrong usage.

import { isUtf8 } from 'node:buffer';
import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { dirname, join, relative, resolve, sep } from 'node:path';
import {
  acceptsAnchorSource,
  anchorsIn,
  hasShape,
  isAnchorSlug,
  keysInOrder,
  keyWriting,
  markdownRefusals,
  oneLine,
  readGitTree,
  renameDefinition,
  VERSION,
  walkTree,
} from '../checks/anchor-sources.mjs';
import { classesIn } from '../checks/problem-records.mjs';

const PRINCIPLES = [
  'one-source-of-truth',
  'every-obligation-checked',
  'records-match-decisions',
  'verify-once',
  'clocks-on-schedule',
  'close-what-you-open',
  'humans-decide',
  'one-language',
  'names-not-numbers',
];
// What is not the project's source, as the slugs-resolve check reads it.
const NOT_SOURCE = new Set([
  '.git',
  '.hg',
  '.svn',
  '.cache',
  '.next',
  '.nuxt',
  '.turbo',
  '.venv',
  'node_modules',
  'bower_components',
  'vendor',
  'dist',
  'build',
  'out',
  'target',
  'coverage',
  '__pycache__',
  '.dev-method',
]);

const args = process.argv.slice(2);
let root = process.cwd();
const rootAt = args.indexOf('--root');
if (rootAt !== -1) {
  root = args[rootAt + 1];
  args.splice(rootAt, 2);
}
if (args.length !== 3 || root === undefined) {
  process.stderr.write('usage: node .dev-method/<version>/tools/rename-slug.mjs <document> <old-slug> <new-slug> [--root <dir>]\n');
  process.exit(2);
}
root = resolve(root);
const [documentArg, oldSlug, newSlug] = args;
const posix = (path) => path.split(sep).join('/');
const documentPath = resolve(root, documentArg);
const document = posix(relative(root, documentPath));

// A refusal, on one line however its values are written.
const refuse = (why) => {
  process.stdout.write(`x refused, nothing changed: ${oneLine(why)}\n`);
  process.exit(1);
};

if (!isAnchorSlug(newSlug)) {
  refuse(
    `"${newSlug}" is not a slug: two or more words of lowercase letters and digits, joined by single hyphens and starting with a letter, 3 to 40 characters, no word only digits`,
  );
}
if (!existsSync(documentPath)) refuse(`${document} does not exist`);

// The anchor sources, as the runner applies them, or a refusal where it would
// apply none: [{ file, source }] for each file of each source that exists.
const declared = [];
let shared = [];
const configPath = join(root, 'dev-method.json');
if (existsSync(configPath)) {
  const bytes = readFileSync(configPath);
  let config;
  try {
    config = isUtf8(bytes) ? JSON.parse(bytes.toString('utf8')) : undefined;
  } catch {
    config = undefined;
  }
  if (config === undefined || config === null || typeof config !== 'object' || Array.isArray(config)) {
    refuse('dev-method.json is not a JSON object in UTF-8, so the anchors the project declares cannot be told; the runner says what is wrong');
  }
  if (Array.isArray(config.modules) && config.modules.includes('problem-records')) {
    shared = classesIn(readFileSync(new URL('../checks/problem-classes.md', import.meta.url), 'utf8'));
  }
  if (Object.hasOwn(config, 'anchorSources')) {
    const sources = config.anchorSources;
    if (!hasShape(config)) refuse('dev-method.json does not have the shape the runner reads, so the runner applies no anchor source; the runner says where');
    if (config.version !== VERSION) refuse(`dev-method.json pins ${config.version}, and this tool is ${VERSION}, so this tool's runner applies no anchor source; use the tool of the version the project pins`);
    const keyProblem = keyWriting(bytes.toString('utf8'));
    if (keyProblem !== undefined) refuse(`dev-method.json ${keyProblem}, so the runner applies no anchor source; the dev-method-json check says what to fix`);
    if (!keysInOrder(config)) refuse("dev-method.json's keys are not in the dev-method-json check's order, so the runner applies no anchor source");
    sources.forEach((source, index) => {
      const refused = acceptsAnchorSource(source);
      if (refused !== undefined) refuse(`dev-method.json's anchorSources[${index}] is refused by the dev-method-json check, so it declares no anchor: ${refused}`);
    });
    // The one tree the checks read, letter for letter, as the runner lists it.
    const tree = readGitTree(root);
    if (tree.unknown !== undefined) refuse(`${tree.unknown}, so the declared files cannot be told`);
    const inTree = new Set(walkTree(root, tree.skips).map((path) => posix(relative(root, path))));
    for (const source of sources) {
      for (const file of source.files) {
        if (!inTree.has(file)) refuse(`dev-method.json declares anchors in ${JSON.stringify(file)}, which names no file of the tree the checks read, so the run fails until it does`);
        declared.push({ file, source });
      }
    }
    // A declared file the checks cannot read fails the run, and what the tool
    // would read in it could differ from what a forge renders.
    for (const file of new Set(declared.map((each) => each.file))) {
      const [refused] = markdownRefusals(readFileSync(join(root, ...file.split('/')), 'utf8'));
      if (refused !== undefined) refuse(`${file}:${refused.line} is a line the checks cannot read, so slugs-resolve fails until it is plain Markdown: ${refused.text}`);
    }
  }
}

const headings = (text) => [...text.matchAll(/^## (\S+)[ \t]*\r?$/gm)].map((match) => match[1]);
// The method's registers, whose second-level headings are anchors.
const isRegister = (path) => path === 'docs/todo.md' || path === 'docs/quantities.md' || /^docs\/rules\/[^/]+\.md$/.test(path);
// A file the tool rewrites: 2 MiB at most, and no NUL in its first 8000 bytes.
const isText = (bytes) => bytes.length <= 2 * 1024 * 1024 && !bytes.subarray(0, 8000).includes(0);
const documentBytes = readFileSync(documentPath);
if (!isText(documentBytes)) {
  refuse(`${document} is not a file the tool rewrites, being over 2 MiB or holding a NUL byte in its first 8000, so it would rewrite the citations and not the definition; rename it by hand`);
}
const documentText = documentBytes.toString('utf8');
// The source that defines the old slug in the document, when it is not a register's heading.
const definedBy = declared.filter((each) => each.file === document).find((each) => anchorsIn(documentText, each.source).anchors.some((anchor) => anchor.slug === oldSlug));
if (definedBy === undefined) {
  if (!isRegister(document)) {
    refuse(`${document} is no register of the method, a topic document in docs/rules/, docs/todo.md or docs/quantities.md, and has no anchor ${oldSlug} that the project's anchorSources declares there`);
  }
  if (!headings(documentText).includes(oldSlug)) refuse(`${document} has no heading "## ${oldSlug}"`);
}
// The document renamed, read again as slugs-resolve reads it before any file
// is written: the new slug where the old one was, and the old one gone.
let renamedDocument;
if (definedBy !== undefined) {
  const before = anchorsIn(documentText, definedBy.source).anchors.find((anchor) => anchor.slug === oldSlug);
  renamedDocument = renameDefinition(documentText, definedBy.source, oldSlug, newSlug);
  const after = renamedDocument === undefined ? [] : anchorsIn(renamedDocument, definedBy.source).anchors;
  if (!after.some((anchor) => anchor.slug === newSlug && anchor.line === before.line) || after.some((anchor) => anchor.slug === oldSlug)) {
    refuse(`${document}:${before.line} would not read the anchor ${newSlug} once renamed, as slugs-resolve reads it, so the tool cannot rename it; rename it by hand`);
  }
}

// One namespace: the new slug may name nothing yet.
if (PRINCIPLES.includes(newSlug)) refuse(`${newSlug} is a principle of the method; a slug names one thing in the tree`);
if (shared.includes(newSlug)) refuse(`${newSlug} is a shared class of the method; a slug names one thing in the tree`);
const rulesDirectory = join(root, 'docs', 'rules');
const topics = existsSync(rulesDirectory) ? readdirSync(rulesDirectory).filter((file) => file.endsWith('.md')) : [];
if (topics.includes(`${newSlug}.md`)) refuse(`docs/rules/${newSlug}.md is a topic document of that name; a slug names one thing in the tree`);
const registers = [...topics.map((file) => join(rulesDirectory, file)), join(root, 'docs', 'todo.md'), join(root, 'docs', 'quantities.md')];
for (const path of registers.filter((each) => existsSync(each))) {
  if (headings(readFileSync(path, 'utf8')).includes(newSlug)) {
    refuse(`${posix(relative(root, path))} already has "## ${newSlug}"; a slug names one thing in the tree`);
  }
}
for (const { file, source } of declared) {
  const taken = anchorsIn(readFileSync(join(root, ...file.split('/')), 'utf8'), source).anchors.find((anchor) => anchor.slug === newSlug);
  if (taken !== undefined) refuse(`${file}:${taken.line} already declares the anchor ${newSlug}; a slug names one thing in the tree`);
}

function sourceFiles(directory) {
  const files = [];
  for (const entry of readdirSync(directory, { withFileTypes: true })) {
    if (NOT_SOURCE.has(entry.name)) continue;
    const path = join(directory, entry.name);
    if (entry.isDirectory()) {
      if (existsSync(join(path, '.git'))) continue;
      files.push(...sourceFiles(path));
    } else if (entry.isFile()) {
      files.push(path);
    }
  }
  return files;
}

const escaped = oldSlug.replaceAll('-', '\\-');
// An inline link's destination, up to the fragment: [text](<path>#old-slug),
// with its text when that is exactly the old slug: [old-slug](<path>#old-slug)
const inline = new RegExp(`(\\[${escaped})?(\\]\\()([^)\\s#]*)#${escaped}(?=[)\\s])`, 'g');
// A reference definition: [label]: <path>#old-slug
const definition = new RegExp(`^([ \\t]*\\[[^\\]\\r\\n]+\\]:[ \\t]*)(\\S*?)#${escaped}(?=\\s|$)`, 'gm');
// A citation outside Markdown: [[old-slug]]
const citation = new RegExp(`\\[\\[${escaped}\\]\\]`, 'g');
const isMarkdown = (path) => /\.(md|mdx|markdown)$/i.test(path);

// Every file's new text first, then the writes, so nothing is written when
// anything fails.
const writes = [];
const files = sourceFiles(root);
if (renamedDocument !== undefined && !files.includes(documentPath)) {
  refuse(`${document} is below a directory the tool does not walk, such as ${[...NOT_SOURCE].slice(0, 4).join(', ')}, so it cannot rewrite the anchor with its citations`);
}
for (const path of files) {
  const bytes = readFileSync(path);
  if (!isText(bytes)) continue;
  const text = bytes.toString('utf8');
  let count = 0;
  let next = text;
  if (path === documentPath && renamedDocument !== undefined) {
    next = renamedDocument;
    count += 1;
  }
  if (isMarkdown(path)) {
    const reaches = (target) => resolve(dirname(path), target === '' ? path : decodeURI(target)) === documentPath;
    const rewrite = (whole, before, target) => {
      if (!reaches(target)) return whole;
      count += 1;
      return `${before}${target}#${newSlug}`;
    };
    const rewriteInline = (whole, exactText, before, target) => {
      if (!reaches(target)) return whole;
      count += 1;
      return `${exactText === undefined ? '' : `[${newSlug}`}${before}${target}#${newSlug}`;
    };
    next = next.replace(inline, rewriteInline).replace(definition, rewrite);
    if (path === documentPath && definedBy === undefined) {
      next = next.replace(new RegExp(`^## ${escaped}([ \\t]*\\r?)$`, 'm'), (whole, tail) => {
        count += 1;
        return `## ${newSlug}${tail}`;
      });
    }
  } else {
    const toml = /\.(toml|lock)$/i.test(path);
    next = next
      .split('\n')
      .map((line) =>
        line.replace(citation, (whole, offset) => {
          if (toml && line.slice(0, offset).trim() === '') return whole;
          count += 1;
          return `[[${newSlug}]]`;
        }),
      )
      .join('\n');
    if (path === configPath) {
      // Only a class of problemClasses has a "name", and only an exception has
      // an "until", which names a todo.
      const key = document === 'docs/todo.md' ? '(?:name|until)' : 'name';
      next = next.replace(new RegExp(`("${key}"\\s*:\\s*")${escaped}(")`, 'g'), (whole, before, after) => {
        count += 1;
        return `${before}${newSlug}${after}`;
      });
    }
  }
  if (next !== text) writes.push({ path, next, count });
}
for (const { path, next } of writes) writeFileSync(path, next);

process.stdout.write(`ok ${document}: ${oldSlug} -> ${newSlug}\n`);
for (const { path, count } of writes) process.stdout.write(`  rewrote ${posix(relative(root, path))} (${count})\n`);

// What is left is not a citation. Name each place, so a person decides.
const word = new RegExp(`(?<![a-z0-9-])${escaped}(?![a-z0-9-])`);
const left = [];
for (const path of files) {
  const bytes = readFileSync(path);
  if (!isText(bytes)) continue;
  bytes
    .toString('utf8')
    .split(/\r?\n/)
    .forEach((line, index) => {
      if (word.test(line)) left.push(`${posix(relative(root, path))}:${index + 1}  ${line.trim()}`);
    });
}
if (left.length > 0) {
  process.stdout.write(`! ${oldSlug} is still written in ${left.length} ${left.length === 1 ? 'place' : 'places'} that are not citations; look at each:\n`);
  for (const line of left) process.stdout.write(`  ${line}\n`);
}
