#!/usr/bin/env node
// Renames a slug, and every citation of it, in one step. From a project's root:
//
//   node .dev-method/1.4.0/tools/rename-slug.mjs <document> <old-slug> <new-slug>
//
// <document> is the Markdown file whose heading "## <old-slug>" defines the
// slug: a topic document in docs/rules/, docs/todo.md, or docs/quantities.md.
// The tool rewrites that heading; every Markdown link in the project that
// reaches it ([text](docs/rules/supply-chain.md#old-slug), [text](#old-slug)
// inside the document, and reference definitions), and the text of such an
// inline link when it is exactly the old slug, [old-slug](...), as a
// **Depends on:** line writes it, while any other text, `old-slug` in
// backticks included, stays as it is; every [[old-slug]] outside
// Markdown, but a [[ that starts a line of a .toml or .lock file, which is
// TOML; and, for a todo, the "until" of every exception in dev-method.json
// that names it. It leaves no alias. Then it lists every other place the old
// slug is still written as a word, for a person to look at: a mention that is
// not a citation may be about something else.
//
// It refuses, and changes nothing, when the new slug is not an anchor slug,
// when the document has no such heading, or when the new slug already names
// something: a rule, a todo, a quantity, a principle of the method, or a topic
// document. The links-resolve and slugs-resolve checks fail on any citation a
// rename missed.
//
// Exit 0: renamed. 1: refused. 2: wrong usage.

import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { dirname, join, relative, resolve, sep } from 'node:path';

// An anchor slug: two or more words of lowercase letters and digits, joined by
// single hyphens, starting with a letter, with no word only digits.
const ANCHOR = /^[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+$/;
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

const refuse = (why) => {
  process.stdout.write(`x refused, nothing changed: ${why}\n`);
  process.exit(1);
};

if (!ANCHOR.test(newSlug) || newSlug.length < 3 || newSlug.length > 40) {
  refuse(
    `"${newSlug}" is not a slug: two or more words of lowercase letters and digits, joined by single hyphens and starting with a letter, 3 to 40 characters, no word only digits`,
  );
}
if (!existsSync(documentPath)) refuse(`${document} does not exist`);
const headings = (text) => [...text.matchAll(/^## (\S+)[ \t]*\r?$/gm)].map((match) => match[1]);
if (!headings(readFileSync(documentPath, 'utf8')).includes(oldSlug)) refuse(`${document} has no heading "## ${oldSlug}"`);

// One namespace: the new slug may name nothing yet.
if (PRINCIPLES.includes(newSlug)) refuse(`${newSlug} is a principle of the method; a slug names one thing in the tree`);
const rulesDirectory = join(root, 'docs', 'rules');
const topics = existsSync(rulesDirectory) ? readdirSync(rulesDirectory).filter((file) => file.endsWith('.md')) : [];
if (topics.includes(`${newSlug}.md`)) refuse(`docs/rules/${newSlug}.md is a topic document of that name; a slug names one thing in the tree`);
const registers = [...topics.map((file) => join(rulesDirectory, file)), join(root, 'docs', 'todo.md'), join(root, 'docs', 'quantities.md')];
for (const path of registers.filter((each) => existsSync(each))) {
  if (headings(readFileSync(path, 'utf8')).includes(newSlug)) {
    refuse(`${posix(relative(root, path))} already has "## ${newSlug}"; a slug names one thing in the tree`);
  }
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
const isText = (bytes) => bytes.length <= 2 * 1024 * 1024 && !bytes.subarray(0, 8000).includes(0);

const changed = [];
const files = sourceFiles(root);
for (const path of files) {
  const bytes = readFileSync(path);
  if (!isText(bytes)) continue;
  const text = bytes.toString('utf8');
  let count = 0;
  let next = text;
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
    if (path === documentPath) {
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
    if (posix(relative(root, path)) === 'dev-method.json' && document === 'docs/todo.md') {
      next = next.replace(new RegExp(`("until"\\s*:\\s*")${escaped}(")`, 'g'), (whole, before, after) => {
        count += 1;
        return `${before}${newSlug}${after}`;
      });
    }
  }
  if (next !== text) {
    writeFileSync(path, next);
    changed.push(`${posix(relative(root, path))} (${count})`);
  }
}

process.stdout.write(`ok ${document}: ${oldSlug} -> ${newSlug}\n`);
for (const line of changed) process.stdout.write(`  rewrote ${line}\n`);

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
