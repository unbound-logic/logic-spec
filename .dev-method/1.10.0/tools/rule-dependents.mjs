#!/usr/bin/env node
// Lists the rules that depend on a rule, so that a change to it can confirm
// each one. From a project's root:
//
//   node .dev-method/1.10.0/tools/rule-dependents.mjs <rule-slug> [--root <dir>]
//   node .dev-method/1.10.0/tools/rule-dependents.mjs --changed-since <git-ref> [--root <dir>]
//
// A rule depends on another when a result it claims is realized by a
// mechanism the other governs. It says so in its own section of its topic
// document in docs/rules/, one line for each rule it depends on:
//
//   **Depends on:** [other-rule-slug](other-topic.md#other-rule-slug) (what this rule relies on it for)
//
// The rule-dependencies check holds the form of that line, reading it as this
// tool does. Nothing writes the reverse; this tool computes it.
//
// With a slug, it prints every rule whose **Depends on:** line links that
// slug, with its topic document, its line and what it relies on.
//
// With --changed-since, it compares the topic documents at <git-ref> with the
// working tree, and finds every rule whose section changed or was deleted.
// For each, it prints the rules that depend on it now, in the same form, and
// those that did at <git-ref> and no longer do. On a pull request, give it
// the commit the branch started from:
//
//   node .dev-method/1.10.0/tools/rule-dependents.mjs --changed-since "$(git merge-base origin/main HEAD)"
//
// It lists, and never judges: whether each dependent still holds is for the
// pull request to say. It sees only dependencies that are declared.
//
// Exit 0 whatever it lists. 2: wrong usage, or the tree or git could not be read.

import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync, readdirSync, statSync } from 'node:fs';
import { join, posix as linkPath, resolve } from 'node:path';

const USAGE = 'usage: node .dev-method/<version>/tools/rule-dependents.mjs <rule-slug> | --changed-since <git-ref> [--root <dir>]';
const SLUG = /^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$/;
// The same reading as the rule-dependencies check's, in checks/run.mjs.
const DEPENDS_ON = '**Depends on:**';
const INLINE_LINK = /\[([^\]\r\n]*)\]\(([^()\s]*)\)/g;

const stop = (problem) => {
  process.stderr.write(`rule-dependents: ${problem}\n`);
  process.exit(2);
};

const args = process.argv.slice(2);
let root = process.cwd();
let since;
const rest = [];
for (let index = 0; index < args.length; index += 1) {
  const arg = args[index];
  if (arg === '--root' || arg === '--changed-since') {
    const value = args[index + 1];
    if (value === undefined || value === '') stop(`${arg} needs a value\n${USAGE}`);
    if (arg === '--root') root = value;
    else since = value;
    index += 1;
  } else if (arg.startsWith('--')) {
    stop(`unknown option ${arg}\n${USAGE}`);
  } else {
    rest.push(arg);
  }
}
if (since === undefined ? rest.length !== 1 : rest.length !== 0) stop(USAGE);
if (since === undefined && !SLUG.test(rest[0])) stop(`"${rest[0]}" is not a slug\n${USAGE}`);
root = resolve(root);
if (!existsSync(root) || !statSync(root).isDirectory()) stop(`${root} is no directory`);

const say = (line) => process.stdout.write(`${line}\n`);
const count = (n, one, many) => `${n} ${n === 1 ? one : many}`;

// --- Reading topic documents ---------------------------------------------------

// A topic document's lines, as the rule-dependencies check reads them: a line
// that starts "## " opens a rule's section, which runs to the next such line.
// A line in an HTML comment or a fenced code block is not shown.
function topicLines(text) {
  const lines = [];
  let rule;
  let comment = false;
  let fence;
  text.split(/\r?\n/).forEach((line, index) => {
    const heading = !comment && line.startsWith('## ');
    if (heading) rule = /^## (\S*)/.exec(line)[1];
    let shown = false;
    if (comment) {
      if (line.includes('-->')) comment = false;
    } else if (fence !== undefined) {
      if (fence.test(line)) fence = undefined;
    } else {
      const opens = /^ {0,3}(`{3,}|~{3,})/.exec(line);
      if (opens !== null) {
        fence = new RegExp(`^ {0,3}${opens[1][0]}{${opens[1].length},}[ \\t]*$`);
      } else {
        const open = line.lastIndexOf('<!--');
        comment = open !== -1 && !line.includes('-->', open + 4);
        shown = !line.startsWith('<!--');
      }
    }
    const visible = shown ? line.replace(/<!--.*?-->/g, '').replace(/<!--.*$/, '') : '';
    lines.push({ number: index + 1, raw: line, text: visible, rule, heading, shown });
  });
  return lines;
}

// One topic document: its rules, each with its heading's line and the text of
// its section, and its dependencies. A slug's first heading is its rule.
// { rules: Map(slug -> { file, line, section }), dependencies: [{ rule, file, line, slugs, named }] }
function readTopic(path, text) {
  const rules = new Map();
  const dependencies = [];
  const sections = new Map();
  let section;
  for (const { number, raw, text: shownText, rule, heading, shown } of topicLines(text)) {
    if (heading) {
      section = sections.has(rule) ? [] : sections.set(rule, []).get(rule);
      if (!rules.has(rule)) rules.set(rule, { file: path, line: number });
      continue;
    }
    if (rule === undefined) continue;
    section.push(raw);
    if (!shown || !shownText.startsWith(DEPENDS_ON)) continue;
    const links = [...shownText.matchAll(INLINE_LINK)];
    // Every link's anchor, so a line the check refuses is still listed.
    const slugs = links.map((link) => link[2].slice(link[2].indexOf('#') + 1)).filter((each, index) => links[index][2].includes('#'));
    const last = links.at(-1);
    const after = last === undefined ? '' : shownText.slice(last.index + last[0].length);
    const named = /^[ \t]+\((.*)\)[ \t]*$/.exec(after)?.[1].trim();
    dependencies.push({ rule, file: path, line: number, slugs, named: named === undefined || named === '' ? undefined : named });
  }
  for (const [rule, lines] of sections) {
    while (lines.length > 0 && lines.at(-1).trim() === '') lines.pop();
    rules.get(rule).section = lines.join('\n');
  }
  return { rules, dependencies };
}

// Every topic document of a tree, read: { rules: Map, dependencies: [] }.
function readTopics(documents) {
  const rules = new Map();
  const dependencies = [];
  for (const [path, text] of documents) {
    const topic = readTopic(path, text);
    for (const [slug, rule] of topic.rules) if (!rules.has(slug)) rules.set(slug, rule);
    dependencies.push(...topic.dependencies);
  }
  return { rules, dependencies };
}

// The topic documents in the working tree: [[path, text]].
function workingTree() {
  const directory = join(root, 'docs', 'rules');
  if (!existsSync(directory)) return [];
  try {
    return readdirSync(directory, { withFileTypes: true })
      .filter((entry) => entry.isFile() && entry.name.endsWith('.md'))
      .map((entry) => entry.name)
      .sort()
      .map((name) => [`docs/rules/${name}`, readFileSync(join(directory, name), 'utf8')]);
  } catch (error) {
    stop(`docs/rules/ could not be read: ${error.message}`);
  }
  return [];
}

function git(gitArgs) {
  const result = spawnSync('git', ['-C', root, ...gitArgs], {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    env: { ...process.env, LC_ALL: 'C' },
  });
  if (result.error !== undefined) stop(`git cannot be run: ${result.error.code ?? result.error.message}`);
  if (result.status !== 0) stop(`git ${gitArgs[0]} failed: ${result.stderr.trim().split(/\r?\n/)[0] || `exit ${result.status}`}`);
  return result.stdout;
}

// The topic documents at a commit: [[path, text]].
function atCommit(commit) {
  const documents = [];
  for (const entry of git(['ls-tree', '-z', commit, '--', 'docs/rules/']).split('\0')) {
    const match = /^\d+ blob ([0-9a-f]+)\t(.+)$/.exec(entry);
    if (match === null) continue;
    const name = match[2].slice(match[2].lastIndexOf('/') + 1);
    if (!name.endsWith('.md')) continue;
    documents.push([`docs/rules/${name}`, git(['cat-file', 'blob', match[1]])]);
  }
  return documents.sort((a, b) => (a[0] < b[0] ? -1 : 1));
}

// --- Listing ---------------------------------------------------------------------

const dependentLine = (dependency, suffix = '') =>
  `${dependency.rule}, ${dependency.file}:${dependency.line}${suffix} (${dependency.named ?? 'names nothing it relies on'})`;

// The dependencies whose link names a slug, one for each rule that depends.
function dependentsOf(slug, dependencies) {
  const found = new Map();
  for (const dependency of dependencies) {
    if (dependency.slugs.includes(slug) && !found.has(dependency.rule)) found.set(dependency.rule, dependency);
  }
  return [...found.values()];
}

const NOT_SEEN = '! only declared dependencies are listed: a rule that relies on one of these and has no **Depends on:** line for it is not';

const now = readTopics(workingTree());

if (since === undefined) {
  const slug = rest[0];
  const rule = now.rules.get(slug);
  const dependents = dependentsOf(slug, now.dependencies);
  const where = rule === undefined ? `${slug}, which no topic document in docs/rules/ has` : `${slug}, ${rule.file}:${rule.line}`;
  say(`${where}: ${dependents.length === 0 ? 'no rule depends on it' : `${count(dependents.length, 'rule depends', 'rules depend')} on it`}`);
  for (const dependency of dependents) say(`- ${dependentLine(dependency)}`);
  say(NOT_SEEN);
  process.exit(0);
}

git(['rev-parse', '--is-inside-work-tree']);
const verified = spawnSync('git', ['-C', root, 'rev-parse', '--verify', '--quiet', '--end-of-options', `${since}^{commit}`], { encoding: 'utf8' });
if (verified.error !== undefined || verified.status !== 0) stop(`${since} names no commit here`);
const then = readTopics(atCommit(verified.stdout.trim()));

const changed = [];
for (const [slug, old] of then.rules) {
  const current = now.rules.get(slug);
  if (current === undefined) changed.push({ slug, how: 'deleted', where: `was ${old.file}:${old.line} at ${since}` });
  else if (current.file !== old.file || current.section !== old.section) {
    changed.push({ slug, how: 'changed', where: current.file === old.file ? `${current.file}:${current.line}` : `${current.file}:${current.line}, was ${old.file}` });
  }
}

if (changed.length === 0) {
  say(`no rule in docs/rules/ changed or was deleted since ${since}`);
  process.exit(0);
}
const deleted = changed.filter((each) => each.how === 'deleted').length;
say(`${count(changed.length, 'rule', 'rules')} in docs/rules/ changed or deleted since ${since}: ${changed.length - deleted} changed, ${deleted} deleted`);
for (const { slug, how, where } of changed) {
  const dependents = dependentsOf(slug, now.dependencies);
  const stillThere = new Set(dependents.map((each) => each.rule));
  const before = dependentsOf(slug, then.dependencies).filter((each) => !stillThere.has(each.rule));
  const did = before.length === 0 ? '' : `; ${count(before.length, 'more', 'more')} did at ${since}`;
  say(`- ${slug}, ${how}, ${where}: ${dependents.length === 0 ? 'no rule depends on it' : `${count(dependents.length, 'rule depends', 'rules depend')} on it`}${did}`);
  for (const dependency of dependents) say(`  - ${dependentLine(dependency)}`);
  for (const dependency of before) say(`  - ${dependentLine(dependency, ` at ${since}, and it links ${slug} no longer`)}`);
}
say(NOT_SEEN);
