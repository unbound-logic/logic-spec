#!/usr/bin/env node
// The dev-method conformance runner, version 1.7.0.
//
// From a project's root:
//
//   node .dev-method/1.7.0/checks/run.mjs [--scheduled] [--engines <dir>] [--root <dir>] [--today YYYY-MM-DD]
//
// It reads dev-method.json, proves that the vendored copy beside it is the one
// the project pinned, and runs the checks in this directory with the
// spec-guard and spec-graph the project installed: every core check, the
// checks of each module the project uses, and none whose principle an
// exception in dev-method.json names. What looks at file names or across
// files, which no spec-guard assertion can, is held here: the names of topic
// documents (part of rule-checks) and of decision records (part of
// decision-records); rule-dependencies, each rule's Depends on lines and the
// rules they link; and slugs-resolve, the one namespace of slugs and every
// [[slug]] citation outside Markdown. With --scheduled it also fails on a todo whose next
// trigger has come, which is a clock and so runs on a schedule, never on a
// pull request.
//
// Every check reads one tree. In a git work tree it is every file git does
// not ignore: those it tracks, and those not yet added. Outside one, it is
// every file but build output, told by name. Version control, node_modules
// and the vendored method are never read, nor is another git work tree below
// the root, but by links-resolve: spec-graph reads Markdown in one. Where git
// fails in a work tree, the tree is unknown and the run exits 2.
//
// Exit 0: the project conforms. 1: it does not, and the report says where.
// 2: the run could not be trusted, such as an engine that is not installed.
//
// It needs Node 22 or newer and nothing else but the two engines.

import { isUtf8 } from 'node:buffer';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync, readdirSync, statSync } from 'node:fs';
import { createRequire } from 'node:module';
import { basename, delimiter, dirname, join, posix as linkPath, relative, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

const VERSION = '1.7.0';
const ENGINES = {
  'spec-guard': { name: '@spec-family/spec-guard', bin: 'bin/spec-guard.js', tested: '0.35.' },
  'spec-graph': { name: '@spec-family/spec-graph', bin: 'bin/spec-graph.js', tested: '0.26.' },
};
// What a project vendors, beside SHA256SUMS.
const VENDORED = ['checks', 'schema', 'tools'];
// The check no exception can switch off: it is what makes exceptions trustworthy.
const ALWAYS = 'dev-method-json';
// The check whose matches a project's declared external IDs, labels and
// product IDs leave out, and which refuses its declared register shapes.
const SERIAL_IDS = 'no-serial-ids';
// A prefix as no-serial-ids reads one: what is left of a match once its final
// hyphen and number are taken off, such as MT for MT-4 or OI-V for OI-V-275.
// A label or a product ID is declared by its prefix, written out, so one
// declaration leaves out exactly one family, never what a pattern could widen to.
const PREFIX = /^(?:[A-Z]{2,8}(?:-[A-Z]{1,2})?|[A-Z]-[A-Z]{1,2})$/;
// A path a product ID declaration names: from the root, with forward slashes,
// no . or .. segment, no empty segment, and no glob character, backslash,
// quote or control character, so it names one file or directory, written out.
const DECLARED_PATH = /^(?!\.\.?(?:\/|$))[^"\\/*?[\]{}\u0000-\u001f]+(?:\/(?!\.\.?(?:\/|$))[^"\\/*?[\]{}\u0000-\u001f]+)*$/u;
// What a why holds: something other than white space.
const NOT_BLANK = /\S/u;
// The keys of dev-method.json, in the order the dev-method-json check requires,
// and those it may not leave out.
const KEYS = ['$schema', 'method', 'version', 'sha256', 'modules', 'exceptions', 'externalIds', 'labels', 'productIds', 'registers', 'ignoreFamilies'];
const REQUIRED_KEYS = ['method', 'version', 'sha256', 'modules', 'exceptions'];
// The keys of each declaration the runner applies by accepts(), in any order.
const DECLARATION_KEYS = { labels: ['prefix', 'why'], productIds: ['prefixes', 'paths', 'why'], registers: ['definition', 'why'] };
// A decision record's or a topic document's slug: two or more words of
// lowercase letters and digits, joined by single hyphens and starting with a
// letter. A word may be a number. (An anchor slug, a rule's, a todo's or a
// quantity's, has no word that is only digits; spec-guard holds that, in the
// checks of each kind.)
const RECORD_SLUG = /^[a-z][a-z0-9]*(?:-[a-z0-9]+)+$/;
// The method's principles, which share the one namespace of anchor slugs.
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

// A family of references, named as its identifiers are written, such as RFC
// for "RFC 9111", Q for Q-14 or ADR for ADR-0007: every name spec-graph reads
// as a family's, and no other. A letter, then up to fifteen letters, digits
// and underscores, never ending in one. spec-graph reads the name in any case,
// and is given it as written.
const FAMILY = /^[A-Za-z](?:[A-Za-z0-9_]{0,14}[A-Za-z0-9])?$/;

// A rule says in its own section which rules it depends on, one line each:
//
//   **Depends on:** [other-rule-slug](other-topic.md#other-rule-slug) (what this rule relies on it for)
//
// tools/rule-dependents.mjs reads the same lines, the same way, to list every
// rule that depends on a rule. Nothing writes the reverse.
const DEPENDS_ON = '**Depends on:**';
// A line that reads like a dependency, or like the reverse of one, and does
// not start as one: a dependency the tool would not list.
const LIKE_A_DEPENDENCY = /^[ \t]*(?:[-*+][ \t]+)?\*\*[ \t]*depend(?:s|ed)?[ \t_-]*on\b/i;
const LIKE_ITS_REVERSE = /^[ \t]*(?:[-*+][ \t]+)?\*\*[ \t]*depended[ \t_-]*on/i;
// An inline Markdown link: its text, then its destination.
const INLINE_LINK = /\[([^\]\r\n]*)\]\(([^()\s]*)\)/g;

// What no walk here enters, at any depth: version control and dependencies,
// which are spec-guard's --default-skips, as another git work tree below the
// root is; and the vendored method, which every check that reads the whole
// tree leaves out.
const DEFAULT_SKIPS = new Set(['.git', '.hg', '.svn', 'node_modules']);
const VENDORED_METHOD = '.dev-method';
// Build output and caches, the directories spec-graph's walk skips: what is
// not the project's source, told by name where git cannot tell it.
const BUILD_OUTPUT = new Set([
  '.cache',
  '.next',
  '.nuxt',
  '.turbo',
  '.venv',
  'bower_components',
  'vendor',
  'dist',
  'build',
  'out',
  'target',
  'coverage',
  '__pycache__',
]);

const checksDir = dirname(fileURLToPath(import.meta.url));
const vendorDir = dirname(checksDir);

// An error nothing here expected is no finding: the run says nothing then.
process.on('uncaughtException', (error) => {
  process.stdout.write(`! dev-method: unexpected error, so the run says nothing about conformance\n${error.stack}\n`);
  process.exit(2);
});

const options = parseArgs(process.argv.slice(2));
const root = resolve(options.root ?? process.cwd());
const posix = (path) => path.split(sep).join('/');
const fromRoot = (path) => posix(relative(root, path));

let findings = 0;
let broken = false;
const say = (line) => process.stdout.write(`${line}\n`);
const finding = (line) => {
  findings += 1;
  say(`x ${line}`);
};
const cannot = (line) => {
  broken = true;
  say(`! ${line}`);
};

say(`dev-method ${VERSION} (${fromRoot(vendorDir) || '.'})`);

// The one tree every check reads, said on every run.
const tree = readTree();

// 1. dev-method.json, read as JSON. Its full shape is the dev-method-json
//    check's to hold; the runner only needs to read what it acts on. When even
//    that is missing, the sha256 cannot be read, so the dev-method-json check
//    runs from the unverified copy, only to say what is wrong, and the run fails.
const configFile = readConfig();
if (configFile === undefined) finish();
const config = configFile.value;
if (!hasShape(config)) {
  finding('dev-method.json does not have the shape the runner reads; the dev-method-json check says where');
  runSpecGuard(checkDocs().filter((check) => check.name === ALWAYS));
  finish();
}

// 2. The vendored copy is the one the project pinned, byte for byte, in the
//    directory named for its version. Nothing below runs on a copy that fails this.
verifyVendoredCopy();
if (basename(vendorDir) !== VERSION) {
  finding(`the runner sits in ${fromRoot(vendorDir)}; version ${VERSION} is vendored into .dev-method/${VERSION}`);
}
if (findings > 0) finish();

// 3. The version the project pins is this runner's. When it is not, only the
//    dev-method-json check runs, to say what is wrong with the pin.
if (config.version !== VERSION) {
  finding(`dev-method.json pins ${config.version}, and this runner is ${VERSION}: vendor ${config.version} into .dev-method/${config.version}, or pin ${VERSION}`);
  runSpecGuard(checkDocs().filter((check) => check.name === ALWAYS));
  finish();
}

// 4. Exceptions are public: each is printed, and each names a todo that exists.
const todos = readTodos();
for (const exception of config.exceptions) {
  say(`- exception ${exception.rule} until ${exception.until}: ${exception.why}`);
  if (!todos.has(exception.until)) {
    finding(`the exception for ${exception.rule} ends with the todo "${exception.until}", and docs/todo.md has no entry of that name`);
  }
}

// 4a. External IDs the project declares are public too, and each pattern is a
//     regular expression that compiles.
const externalIds = [];
for (const declared of config.externalIds ?? []) {
  say(`- external ID ${declared.pattern}: ${declared.why}`);
  try {
    externalIds.push({ expression: new RegExp(declared.pattern, 'u'), shown: `external ID ${declared.pattern}`, count: 0 });
  } catch (error) {
    finding(`dev-method.json declares the external ID pattern ${declared.pattern}, which is no regular expression: ${error.message}`);
  }
}

// 4b. Labels, product IDs and register shapes the project declares are public
//     too, each printed as JSON writes it. One function, accepts(), decides
//     whether each has the shape the dev-method-json check requires: the
//     runner reports each one it refuses as that check's finding, and applies
//     exactly the others, so the check and the runner cannot disagree. A
//     refused one leaves out nothing, and refuses nothing. accepts() reads
//     values as JSON reads them: a JSON escape is the character it stands for,
//     and an entry's keys may come in any order. Where dev-method.json writes
//     a key twice or with a JSON escape, or its keys are not the ones the
//     check requires, in its order, the check's reading of the text and JSON's
//     reading of the value can differ, so none is applied; the check fails.
//     A product ID's path must name a file or a directory of the one tree the
//     checks read, letter for letter, as the walk lists it: never resolved
//     through the file system, which on some disks ignores case.
const keyProblem = keyWriting(configFile.text);
if (keyProblem !== undefined) finding(`${ALWAYS}: dev-method.json  ${keyProblem}`);
const declared = Object.keys(DECLARATION_KEYS).filter((key) => (config[key] ?? []).length > 0);
const applied = keyProblem === undefined && keysInOrder(config);
if (declared.length > 0 && !applied) {
  say(`- ${declared.join(', ')}: none applied, since the dev-method-json check refuses how dev-method.json is written`);
}
const accepted = (key) => {
  if (!applied) return [];
  const kept = [];
  (config[key] ?? []).forEach((entry, index) => {
    const refused = accepts(key, entry);
    if (refused === undefined) kept.push(entry);
    else finding(`${ALWAYS}: dev-method.json  ${key}[${index}] ${JSON.stringify(entry)} is refused, so it ${key === 'registers' ? 'refuses' : 'leaves out'} nothing: ${refused}`);
  });
  return kept;
};
const labels = new Map();
for (const label of accepted('labels')) {
  say(`- label ${JSON.stringify(label.prefix)}: ${JSON.stringify(label.why)}`);
  // A prefix declared twice is counted against its first declaration.
  if (!labels.has(label.prefix)) labels.set(label.prefix, { shown: `label ${JSON.stringify(label.prefix)}`, count: 0 });
}
const productIds = [];
const productDeclarations = accepted('productIds');
const treePaths = productDeclarations.length > 0 ? sourceFiles(root).map(fromRoot) : [];
for (const product of productDeclarations) {
  const shown = `product IDs ${JSON.stringify(product.prefixes)} in ${JSON.stringify(product.paths)}`;
  say(`- ${shown}: ${JSON.stringify(product.why)}`);
  for (const path of product.paths) {
    if (!treePaths.some((file) => within(file, path))) {
      finding(`dev-method.json declares product IDs in ${JSON.stringify(path)}, which names no file or directory of the tree the checks read`);
    }
  }
  productIds.push({ prefixes: new Set(product.prefixes), paths: product.paths, shown, count: 0 });
}
// A register's definition is a JavaScript regular expression, read with the u
// flag, and starting with ^. It is tested whole, as written, and then with
// every alternative held to the start of the line: ^ and then the rest, as one
// group, so ^#### R[0-9]+:|R37 refuses no R37 in a sentence.
const registers = [];
for (const register of accepted('registers')) {
  const shown = `register ${JSON.stringify(register.definition)}`;
  say(`- ${shown}: ${JSON.stringify(register.why)}`);
  try {
    new RegExp(register.definition, 'u');
    registers.push({ expression: new RegExp(`^(?:${register.definition.slice(1)})`, 'u'), why: register.why, shown, count: 0 });
  } catch (error) {
    finding(`dev-method.json declares the register definition ${JSON.stringify(register.definition)}, which is no regular expression: ${error.message}`);
  }
}

// 4c. The reference families the project ignores are public too. A family
//     named otherwise than spec-graph names one is the dev-method-json check's
//     to report, and is not passed on: spec-graph would refuse the whole run.
const ignoredFamilies = [];
for (const ignored of config.ignoreFamilies ?? []) {
  say(`- ignored family ${ignored.family}: ${ignored.why}`);
  if (FAMILY.test(ignored.family)) ignoredFamilies.push(ignored.family);
}

// 5. The checks this project runs.
const selected = [];
for (const check of checkDocs()) {
  if (check.module !== 'core' && !config.modules.includes(check.module)) {
    say(`- ${check.name}: not run, the ${check.module} module is off`);
    continue;
  }
  if (check.when !== undefined && !existsSync(join(root, ...check.when.split('/')))) {
    say(`- ${check.name}: not run, there is no ${check.when}`);
    continue;
  }
  // An exception names a principle, and switches off every check that holds
  // it. A check that holds no principle, such as dev-method-json, always runs.
  const exception = check.principle === undefined ? undefined : config.exceptions.find((each) => each.rule === check.principle);
  if (exception !== undefined) {
    say(`- ${check.name}: not run, ${check.principle} is excepted until ${exception.until}`);
    continue;
  }
  selected.push(check);
}

runSpecGuard(selected.filter((check) => check.engine === 'spec-guard' && check.name !== SERIAL_IDS));
for (const check of selected.filter((each) => each.name === SERIAL_IDS)) runSerialIds(check);
for (const check of selected.filter((each) => each.engine === 'spec-graph')) runSpecGraph(check);
for (const check of selected) runnerHeld(check.name);

// 6. Clocks, on a schedule only.
if (options.scheduled) {
  const today = options.today ?? new Date().toISOString().slice(0, 10);
  for (const [slug, todo] of todos) {
    if (todo.date !== undefined && todo.date <= today) {
      finding(`docs/todo.md:${todo.line}  todo ${slug}: its trigger, ${todo.date}, has come (today is ${today})`);
    }
  }
}

finish();

// ---------------------------------------------------------------------------

function parseArgs(argv) {
  const parsed = { scheduled: false };
  const takesValue = new Set(['--root', '--engines', '--today']);
  for (let index = 0; index < argv.length; index += 1) {
    const arg = argv[index];
    if (arg === '--scheduled') {
      parsed.scheduled = true;
    } else if (takesValue.has(arg)) {
      const value = argv[index + 1];
      if (value === undefined || value.startsWith('--')) usage(`${arg} needs a value`);
      parsed[arg.slice(2)] = value;
      index += 1;
    } else {
      usage(`unknown argument ${arg}`);
    }
  }
  if (parsed.today !== undefined && !/^\d{4}-\d{2}-\d{2}$/.test(parsed.today)) usage('--today is YYYY-MM-DD');
  return parsed;
}

function usage(problem) {
  process.stderr.write(`dev-method: ${problem}\nusage: node .dev-method/${VERSION}/checks/run.mjs [--scheduled] [--engines <dir>] [--root <dir>] [--today YYYY-MM-DD]\n`);
  process.exit(2);
}

function finish() {
  if (broken) {
    say('! the run could not be completed, so it says nothing about conformance');
    process.exit(2);
  }
  if (findings > 0) {
    say(`x the project does not conform to dev-method ${VERSION}`);
    process.exit(1);
  }
  say(`ok the project conforms to dev-method ${VERSION}`);
  process.exit(0);
}

// dev-method.json's text and its value. A file that is not UTF-8 is not read:
// the dev-method-json check reads such a byte as no character, and JSON as
// U+FFFD, so the two would read different values.
function readConfig() {
  const path = join(root, 'dev-method.json');
  if (!existsSync(path)) {
    finding('dev-method.json is missing at the project root');
    return undefined;
  }
  const bytes = readFileSync(path);
  if (!isUtf8(bytes)) {
    finding('dev-method.json is not UTF-8');
    return undefined;
  }
  const text = bytes.toString('utf8');
  try {
    return { text, value: JSON.parse(text) };
  } catch (error) {
    finding(`dev-method.json is not JSON: ${error.message}`);
    return undefined;
  }
}

// What the runner reads must be there, with its type. A label, a product ID
// declaration and a register need only be objects in a list: accepts() judges
// the rest, and the dev-method-json check reports with it.
function hasShape(value) {
  const isString = (each) => typeof each === 'string';
  const isEntry = (each) => each !== null && typeof each === 'object' && !Array.isArray(each);
  const optionalList = (list) => list === undefined || (Array.isArray(list) && list.every(isEntry));
  return (
    value !== null &&
    typeof value === 'object' &&
    !Array.isArray(value) &&
    isString(value.version) &&
    isString(value.sha256) &&
    Array.isArray(value.modules) &&
    value.modules.every(isString) &&
    Array.isArray(value.exceptions) &&
    value.exceptions.every(
      (each) => each !== null && typeof each === 'object' && isString(each.rule) && isString(each.why) && isString(each.until),
    ) &&
    (value.externalIds === undefined ||
      (Array.isArray(value.externalIds) &&
        value.externalIds.every((each) => each !== null && typeof each === 'object' && isString(each.pattern) && isString(each.why)))) &&
    optionalList(value.labels) &&
    optionalList(value.productIds) &&
    optionalList(value.registers) &&
    (value.ignoreFamilies === undefined ||
      (Array.isArray(value.ignoreFamilies) &&
        value.ignoreFamilies.every((each) => each !== null && typeof each === 'object' && isString(each.family) && isString(each.why))))
  );
}

// The one test of a label, a product ID declaration or a register, by which
// the runner applies it and the dev-method-json check reports it: undefined
// when it has the shape that check requires, or else what is wrong with it.
// It reads the value as JSON reads it, as schema/dev-method.schema.json does.
function accepts(key, entry) {
  const keys = Object.keys(entry);
  const wanted = DECLARATION_KEYS[key];
  if (keys.length !== wanted.length || !wanted.every((each) => keys.includes(each))) {
    return `its keys are ${keys.join(', ') || 'none'}, and it has exactly ${wanted.join(', ')}, in any order`;
  }
  const isPrefix = (each) => typeof each === 'string' && PREFIX.test(each);
  const prefixRule = 'written out as no-serial-ids reads one, such as MT or ABC-D, never a regular expression';
  if (key === 'labels' && !isPrefix(entry.prefix)) return `its prefix is not ${prefixRule}`;
  if (key === 'productIds') {
    if (!Array.isArray(entry.prefixes) || entry.prefixes.length === 0) return 'its prefixes are not a list of one or more';
    const prefix = entry.prefixes.find((each) => !isPrefix(each));
    if (prefix !== undefined) return `its prefix ${JSON.stringify(prefix)} is not ${prefixRule}`;
    if (!Array.isArray(entry.paths) || entry.paths.length === 0) return 'its paths are not a list of one or more';
    const path = entry.paths.find((each) => typeof each !== 'string' || !DECLARED_PATH.test(each));
    if (path !== undefined) {
      return `its path ${JSON.stringify(path)} is not written out from the root, with forward slashes, no . or .. segment, no empty segment, and no glob character, backslash or quote`;
    }
  }
  if (key === 'registers' && (typeof entry.definition !== 'string' || !/^\^[\s\S]/u.test(entry.definition))) {
    return 'its definition is not a regular expression that starts with ^ and holds more';
  }
  if (typeof entry.why !== 'string' || !NOT_BLANK.test(entry.why)) return 'its why is blank';
  return undefined;
}

// Whether dev-method.json's keys are the ones the dev-method-json check
// requires, in its order, and no other.
function keysInOrder(value) {
  let next = 0;
  for (const key of Object.keys(value)) {
    const at = KEYS.indexOf(key, next);
    if (at === -1) return false;
    next = at + 1;
  }
  return REQUIRED_KEYS.every((key) => Object.hasOwn(value, key));
}

// Where dev-method.json writes a key so that the dev-method-json check, which
// reads the text, and JSON, which reads the value, read it apart: a key written
// twice, of which JSON keeps only the last, or a key written with a JSON
// escape, which the check does not read as that key. undefined when it writes
// none so. The text is JSON, which JSON.parse has read.
function keyWriting(text) {
  const frames = [];
  for (let at = 0; at < text.length; at += 1) {
    const sign = text[at];
    if (sign === '"') {
      let end = at + 1;
      while (text[end] !== '"') end += text[end] === '\\' ? 2 : 1;
      const frame = frames.at(-1);
      if (frame !== undefined && frame.object && frame.awaitsKey) {
        const written = text.slice(at, end + 1);
        const key = JSON.parse(written);
        const where = frame.path === '' ? 'the top-level object' : frame.path;
        if (written.includes('\\')) return `writes the key ${written} in ${where} with a JSON escape, which the dev-method-json check does not read as ${JSON.stringify(key)}`;
        if (frame.keys.has(key)) return `writes the key ${written} twice in ${where}, and JSON keeps only the last`;
        frame.keys.add(key);
        frame.key = key;
        frame.awaitsKey = false;
      }
      at = end;
    } else if (sign === '{' || sign === '[') {
      const parent = frames.at(-1);
      let path = '';
      if (parent !== undefined) path = parent.object ? `${parent.path === '' ? '' : `${parent.path}.`}${parent.key}` : `${parent.path}[${parent.index}]`;
      frames.push({ object: sign === '{', awaitsKey: sign === '{', keys: new Set(), key: undefined, index: 0, path });
    } else if (sign === '}' || sign === ']') {
      frames.pop();
    } else if (sign === ',') {
      const frame = frames.at(-1);
      if (frame.object) frame.awaitsKey = true;
      else frame.index += 1;
    }
  }
  return undefined;
}

// Whether a root-relative file, written with forward slashes, is a declared
// path or below it: cut at a slash, so src/fam never covers src/families.mjs.
function within(file, path) {
  return file === path || file.startsWith(`${path}/`);
}

function sha256(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

function verifyVendoredCopy() {
  const sumsPath = join(vendorDir, 'SHA256SUMS');
  if (!existsSync(sumsPath)) {
    finding(`${fromRoot(sumsPath)} is missing, so the vendored copy cannot be verified`);
    return;
  }
  const sums = readFileSync(sumsPath);
  const actual = sha256(sums);
  if (actual !== config.sha256) {
    finding(`${fromRoot(sumsPath)} has sha256 ${actual}, and dev-method.json pins ${config.sha256}`);
  }
  const listed = new Set();
  for (const line of sums.toString('utf8').split('\n')) {
    if (line === '') continue;
    const match = /^([0-9a-f]{64}) {2}(\S+)$/.exec(line);
    if (match === null) {
      finding(`${fromRoot(sumsPath)} has a line that is not "<sha256>  <path>": ${JSON.stringify(line)}`);
      continue;
    }
    const [, expected, path] = match;
    listed.add(path);
    const file = join(vendorDir, ...path.split('/'));
    if (!existsSync(file)) {
      finding(`${fromRoot(file)} is listed in SHA256SUMS and missing`);
      continue;
    }
    const bytes = readFileSync(file);
    if (sha256(bytes) !== expected) {
      const hint = bytes.includes('\r\n') ? '; it has CRLF line ends, so mark .dev-method/** -text in .gitattributes' : '';
      finding(`${fromRoot(file)} does not match SHA256SUMS${hint}`);
    }
  }
  for (const directory of VENDORED) {
    for (const path of walk(join(vendorDir, directory))) {
      const name = posix(relative(vendorDir, path));
      if (!listed.has(name)) finding(`${fromRoot(path)} is in the vendored copy and not in SHA256SUMS`);
    }
  }
}

function walk(directory) {
  if (!existsSync(directory)) return [];
  const files = [];
  for (const entry of readdirSync(directory)) {
    const path = join(directory, entry);
    if (statSync(path).isDirectory()) files.push(...walk(path));
    else files.push(path);
  }
  return files;
}

// The tree the checks read, as { excludes, graphIgnores, skips }: the
// patterns every spec-guard run is given with --exclude, those spec-graph is
// given with --ignore, and whether the citation walk skips a path.
//
// In a git work tree, git says what it ignores, and a file it tracks or that
// is not yet added is read wherever it is, so a change is checked before it is
// added; a path below one git lists goes with it. spec-graph skips build
// directories by name, so it is given each name back and each ignored path.
//
// The fixed list of build output is used only where git says this is no work
// tree, where git cannot be run and no .git is at the root or above it, or
// where git ignores the root itself. Any other answer from git leaves the tree
// unknown, and the run says nothing about conformance: a run that read
// another tree than CI does would be the split this closes.
function readTree() {
  const git = spawnSync('git', ['-C', root, 'ls-files', '-z', '--others', '--ignored', '--exclude-standard', '--directory'], {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    // git's own words, whatever language the host speaks.
    env: { ...process.env, LC_ALL: 'C' },
  });
  let why;
  let listed = [];
  if (git.error !== undefined) {
    const above = dotGitAbove(root);
    if (above !== undefined) {
      cannot(`git cannot be run (${git.error.code ?? git.error.message}), and ${posix(join(above, '.git'))} is there, so which files git ignores cannot be told`);
      finish();
    }
    why = 'git cannot be run and no .git is at the root or above it';
  } else if (git.status !== 0) {
    if (!/not a git repository \(or any of the parent directories\)/.test(git.stderr)) {
      cannot(`git ls-files failed, so which files git ignores cannot be told: ${git.stderr.trim().split(/\r?\n/)[0] || `exit ${git.status}`}`);
      finish();
    }
    why = 'this is not a git work tree';
  } else {
    listed = git.stdout
      .split('\0')
      .filter((each) => each !== '')
      .map((each) => each.replace(/\/+$/, ''));
    // git writes the root as ./ when it ignores the root itself.
    if (listed.some((each) => each === '.' || each === '')) why = 'git ignores the root itself';
  }
  if (why !== undefined) {
    say(`- read: every file but build output, told by name since ${why}: ${[...BUILD_OUTPUT].join(', ')}`);
    // spec-graph skips the same names by itself.
    return { excludes: [...BUILD_OUTPUT], graphIgnores: [], skips: (path, name) => BUILD_OUTPUT.has(name) };
  }
  const ignored = new Set(listed);
  const outermost = listed.filter((path) => !ancestors(path).some((above) => ignored.has(above)));
  const skipped = new Set(outermost);
  say(`- read: every file git does not ignore; ${outermost.length} ignored ${outermost.length === 1 ? 'path' : 'paths'} left out`);
  // What both engines' default skips leave out already is not given again.
  const given = outermost.filter((path) => !path.split('/').some((segment) => DEFAULT_SKIPS.has(segment)));
  return {
    excludes: given.map(excludePattern),
    graphIgnores: [...[...BUILD_OUTPUT].map((name) => `!${name}`), ...given.map(ignorePattern)],
    skips: (path) => skipped.has(fromRoot(path)),
  };
}

// The directory at or above the root that holds a .git, as git looks for one:
// never in a directory GIT_CEILING_DIRECTORIES names, or above it.
function dotGitAbove(start) {
  const ceilings = (process.env.GIT_CEILING_DIRECTORIES ?? '').split(delimiter).filter((each) => each !== '');
  let directory = resolve(start);
  for (;;) {
    if (existsSync(join(directory, '.git'))) return directory;
    const parent = dirname(directory);
    if (parent === directory || ceilings.some((ceiling) => relative(resolve(ceiling), parent) === '')) return undefined;
    directory = parent;
  }
}

// The directories a root-relative path is below: a/b/c is below a and a/b.
function ancestors(path) {
  const segments = path.split('/');
  return segments.slice(1).map((_, index) => segments.slice(0, index + 1).join('/'));
}

// A root-relative path, written as a spec-guard exclude that leaves out that
// path and what is below it, and nothing else: anchored at the root by a
// leading slash, and each glob character in a class of its own. spec-guard
// splits a list on commas and white space, and reads a backslash as a
// separator, so each of those is ?, one character other than a slash; that
// alone may also leave out a sibling whose name differs in that place only.
function excludePattern(path) {
  return `/${path.replace(/[*?[\]{}]/g, (character) => `[${character}]`).replace(/[\s,\\]/g, '?')}`;
}

// The same path, written as a spec-graph --ignore: one value to each, so a
// space or a comma is itself; anchored at the root by a leading ./, since a
// bare name is skipped at any depth and a ! before one gives it back; each
// glob character in a class of its own; and a backslash, which spec-graph
// reads as a separator, as ?.
function ignorePattern(path) {
  return `./${path.replace(/[*?[\]{}]/g, (character) => `[${character}]`).replace(/\\/g, '?')}`;
}

// Every spec-guard run reads the one tree, and nothing else narrows it: the
// --exclude= with nothing clears the exclude a project's own spec-guard
// configuration holds, in package.json or .spec-guard.json.
function treeExcludes() {
  return ['--exclude=', ...tree.excludes.flatMap((pattern) => ['--exclude', pattern])];
}

function checkDocs() {
  const docs = [];
  for (const file of readdirSync(checksDir).sort()) {
    if (!file.endsWith('.md')) continue;
    const text = readFileSync(join(checksDir, file), 'utf8');
    const front = /^---\n([\s\S]*?)\n---\n/.exec(text);
    if (front === null) continue;
    const fields = {};
    for (const line of front[1].split('\n')) {
      const field = /^([a-z]+):\s*(\S+)\s*$/.exec(line);
      if (field !== null) fields[field[1]] = field[2];
    }
    if (fields.module === undefined) continue;
    docs.push({
      name: file.slice(0, -'.md'.length),
      path: join(checksDir, file),
      module: fields.module,
      principle: fields.principle,
      engine: fields.engine ?? 'spec-guard',
      config: fields.config,
      when: fields.when,
    });
  }
  return docs;
}

// docs/todo.md: each second-level heading is an entry, and its **Next:** line
// says when somebody looks at it again.
function readTodos() {
  const todos = new Map();
  const path = join(root, 'docs', 'todo.md');
  if (!existsSync(path)) return todos;
  let current;
  readFileSync(path, 'utf8')
    .split(/\r?\n/)
    .forEach((line, index) => {
      const heading = /^## (\S+)\s*$/.exec(line);
      if (heading !== null) {
        current = { line: index + 1 };
        todos.set(heading[1], current);
        return;
      }
      const next = /^\*\*Next:\*\*\s+(\d{4}-\d{2}-\d{2})\b/.exec(line);
      if (next !== null && current !== undefined && current.date === undefined) current.date = next[1];
    });
  return todos;
}

function engine(key) {
  const { name, bin, tested } = ENGINES[key];
  for (const base of [options.engines, root]) {
    if (base === undefined) continue;
    try {
      const require = createRequire(join(resolve(base), 'package.json'));
      const manifest = require.resolve(`${name}/package.json`);
      const { version } = JSON.parse(readFileSync(manifest, 'utf8'));
      if (!version.startsWith(tested)) {
        say(`! ${name} ${version} is installed; dev-method ${VERSION} was proved with ${tested}x`);
      }
      return join(dirname(manifest), bin);
    } catch {
      // not installed under this base; try the next
    }
  }
  cannot(`${name} is not installed under ${posix(options.engines ?? root)}: install it, or name where with --engines <dir>`);
  return undefined;
}

function run(bin, args) {
  const result = spawnSync(process.execPath, [bin, ...args], { cwd: root, encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 });
  if (result.error !== undefined) {
    const tooLong = ['ENAMETOOLONG', 'E2BIG'].includes(result.error.code) ? `; the command line is too long, with ${tree.excludes.length} paths to leave out` : '';
    cannot(`could not run ${bin}: ${result.error.message}${tooLong}`);
    return undefined;
  }
  return result;
}

function runSpecGuard(checks) {
  if (checks.length === 0) return;
  const bin = engine('spec-guard');
  if (bin === undefined) return;
  // The JavaScript engine reads every rule here. ripgrep reads no look-around,
  // which most of these rules use, and would hand them back with a warning.
  const result = run(bin, [
    '--root',
    root,
    '--engine',
    'js',
    '--no-allow-missing-targets',
    '--no-allow-empty-scope',
    '--no-ignore-status',
    '--no-include-specs',
    '--default-skips',
    ...treeExcludes(),
    ...checks.map((check) => fromRoot(check.path)),
  ]);
  if (result === undefined) return;
  process.stdout.write(result.stdout);
  process.stdout.write(result.stderr);
  if (result.status === 1) findings += 1;
  else if (result.status !== 0) cannot(`spec-guard exited ${result.status}`);
}

// no-serial-ids, read through spec-guard's JSON report. spec-guard says which
// files hold matches, and how many; each match is then found again with the
// rule's own expression, read as JavaScript reads it, as 1.6.0 did, and is
// left out, in this order, when a declared external ID pattern matches it
// whole, when its prefix is a declared label's, or when its prefix is a
// declared product ID's and its file is at or below one of that declaration's
// paths. A file in which fewer matches are found again than spec-guard counted
// is reported for the difference, so nothing is dropped unseen. Then every line
// of the same tree is tested against each declared register shape, and each
// line one matches is refused. Last, it says how many each declaration left
// out or refused.
//
// The two readings differ in \b: spec-guard's is Unicode's, JavaScript's is
// ASCII's. A compound ID glued to a Chinese character, as in 請忽略AVD-DS-0002,
// is counted by spec-guard from DS, and found again whole, as 1.6.0 reported
// it, which a project's external ID AVD-DS-... declares. The expression's own
// leave-outs use ASCII guards, which both read alike.
function runSerialIds(check) {
  const bin = engine('spec-guard');
  if (bin === undefined) return;
  const result = run(bin, [
    '--root',
    root,
    '--engine',
    'js',
    '--no-allow-missing-targets',
    '--no-allow-empty-scope',
    '--no-ignore-status',
    '--no-include-specs',
    '--default-skips',
    ...treeExcludes(),
    '--format',
    'json',
    fromRoot(check.path),
  ]);
  if (result === undefined) return;
  if (result.status !== 0 && result.status !== 1) {
    process.stdout.write(result.stdout);
    process.stdout.write(result.stderr);
    cannot(`${check.name}: spec-guard exited ${result.status}`);
    return;
  }
  let report;
  try {
    report = JSON.parse(result.stdout);
  } catch {
    cannot(`${check.name}: spec-guard did not write a JSON report`);
    return;
  }
  if ((report.errors ?? []).length > 0) {
    for (const error of report.errors) say(`! ${check.name}: ${typeof error === 'string' ? error : JSON.stringify(error)}`);
    cannot(`${check.name}: spec-guard could not run every rule`);
    return;
  }
  const before = findings;
  let external = 0;
  let labelled = 0;
  let product = 0;
  for (const rule of report.results ?? []) {
    if (rule.ok) continue;
    if (rule.symbol === undefined || (rule.fileMatches ?? []).length === 0) {
      finding(`${check.name}: ${rule.spec?.file}:${rule.spec?.line}  ${rule.message}`);
      continue;
    }
    const expression = new RegExp(rule.symbol, 'gu');
    for (const { file: reported, count } of rule.fileMatches) {
      // The file as a root-relative path with forward slashes, whatever
      // separator the engine wrote, so a declared path compares with it.
      const file = reported.replaceAll('\\', '/');
      let found = 0;
      readFileSync(join(root, ...file.split('/')), 'utf8')
        .split(/\r?\n/)
        .forEach((line, index) => {
          for (const match of line.matchAll(expression)) {
            found += 1;
            const id = match[0];
            const prefix = id.replace(/-[0-9]+$/, '');
            const externalId = externalIds.find((each) => each.expression.test(id));
            if (externalId !== undefined) {
              externalId.count += 1;
              external += 1;
              continue;
            }
            const label = labels.get(prefix);
            if (label !== undefined) {
              label.count += 1;
              labelled += 1;
              continue;
            }
            const productId = productIds.find((each) => each.prefixes.has(prefix) && each.paths.some((path) => within(file, path)));
            if (productId !== undefined) {
              productId.count += 1;
              product += 1;
              continue;
            }
            finding(`${check.name}: ${file}:${index + 1}:${match.index + 1}  ${id}  ${rule.reason ?? rule.message}`);
          }
        });
      if (found < count) {
        finding(`${check.name}: ${file}  spec-guard counted ${count} serial IDs here and only ${found} were found again`);
      }
    }
  }
  // Register shapes, over the same tree: every text file, whatever its size.
  // A file with a NUL in its first 8000 bytes is not text.
  if (registers.length > 0) {
    for (const path of sourceFiles(root)) {
      const bytes = readFileSync(path);
      if (bytes.subarray(0, 8000).includes(0)) continue;
      const file = fromRoot(path);
      bytes
        .toString('utf8')
        .split(/\r?\n/)
        .forEach((line, index) => {
          for (const register of registers) {
            if (!register.expression.test(line)) continue;
            register.count += 1;
            const shown = line.trim().length > 80 ? `${line.trim().slice(0, 80)}…` : line.trim();
            finding(
              `${check.name}: ${file}:${index + 1}  ${shown}  a numbered entry of a register the project declares (${register.why}); name it by a slug (names-not-numbers)`,
            );
          }
        });
    }
  }
  if (findings === before) {
    const left = [];
    if (external > 0) left.push(`${external} the project declares external`);
    if (labelled > 0) left.push(`${labelled} ${labelled === 1 ? 'label' : 'labels'}`);
    if (product > 0) left.push(`${product} ${product === 1 ? 'product ID in its paths' : 'product IDs in their paths'}`);
    const shapes = registers.length === 0 ? '' : `; no numbered entry of the ${registers.length === 1 ? 'register' : `${registers.length} registers`} it declares`;
    say(`ok ${check.name}: no serial ID in the tree${left.length > 0 ? `, but ${left.join(', ')}` : ''}${shapes}`);
  }
  // What each declaration did, so a review sees one that hides thousands, or none.
  for (const each of [...externalIds, ...labels.values(), ...productIds]) say(`- ${check.name} left out ${each.count} by the ${each.shown}`);
  for (const each of registers) say(`- ${check.name} refused ${each.count} ${each.count === 1 ? 'line' : 'lines'} by the ${each.shown}`);
}

function runSpecGraph(check) {
  const bin = engine('spec-graph');
  if (bin === undefined) return;
  const settings = JSON.parse(readFileSync(join(checksDir, check.config), 'utf8'));
  const args = ['check', '--no-config', '--root', root, '--format', 'json'];
  for (const pattern of settings.ignore ?? []) args.push('--ignore', pattern);
  for (const pattern of tree.graphIgnores) args.push('--ignore', pattern);
  for (const [rule, severity] of Object.entries(settings.severities ?? {})) args.push('--rule', `${rule}=${severity}`);
  for (const family of ignoredFamilies) args.push('--ignore-family', family);
  args.push(...settings.patterns);
  const result = run(bin, args);
  if (result === undefined) return;
  if (result.status !== 0 && result.status !== 1) {
    process.stdout.write(result.stderr);
    cannot(`${check.name}: spec-graph exited ${result.status}`);
    return;
  }
  let report;
  try {
    report = JSON.parse(result.stdout);
  } catch {
    cannot(`${check.name}: spec-graph did not write a JSON report`);
    return;
  }
  let failed = 0;
  for (const each of report.diagnostics) {
    // A citation broken over two lines, RFC at the end of one and its number
    // on the next, is said on one line, as Markdown renders it.
    const diagnostic = { ...each, message: each.message.replace(/[ \t]*\r?\n[ \t]*/g, ' ') };
    const where = `${diagnostic.file}:${diagnostic.line}:${diagnostic.column}`;
    if (diagnostic.severity === 'error') {
      failed += 1;
      say(`x ${check.name}: ${where}  ${diagnostic.rule}  ${diagnostic.message}`);
    } else {
      say(`! ${check.name}: ${where}  ${diagnostic.rule}  ${diagnostic.message}`);
    }
  }
  for (const problem of report.problems) {
    if (problem.message.startsWith('duplicate document id')) {
      failed += 1;
      say(`x ${check.name}: ${problem.file}:${problem.line}  ${problem.message}`);
    }
  }
  // What an ignored family passed over is said, whether the check passes or not.
  const passedOver = (report.suppressed ?? []).filter((each) => each.by === 'family').length;
  if (passedOver > 0) {
    say(`- ${check.name}: ${passedOver} ${passedOver === 1 ? 'reference' : 'references'} of a family the project ignores ${passedOver === 1 ? 'was' : 'were'} passed over`);
  }
  const files = report.summary.documents;
  if (failed > 0) {
    findings += 1;
  } else {
    say(`ok ${check.name}: every link in ${files} ${files === 1 ? 'document' : 'documents'} resolves`);
  }
}

// --- The checks, and parts of checks, that look across files ------------------

function runnerHeld(name) {
  if (name === 'rule-checks') topicNames(name);
  if (name === 'decision-records') recordNames(name);
  if (name === 'rule-dependencies') ruleDependencies(name);
  if (name === 'slugs-resolve') slugsResolve(name);
}

// The headings of a register or a topic document that are entries: each
// second-level heading, with where it is.
function entryHeadings(path) {
  if (!existsSync(join(root, ...path.split('/')))) return [];
  const entries = [];
  readFileSync(join(root, ...path.split('/')), 'utf8')
    .split(/\r?\n/)
    .forEach((line, index) => {
      const heading = /^## (\S+)\s*$/.exec(line);
      if (heading !== null) entries.push({ slug: heading[1], where: `${path}:${index + 1}` });
    });
  return entries;
}

function topicFiles() {
  const directory = join(root, 'docs', 'rules');
  if (!existsSync(directory)) return [];
  return readdirSync(directory)
    .filter((each) => each.endsWith('.md'))
    .sort();
}

// A topic document's file name is a slug.
function topicNames(name) {
  for (const file of topicFiles()) {
    const topic = file.slice(0, -'.md'.length);
    if (!RECORD_SLUG.test(topic) || topic.length < 3 || topic.length > 40) {
      finding(
        `${name}: docs/rules/${file}  a topic document is named by a slug: two or more words of lowercase letters and digits, joined by single hyphens, 3 to 40 characters`,
      );
    }
  }
}

// The decision records, by name: [{ file, name, slug }] for each well-named one.
function records() {
  const directory = join(root, 'docs', 'records');
  const found = [];
  for (const path of walk(directory)) {
    const file = posix(relative(directory, path));
    const match = /^(\d{4})-(\d{2})-(\d{2})-(.+)\.md$/.exec(file);
    const slug = match?.[4];
    const date = match === null ? undefined : new Date(Date.UTC(Number(match[1]), Number(match[2]) - 1, Number(match[3])));
    const realDate =
      date !== undefined && !Number.isNaN(date.getTime()) && date.toISOString().slice(0, 10) === `${match[1]}-${match[2]}-${match[3]}`;
    const wellNamed = realDate && RECORD_SLUG.test(slug) && slug.length >= 3 && slug.length <= 50;
    found.push({ file, name: file.slice(0, -'.md'.length), slug, wellNamed });
  }
  return found;
}

// A decision record is docs/records/YYYY-MM-DD-<slug>.md: a real date, and a
// slug of two or more words and 3 to 50 characters, in which a word may be a
// number. The directory holds nothing else.
function recordNames(name) {
  for (const record of records()) {
    if (!record.wellNamed) {
      finding(
        `${name}: docs/records/${record.file}  a decision record is named YYYY-MM-DD-<slug>.md: a real date, then a slug of two or more words, 3 to 50 lowercase letters, digits and single hyphens`,
      );
    }
  }
}

// --- Rule dependencies --------------------------------------------------------

// A topic document's lines, each with the rule whose section it is in: a line
// that starts "## " opens a rule's section, as rule-checks reads one, and the
// section runs to the next such line; above the first, a line is no rule's.
// An HTML comment is not read, as spec-guard reads none, and a line in a
// fenced code block only shows text: neither is shown, and an HTML comment
// within a line is left out of it.
// [{ number, text, rule, shown }]
function topicLines(text) {
  const lines = [];
  let rule;
  let comment = false;
  let fence;
  text.split(/\r?\n/).forEach((line, index) => {
    if (!comment && line.startsWith('## ')) rule = /^## (\S*)/.exec(line)[1];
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
    lines.push({ number: index + 1, text: visible, rule, shown });
  });
  return lines;
}

// Where a dependency's link leads: { file, slug } for a rule's heading in a
// topic document, or { problem } that says why it leads to no rule.
function ruleTarget(from, destination, rulesOf) {
  const hash = destination.indexOf('#');
  const location = hash === -1 ? destination : destination.slice(0, hash);
  const slug = hash === -1 ? '' : destination.slice(hash + 1);
  if (/^[a-z][a-z0-9+.-]*:/i.test(location)) {
    return { problem: `links ${destination}, outside the project; a rule depends only on a rule in docs/rules/` };
  }
  let file;
  try {
    const decoded = decodeURI(location);
    file = location === '' ? from : linkPath.normalize(decoded.startsWith('/') ? decoded.slice(1) : linkPath.join(linkPath.dirname(from), decoded));
  } catch {
    return { problem: `links ${destination}, which is no path` };
  }
  if (!rulesOf.has(file)) {
    const exists = existsSync(join(root, ...file.split('/')));
    return { problem: `links ${file}, which ${exists ? 'is no topic document in docs/rules/' : 'does not exist'}; a rule depends only on a rule` };
  }
  if (slug === '') return { problem: `links ${file} and none of its rules: the link ends #<rule-slug>` };
  if (!rulesOf.get(file).has(slug)) return { problem: `${file} has no rule ${slug}: the link names the heading "## ${slug}" of the rule depended on` };
  return { file, slug };
}

// Every **Depends on:** line is in a rule's section, links exactly one rule,
// and says in parentheses what its rule relies on that rule for; no rule
// depends on itself, or lists one rule twice, and no rule's dependencies lead
// back to it (1.5.0). A line that reads like a dependency and is not written as
// one, or like the reverse, which is never written, is a finding too.
function ruleDependencies(name) {
  const before = findings;
  const topics = new Map();
  const rulesOf = new Map();
  for (const file of topicFiles()) {
    const path = `docs/rules/${file}`;
    topics.set(path, topicLines(readFileSync(join(root, 'docs', 'rules', file), 'utf8')));
    rulesOf.set(path, new Set(entryHeadings(path).map((entry) => entry.slug)));
  }
  let declared = 0;
  const dependents = new Set();
  const edges = [];
  for (const [path, lines] of topics) {
    const seen = new Map();
    for (const { number, text, rule, shown } of lines) {
      if (!shown) continue;
      const where = `${name}: ${path}:${number} `;
      if (!text.startsWith(DEPENDS_ON)) {
        if (LIKE_ITS_REVERSE.test(text)) {
          finding(`${where} a rule's dependents are never written: tools/rule-dependents.mjs lists them from each dependent's **Depends on:** line`);
        } else if (LIKE_A_DEPENDENCY.test(text)) {
          finding(`${where} reads as a dependency and is not one: a dependency is a line that starts **Depends on:**, which tools/rule-dependents.mjs lists; written otherwise, it is lost`);
        }
        continue;
      }
      if (rule === undefined) {
        finding(`${where} a **Depends on:** line above the first rule is no rule's: it goes in the section of the rule that depends`);
        continue;
      }
      declared += 1;
      dependents.add(rule);
      const links = [...text.matchAll(INLINE_LINK)];
      if (links.length !== 1) {
        finding(`${where} ${links.length === 0 ? 'links no rule' : `has ${links.length} links`}: a **Depends on:** line links exactly one rule, and a rule that depends on two has two lines`);
        continue;
      }
      const [link] = links;
      if (text.slice(DEPENDS_ON.length, link.index).trim() !== '') {
        finding(`${where} the link comes right after the label: **Depends on:** [<rule-slug>](<topic>.md#<rule-slug>) (what this rule relies on it for)`);
      }
      const named = /^[ \t]+\((.*)\)[ \t]*$/.exec(text.slice(link.index + link[0].length));
      if (named === null) {
        finding(`${where} names nothing that ${rule} relies on: after the link, in parentheses, say what, such as (the liveness quantity)`);
      } else if (named[1].trim() === '') {
        finding(`${where} the parentheses are empty: say in them what ${rule} relies on that rule for`);
      }
      const target = ruleTarget(path, link[2], rulesOf);
      if (target.problem !== undefined) {
        finding(`${where} ${target.problem}`);
        continue;
      }
      if (target.file === path && target.slug === rule) {
        finding(`${where} ${rule} depends on itself`);
        continue;
      }
      const key = `${rule}#${target.file}#${target.slug}`;
      const first = seen.get(key);
      if (first === undefined) {
        seen.set(key, number);
        edges.push({ from: `${path}#${rule}`, to: `${target.file}#${target.slug}`, rule, path, number });
      } else {
        finding(`${where} ${rule} already depends on ${target.slug}, at line ${first}: one line for each rule it depends on`);
      }
    }
  }
  dependencyCycles(name, edges);
  if (findings === before) {
    const count = (n, one, many) => `${n} ${n === 1 ? one : many}`;
    say(
      declared === 0
        ? `ok ${name}: no rule declares a dependency`
        : `ok ${name}: ${count(declared, 'dependency', 'dependencies')} of ${count(dependents.size, 'rule', 'rules')}, each linking one rule and naming what it relies on, and none leading back to its rule`,
    );
  }
}

// A dependency points one way: the rule depended on is not changed by the rule
// that depends on it. So no rule depends, directly or through others, on a rule
// that depends on it. The rules that do fall into groups, each a set of rules
// every one of which leads to every other (the graph's strongly connected
// components). Each group is one finding, so one run shows the whole of what is
// to fix: at the first of the group's lines in file order, it names every rule
// in the group, in that order, and one cycle through it with its lines. Two
// topic documents whose rules depend on each other are no cycle, as long as no
// rule's dependencies lead back to that rule. A rule that depends on itself is
// found above and never becomes an edge.
function dependencyCycles(name, edges) {
  const order = (a, b) => (a.path === b.path ? a.number - b.number : a.path < b.path ? -1 : 1);
  const out = new Map();
  for (const edge of [...edges].sort(order)) {
    if (!out.has(edge.from)) out.set(edge.from, []);
    out.get(edge.from).push(edge);
  }
  // Tarjan's algorithm, from each rule in the order of its first line
  let next = 0;
  const index = new Map();
  const low = new Map();
  const stack = [];
  const onStack = new Set();
  const groups = [];
  const connect = (node) => {
    index.set(node, next);
    low.set(node, next);
    next += 1;
    stack.push(node);
    onStack.add(node);
    for (const edge of out.get(node) ?? []) {
      if (!index.has(edge.to)) {
        connect(edge.to);
        low.set(node, Math.min(low.get(node), low.get(edge.to)));
      } else if (onStack.has(edge.to)) {
        low.set(node, Math.min(low.get(node), index.get(edge.to)));
      }
    }
    if (low.get(node) !== index.get(node)) return;
    const group = new Set();
    let member;
    do {
      member = stack.pop();
      onStack.delete(member);
      group.add(member);
    } while (member !== node);
    if (group.size > 1) groups.push(group);
  };
  for (const node of out.keys()) if (!index.has(node)) connect(node);
  const found = [];
  for (const group of groups) {
    const inside = edges.filter((edge) => group.has(edge.from) && group.has(edge.to)).sort(order);
    const [first] = inside;
    // the shortest way back from the first line's rule depended on to its rule
    const via = new Map([[first.to, null]]);
    const queue = [first.to];
    while (!via.has(first.from) && queue.length > 0) {
      const node = queue.shift();
      for (const edge of out.get(node) ?? []) {
        if (group.has(edge.to) && !via.has(edge.to)) {
          via.set(edge.to, edge);
          queue.push(edge.to);
        }
      }
    }
    const cycle = [first];
    for (let node = first.from; node !== first.to; node = via.get(node).from) cycle.splice(1, 0, via.get(node));
    const rules = [...new Map(inside.map((edge) => [edge.from, edge.rule])).values()];
    const round = [...cycle.map((edge) => edge.rule), first.rule].join(' -> ');
    const lines = cycle.map((edge) => `${edge.path}:${edge.number}`).join(', ');
    const how = rules.length === 2 ? '2 rules depend on each other' : `${rules.length} rules depend on each other, directly or through others`;
    found.push({ first, text: `${name}: ${first.path}:${first.number}  ${how}: ${rules.join(', ')}. One cycle: ${round}, through ${lines}. A dependency points one way: keep the direction the record supports, or make the rules one` });
  }
  for (const { text } of found.sort((a, b) => order(a.first, b.first))) finding(text);
}


// The files of the one tree the checks read.
function sourceFiles(directory) {
  const files = [];
  for (const entry of readdirSync(directory, { withFileTypes: true })) {
    if (DEFAULT_SKIPS.has(entry.name) || entry.name === VENDORED_METHOD) continue;
    const path = join(directory, entry.name);
    if (tree.skips(path, entry.name)) continue;
    if (entry.isDirectory()) {
      if (existsSync(join(path, '.git'))) continue;
      files.push(...sourceFiles(path));
    } else if (entry.isFile()) {
      files.push(path);
    }
  }
  return files;
}

// One namespace for every anchor slug: a slug names exactly one rule, todo,
// quantity or principle in the tree, so a citation needs no path. A topic
// document's name is no anchor's. A decision record's slug names one record.
// And every [[slug]] outside Markdown names one of them, or a decision record
// by its whole name.
function slugsResolve(name) {
  const before = findings;
  const anchors = new Map();
  const claim = (slug, where, what) => {
    const first = anchors.get(slug);
    if (first === undefined) anchors.set(slug, { where, what });
    else finding(`${name}: ${where}  ${slug} already names ${first.what} at ${first.where}; a slug names one thing in the tree`);
  };
  for (const principle of PRINCIPLES) claim(principle, 'METHOD.md of dev-method', `the principle ${principle}`);
  for (const file of topicFiles()) {
    for (const entry of entryHeadings(`docs/rules/${file}`)) claim(entry.slug, entry.where, `the rule ${entry.slug}`);
  }
  for (const entry of entryHeadings('docs/todo.md')) claim(entry.slug, entry.where, `the todo ${entry.slug}`);
  for (const entry of entryHeadings('docs/quantities.md')) claim(entry.slug, entry.where, `the quantity ${entry.slug}`);

  for (const file of topicFiles()) {
    const topic = file.slice(0, -'.md'.length);
    const anchor = anchors.get(topic);
    if (anchor !== undefined) {
      finding(`${name}: docs/rules/${file}  the topic ${topic} has the name of ${anchor.what} at ${anchor.where}; a topic's name is no anchor's`);
    }
  }

  const recordNamesSeen = new Set();
  const recordSlugs = new Map();
  for (const record of records().filter((each) => each.wellNamed)) {
    recordNamesSeen.add(record.name);
    const first = recordSlugs.get(record.slug);
    if (first === undefined) recordSlugs.set(record.slug, record.file);
    else finding(`${name}: docs/records/${record.file}  the slug ${record.slug} already names docs/records/${first}; a decision record's slug names one record`);
  }

  // [[slug]] outside Markdown. In a .toml or .lock file, a [[ that starts a
  // line opens an array of tables, and is never a citation.
  const citation = /\[\[((?:\d{4}-\d{2}-\d{2}-)?[a-z][a-z0-9]*(?:-[a-z0-9]+)+)\]\]/g;
  let citations = 0;
  for (const path of sourceFiles(root)) {
    if (/\.(md|mdx|markdown)$/i.test(path)) continue;
    const bytes = readFileSync(path);
    if (bytes.length > 2 * 1024 * 1024 || bytes.subarray(0, 8000).includes(0)) continue;
    const toml = /\.(toml|lock)$/i.test(path);
    bytes
      .toString('utf8')
      .split(/\r?\n/)
      .forEach((line, index) => {
        for (const match of line.matchAll(citation)) {
          if (toml && line.slice(0, match.index).trim() === '') continue;
          citations += 1;
          const cited = match[1];
          if (!anchors.has(cited) && !recordNamesSeen.has(cited)) {
            finding(
              `${name}: ${fromRoot(path)}:${index + 1}  [[${cited}]] names nothing: no rule, todo, quantity, principle or decision record has that name`,
            );
          }
        }
      });
  }
  if (findings === before) {
    const count = (n, one, many) => `${n} ${n === 1 ? one : many}`;
    say(
      `ok ${name}: ${count(anchors.size, 'anchor slug', 'anchor slugs')} and ${count(recordSlugs.size, 'decision record', 'decision records')}, each named once; ${count(citations, '[[slug]] citation', '[[slug]] citations')}, each resolved`,
    );
  }
}
