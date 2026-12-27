#!/usr/bin/env node
// The dev-method conformance runner, version 1.11.0.
//
// From a project's root:
//
//   node .dev-method/1.11.0/checks/run.mjs [--scheduled] [--engines <dir>] [--root <dir>] [--today YYYY-MM-DD]
//   node .dev-method/1.11.0/checks/run.mjs --pull-request <event file> | --description <draft> [--root <dir>]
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
// [[slug]] citation outside Markdown, with the anchors a project declares in
// its anchorSources, read by anchor-sources.mjs beside this file, which the
// rename tool reads them with too. With --scheduled it also fails on a todo whose next
// trigger has come, which is a clock and so runs on a schedule, never on a
// pull request. Where dev-method.json's linkAnchors is "rendered", links-resolve
// binds an anchor only to what GitHub and Forgejo render, and proves that every
// anchor the namespace places in a file renders there and nowhere else in it.
//
// With --pull-request or --description it judges one description of a pull
// request, and nothing else: the event file a forge gives a job, or a draft.
// Such a run is for a project that lists the problem-records module. It proves
// the vendored copy, reads what it needs of dev-method.json and starts no
// engine, so it needs no installation and no git.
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
// It needs Node 22 or newer and nothing else but the two engines. It writes
// nothing, but in rendered mode, where it writes copies of the files that hold
// anchors into a directory of its own under the system's temporary directory,
// and removes it.

import { isUtf8 } from 'node:buffer';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { tmpdir } from 'node:os';
import { basename, dirname, join, posix as linkPath, relative, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  acceptsAnchorSource,
  anchorsIn,
  BUILD_OUTPUT,
  classify,
  DECLARED_PATH,
  DEFAULT_SKIPS,
  describeSource,
  hasShape,
  isAnchorSlug,
  keysInOrder,
  keyWriting,
  lift,
  markdownRefusals,
  oneLine,
  readGitTree,
  renderedIdProblems,
  VERSION,
  walkTree,
} from './anchor-sources.mjs';
import { classesIn, declares, readDeclaration, workflowDiffers } from './problem-records.mjs';

const ENGINES = {
  'spec-guard': { name: '@spec-family/spec-guard', bin: 'bin/spec-guard.js', tested: '0.35.' },
  'spec-graph': { name: '@spec-family/spec-graph', bin: 'bin/spec-graph.js', tested: '0.28.' },
};
// The first spec-graph that binds an anchor only to what GitHub and Forgejo
// render, with --anchors rendered: MAJOR, MINOR, PATCH.
const RENDERED_SINCE = [0, 28, 0];
// The two shapes of spec-graph's JSON report this runner reads, told by its
// envelope, and nothing else: 0.27 and later write the family's envelope,
// schemaVersion 2, with findings; 0.26 wrote version 1, with diagnostics. Each
// names its three severities, read as error, warning and note. A report of
// any other shape, or a severity outside its shape's three, is not read. The
// family's envelope also names its command and the version that wrote it.
const REPORT_SHAPES = [
  {
    name: 'schemaVersion 2',
    is: (report) => report.schemaVersion === 2 && report.tool === 'spec-graph',
    list: 'findings',
    severities: { error: 'error', warning: 'warning', note: 'note' },
    envelope: true,
  },
  {
    name: 'version 1',
    is: (report) => report.version === 1 && !Object.hasOwn(report, 'schemaVersion'),
    list: 'diagnostics',
    severities: { error: 'error', warn: 'warning', info: 'note' },
    envelope: false,
  },
];
// What a path must hold to be written into a generated Markdown link, as its
// destination between < and >: letters, marks and digits of any script, and
// . _ ~ ! $ ' ( ) + , ; = @ / and -. Nothing a destination reads otherwise: no
// #, which starts the anchor, no %, no & or backslash, which start a reference
// or an escape, no :, which can start a scheme, no < or >, no white space and
// no control character.
const LINKABLE_PATH = /^[\p{L}\p{M}\p{N}._~!$'()+,;=@/-]+$/u;
// What an anchor must hold to be linked to: letters, marks and digits of any
// script, _ and -. A heading's rendered anchor holds nothing else, nor does an
// anchor a project declares.
const LINKABLE_ANCHOR = /^[\p{L}\p{M}\p{N}_-]+$/u;
// The name a generated document or a control anchor starts from, and a
// neutral token's: each is made longer until neither a file's text nor its
// path holds it.
const GENERATED_STEM = 'dev-method-anchor-links';
const CONTROL_STEM = 'dev-method-control-absent';
const NEUTRAL_STEM = 'dev-method-neutral';
// The lifted document of run B, and the headings that open and close it.
const LIFTED_STEM = 'dev-method-lifted-headings';
const LIFT_START_STEM = 'dev-method-lift-start';
const LIFT_END_STEM = 'dev-method-lift-end';
// The generated document: its title, a blank line, the mode control on line 3,
// and one link a line from line 4. The mode control links to the document's
// own title by an anchor that differs from the rendered one in case only:
// spec-graph binds it by default and breaks it in rendered mode, so a run in
// which it binds did not read anchors as GitHub and Forgejo render them.
const GENERATED_TITLE = '# Anchor links';
const MODE_CONTROL = '- [mode](#Anchor-Links)';
const MODE_LINE = 3;
const FIRST_LINK = 4;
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
// What a why holds: something other than white space.
const NOT_BLANK = /\S/u;
// The keys of each declaration the runner applies by accepts(), in any order.
// An anchor source has one of two forms, which anchor-sources.mjs judges.
const DECLARATION_KEYS = { labels: ['prefix', 'why'], productIds: ['prefixes', 'paths', 'why'], registers: ['definition', 'why'], anchorSources: [], problemClasses: ['name', 'shared'], automatedAuthors: ['login', 'why'] };
// The method's optional modules. An exception may name one, for one of its
// parts only.
const MODULES = ['decisions', 'brief', 'supply-chain-ledger', 'renovate', 'dependabot', 'quantities', 'mutation-testing', 'problem-records'];
// The module whose check judges the Declaration of a pull request, and the keys
// of dev-method.json that only it reads.
const PROBLEMS = 'problem-records';
const PROBLEM_KEYS = ['problemClasses', 'automatedAuthors'];
// Where each forge reads its workflows, and the method's own workflow for it.
const WORKFLOWS = [
  { folder: '.github/workflows', vendored: 'problem-records.github.yml' },
  { folder: '.forgejo/workflows', vendored: 'problem-records.forgejo.yml' },
];
const WORKFLOW = 'declaration.yml';
// A todo's class, as docs/todo.md writes it after **Class:**: a slug in
// backticks, a link whose text and anchor are the slug, or none and why.
const CLASS_LINE = /^\*\*Class:\*\*/u;
const CLASS_VALUES = [/^`([^`]+)`$/u, /^\[([^\]]+)\]\([^()\s#]+\.md#\1\)$/u];
const NO_CLASS = /^none \(.*[\p{L}\p{N}].*\)$/u;
// The keys of the one kind of exception that switches checks off.
const SWITCHING_KEYS = ['rule', 'why', 'until'];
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

// What no walk here enters, the build output told by name where git cannot
// tell it, the version, and the shape the runner reads of dev-method.json are
// in anchor-sources.mjs, which the rename tool reads too.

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
// The one namespace of anchor slugs, once namespace() has read it, and the
// shared problem classes, once sharedClasses() has.
let namespaceRead;
let sharedRead;
// Whether this run judges one description, and nothing else.
const judging = options['pull-request'] !== undefined || options.description !== undefined;
// Every line the runner writes is one line: each control character, a line
// break among them, and each line or paragraph separator in it is written as
// \u and its four hex digits, so no value from dev-method.json or the tree
// can print a line of its own. A report of several lines says each.
const say = (line) => process.stdout.write(`${oneLine(line)}\n`);
const finding = (line) => {
  findings += 1;
  say(`x ${line}`);
};
const cannot = (line) => {
  broken = true;
  say(`! ${line}`);
};

say(`dev-method ${VERSION} (${fromRoot(vendorDir) || '.'})`);

// The one tree every check reads, said on every run but one that judges a
// description: that one reads no tree, only files it knows by name.
const tree = judging ? undefined : readTree();

// 1. dev-method.json, read as JSON. Its full shape is the dev-method-json
//    check's to hold; the runner only needs to read what it acts on. When even
//    that is missing, the sha256 cannot be read, so the dev-method-json check
//    runs from the unverified copy, only to say what is wrong, and the run fails.
const configFile = readConfig();
if (configFile === undefined) finish();
const config = configFile.value;
if (!hasShape(config)) {
  finding('dev-method.json does not have the shape the runner reads; the dev-method-json check says where');
  if (!judging) runSpecGuard(checkDocs().filter((check) => check.name === ALWAYS));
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
  if (!judging) runSpecGuard(checkDocs().filter((check) => check.name === ALWAYS));
  finish();
}

// 3a. Whether the runner applies the entries of dev-method.json: 4b says why
//     it would not. A run that judges a description ends here.
const keyProblem = keyWriting(configFile.text);
const applied = keyProblem === undefined && keysInOrder(config);
if (judging) {
  judge();
  finish();
}

// 4. Exceptions are public: each is printed, and each names a todo that exists.
//    One with a part records a part not met yet, of a principle or of a module
//    the project lists, and switches off no check. why and part are printed as
//    JSON writes them. Each holds something other than white space as JSON
//    reads it: the dev-method-json check reads the text, where a JSON escape
//    such as \t is not white space, so the runner holds the value.
const todos = readTodos();
config.exceptions.forEach((exception, index) => {
  const rule = oneLine(exception.rule);
  const until = oneLine(exception.until);
  if (exception.part === undefined) say(`- exception ${rule} until ${until}: ${JSON.stringify(exception.why)}`);
  else say(`- exception ${rule}, part ${JSON.stringify(exception.part)}, until ${until}, switches off no check: ${JSON.stringify(exception.why)}`);
  for (const key of ['why', 'part']) {
    if (exception[key] !== undefined && !NOT_BLANK.test(exception[key])) {
      finding(`${ALWAYS}: dev-method.json  exceptions[${index}] has a blank ${key}, as JSON reads its escapes; ${key === 'why' ? 'a why says why' : 'a part says which part is not met'}`);
    }
  }
  if (!todos.has(exception.until)) {
    finding(`the exception for ${rule} ends with the todo "${until}", and docs/todo.md has no entry of that name`);
  }
  if (exception.part !== undefined && MODULES.includes(exception.rule) && !config.modules.includes(exception.rule)) {
    finding(`the exception for a part of ${rule} names a module dev-method.json does not list in modules; an exception records a part of a module the project uses`);
  }
});

// 4a. External IDs the project declares are public too, and each pattern is a
//     regular expression that compiles.
const externalIds = [];
for (const declared of config.externalIds ?? []) {
  say(`- external ID ${oneLine(declared.pattern)}: ${oneLine(declared.why)}`);
  try {
    externalIds.push({ expression: new RegExp(declared.pattern, 'u'), shown: `external ID ${oneLine(declared.pattern)}`, count: 0 });
  } catch (error) {
    finding(`dev-method.json declares the external ID pattern ${oneLine(declared.pattern)}, which is no regular expression: ${error.message}`);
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
if (keyProblem !== undefined) finding(`${ALWAYS}: dev-method.json  ${keyProblem}`);
const declared = Object.keys(DECLARATION_KEYS).filter((key) => (config[key] ?? []).length > 0);
if (declared.length > 0 && !applied) {
  say(`- ${declared.join(', ')}: none applied, since the dev-method-json check refuses how dev-method.json is written`);
}
const accepted = (key) => {
  if (!applied) return [];
  const kept = [];
  (config[key] ?? []).forEach((entry, index) => {
    const refused = accepts(key, entry);
    if (refused === undefined) kept.push(entry);
    else {
      const does =
        { registers: 'refuses nothing', anchorSources: 'declares no anchor', problemClasses: 'names no class', automatedAuthors: 'passes nobody' }[key] ?? 'leaves out nothing';
      finding(`${ALWAYS}: dev-method.json  ${key}[${index}] ${JSON.stringify(entry)} is refused, so it ${does}: ${refused}`);
    }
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
const anchorDeclarations = accepted('anchorSources');
const treePaths = productDeclarations.length + anchorDeclarations.length > 0 ? sourceFiles(root).map(fromRoot) : [];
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
  say(`- ignored family ${oneLine(ignored.family)}: ${oneLine(ignored.why)}`);
  if (FAMILY.test(ignored.family)) ignoredFamilies.push(ignored.family);
}

// 4d. The anchor sources the project declares are public too, each printed as
//     JSON writes it. Each file a source names must be a file of the one tree
//     the checks read, letter for letter, as the walk lists it. slugs-resolve
//     reads each file and form once: [{ file, source, shown, count }].
const anchorReads = [];
const anchorTwice = [];
for (const source of anchorDeclarations) {
  const shown = `anchor source ${describeSource(source)} in ${JSON.stringify(source.files)}`;
  say(`- ${shown}: ${JSON.stringify(source.why)}`);
  for (const file of source.files) {
    if (!treePaths.includes(file)) {
      finding(`dev-method.json declares anchors in ${JSON.stringify(file)}, which names no file of the tree the checks read`);
      continue;
    }
    const twin = anchorReads.find((each) => each.file === file && each.source.heading === source.heading && each.source.firstColumn === source.firstColumn);
    if (twin === undefined) anchorReads.push({ file, source, shown, count: 0 });
    else anchorTwice.push({ file, source });
  }
}

// 4e. How a link's anchor binds. Left out, as spec-graph binds it by default.
//     "rendered", only to what GitHub and Forgejo render, and every anchor the
//     namespace places in a file must render there and nowhere else in it. The
//     dev-method-json check holds the value as written; the runner applies it
//     only where that check and JSON cannot read the file apart, as for the
//     declarations above, so where it is not applied the check fails the run.
const renderedAnchors = applied && config.linkAnchors === 'rendered' && /"linkAnchors"\s*:\s*"rendered"\s*[,}]/.test(configFile.text);
if (config.linkAnchors !== undefined && !renderedAnchors) {
  say('- linkAnchors: not applied, since the dev-method-json check refuses how dev-method.json writes it');
}

// 4f. The project's own problem classes and its automated authors are public
//     too. Only the problem-records module reads them, so without it the keys
//     are a finding. A class is an anchor of the project, named once.
for (const key of PROBLEM_KEYS) {
  if (config[key] !== undefined && !config.modules.includes(PROBLEMS)) {
    finding(`${ALWAYS}: dev-method.json  ${key} is there and modules does not list ${PROBLEMS}, so nothing reads it`);
  }
}
const ownClasses = new Set();
if (config.modules.includes(PROBLEMS)) {
  for (const own of accepted('problemClasses')) {
    say(`- problem class ${JSON.stringify(own.name)}, shared class ${JSON.stringify(own.shared)}`);
    const at = `${ALWAYS}: dev-method.json  problemClasses[${config.problemClasses.indexOf(own)}]`;
    if (ownClasses.has(own.name)) finding(`${at} names ${JSON.stringify(own.name)}, which an entry above it names`);
    else if (!namespace().steps.some(({ claim }) => claim?.slug === own.name && claim.file !== undefined)) {
      finding(`${at} names ${JSON.stringify(own.name)}, which is no anchor of the project: no rule, todo, quantity or anchor its anchorSources declare has that name`);
    }
    ownClasses.add(own.name);
  }
  for (const author of accepted('automatedAuthors')) say(`- automated author ${JSON.stringify(author.login)}: ${JSON.stringify(author.why)}`);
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
  // An exception of exactly rule, why and until names a principle, and
  // switches off every check that holds it. Any other exception, one with a
  // part, one that names a module, one with any other key, switches off
  // nothing. A check that holds no principle, such as dev-method-json, always runs.
  const exception = check.principle === undefined ? undefined : config.exceptions.find((each) => switchesOff(each) && each.rule === check.principle);
  if (exception !== undefined) {
    say(`- ${check.name}: not run, ${check.principle} is excepted until ${oneLine(exception.until)}`);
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
  const takesValue = new Set(['--root', '--engines', '--today', '--pull-request', '--description']);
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
  if (parsed['pull-request'] !== undefined && parsed.description !== undefined) usage('--pull-request and --description are two runs');
  if (parsed.scheduled && (parsed['pull-request'] ?? parsed.description) !== undefined) usage('--scheduled judges the tree, and a description is judged alone');
  return parsed;
}

function usage(problem) {
  process.stderr.write(`dev-method: ${problem}\nusage: node .dev-method/${VERSION}/checks/run.mjs [--scheduled] [--engines <dir>] [--root <dir>] [--today YYYY-MM-DD]\n   or: node .dev-method/${VERSION}/checks/run.mjs --pull-request <event file> | --description <draft> [--root <dir>]\n`);
  process.exit(2);
}

function finish() {
  if (broken) {
    say(judging ? '! no description was judged, and that is no pass' : '! the run could not be completed, so it says nothing about conformance');
    process.exit(2);
  }
  if (findings > 0) {
    say(judging ? `x the description does not pass dev-method ${VERSION}` : `x the project does not conform to dev-method ${VERSION}`);
    process.exit(1);
  }
  say(judging ? `ok the description passes dev-method ${VERSION}; nothing else was judged` : `ok the project conforms to dev-method ${VERSION}`);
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

// Whether an exception switches off the checks of its principle: only one of
// exactly rule, why and until, whose rule is a principle. Every other one
// switches off nothing, so no exception can switch off an unrelated check.
function switchesOff(exception) {
  const keys = Object.keys(exception);
  return keys.length === SWITCHING_KEYS.length && SWITCHING_KEYS.every((key) => keys.includes(key)) && PRINCIPLES.includes(exception.rule);
}

// The one test of a label, a product ID declaration, a register, an anchor
// source, a problem class or an automated author, by which the runner applies
// it and the dev-method-json check reports it: undefined when it has the shape that check requires, or else what is
// wrong with it. It reads the value as JSON reads it, as
// schema/dev-method.schema.json does.
function accepts(key, entry) {
  if (key === 'anchorSources') return acceptsAnchorSource(entry);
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
  if (key === 'problemClasses') {
    if (!isAnchorSlug(entry.name)) return 'its name is not the slug of an anchor: two or more words of lowercase letters and digits joined by hyphens, 3 to 40 characters';
    if (entry.shared !== 'none' && !sharedClasses().includes(entry.shared)) return 'its shared is no shared class of checks/problem-classes.md, and not none';
    return undefined;
  }
  if (key === 'automatedAuthors' && (typeof entry.login !== 'string' || !/^\S+$/u.test(entry.login))) return 'its login is not an account\'s name, with no white space';
  if (typeof entry.why !== 'string' || !NOT_BLANK.test(entry.why)) return 'its why is blank';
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
// another tree than CI does would be the split this closes. readGitTree, in
// anchor-sources.mjs, reads git's answer, as the rename tool does.
function readTree() {
  const read = readGitTree(root);
  if (read.unknown !== undefined) {
    cannot(read.unknown);
    finish();
  }
  if (read.why !== undefined) {
    say(`- read: every file but build output, told by name since ${read.why}: ${[...BUILD_OUTPUT].join(', ')}`);
    // spec-graph skips the same names by itself.
    return { excludes: [...BUILD_OUTPUT], graphIgnores: [], skips: read.skips };
  }
  const { outermost } = read;
  say(`- read: every file git does not ignore; ${outermost.length} ignored ${outermost.length === 1 ? 'path' : 'paths'} left out`);
  // What both engines' default skips leave out already is not given again.
  const given = outermost.filter((path) => !path.split('/').some((segment) => DEFAULT_SKIPS.has(segment)));
  return {
    excludes: given.map(excludePattern),
    graphIgnores: [...[...BUILD_OUTPUT].map((name) => `!${name}`), ...given.map(ignorePattern)],
    skips: read.skips,
  };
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

// An engine the project installed: { bin, version }, or undefined, and the run
// cannot be completed.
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
      return { bin: join(dirname(manifest), bin), version };
    } catch {
      // not installed under this base; try the next
    }
  }
  cannot(`${name} is not installed under ${posix(options.engines ?? root)}: install it, or name where with --engines <dir>`);
  return undefined;
}

// Text an engine wrote, said one line at a time, each line after the prefix
// given, so none of it reaches the terminal but through say().
function sayEach(text, prefix = '') {
  const lines = text.split(/\r?\n/);
  if (lines.at(-1) === '') lines.pop();
  for (const line of lines) say(`${prefix}${line}`);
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
  const guard = engine('spec-guard');
  if (guard === undefined) return;
  // The JavaScript engine reads every rule here. ripgrep reads no look-around,
  // which most of these rules use, and would hand them back with a warning.
  const result = run(guard.bin, [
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
  sayEach(result.stdout);
  sayEach(result.stderr, '- spec-guard wrote on stderr: ');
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
  const guard = engine('spec-guard');
  if (guard === undefined) return;
  const result = run(guard.bin, [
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
    sayEach(result.stdout);
    sayEach(result.stderr, '- spec-guard wrote on stderr: ');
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
  const graph = engine('spec-graph');
  if (graph === undefined) return;
  if (renderedAnchors) {
    if (!atLeast(graph.version, RENDERED_SINCE)) {
      cannot(`${check.name}: rendered anchors need @spec-family/spec-graph ${RENDERED_SINCE.join('.')} or newer; ${graph.version} is installed`);
      return;
    }
    say(`- ${check.name}: an #anchor binds only what GitHub and Forgejo render, compared exactly, as linkAnchors asks`);
  }
  const settings = JSON.parse(readFileSync(join(checksDir, check.config), 'utf8'));
  const args = ['check', '--no-config', '--root', root, '--format', 'json'];
  if (renderedAnchors) args.push('--anchors', 'rendered');
  for (const pattern of settings.ignore ?? []) args.push('--ignore', pattern);
  for (const pattern of tree.graphIgnores) args.push('--ignore', pattern);
  for (const [rule, severity] of Object.entries(settings.severities ?? {})) args.push('--rule', `${rule}=${severity}`);
  for (const family of ignoredFamilies) args.push('--ignore-family', family);
  args.push(...settings.patterns);
  const result = run(graph.bin, args);
  if (result === undefined) return;
  if (result.status !== 0 && result.status !== 1) {
    sayEach(result.stderr, '- spec-graph wrote on stderr: ');
    cannot(`${check.name}: spec-graph exited ${result.status}`);
    return;
  }
  const report = readReport(result, graph.version);
  if (report.refused !== undefined) {
    cannot(`${check.name}: ${report.refused}`);
    return;
  }
  if (renderedAnchors && report.shape !== REPORT_SHAPES[0]) {
    cannot(`${check.name}: spec-graph wrote a ${report.shape.name} report, and rendered anchors are read only from the ${REPORT_SHAPES[0].name} report`);
    return;
  }
  let failed = 0;
  for (const each of report.findings) {
    // A citation broken over two lines, RFC at the end of one and its number
    // on the next, is said on one line, as Markdown renders it. A hint is
    // said in rendered mode only, so default mode says what 1.8.0 said.
    const where = `${each.file}:${each.line}:${each.column}`;
    const said = `${check.name}: ${where}  ${each.rule}  ${fold(each.message)}${renderedAnchors ? hintOf(each) : ''}`;
    if (each.severity === 'error') {
      failed += 1;
      say(`x ${said}`);
    } else {
      say(`! ${said}`);
    }
  }
  for (const problem of report.problems) {
    if (problem.message.startsWith('duplicate document id')) {
      failed += 1;
      say(`x ${check.name}: ${problem.file}:${problem.line}  ${problem.message}`);
    }
  }
  // What an ignored family passed over is said, whether the check passes or not.
  const passedOver = report.suppressed.filter((each) => each?.by === 'family').length;
  if (passedOver > 0) {
    say(`- ${check.name}: ${passedOver} ${passedOver === 1 ? 'reference' : 'references'} of a family the project ignores ${passedOver === 1 ? 'was' : 'were'} passed over`);
  }
  let agreed;
  if (renderedAnchors) {
    agreed = agreement(check.name, graph);
    if (agreed === undefined) return;
    failed += agreed.failed;
    // What the agreement check read, whether the check passes or not, so a
    // review sees one that reads thousands, or none.
    if (agreed.files === 0) say(`- ${check.name}: the namespace places no anchor in a file, so only the mode control was linked`);
    else say(`- ${check.name} linked ${count(agreed.linked, 'anchor', 'anchors')} of the ${agreed.anchors} the namespace places in ${count(agreed.files, 'file', 'files')}, each in the file as it is and with its anchor renamed`);
  }
  const files = report.documents;
  if (failed > 0) {
    findings += 1;
  } else if (agreed === undefined) {
    say(`ok ${check.name}: every link in ${count(files, 'document', 'documents')} resolves`);
  } else {
    const placed =
      agreed.anchors === 0
        ? 'the namespace places no anchor in a file'
        : `${count(agreed.anchors, 'anchor', 'anchors')} in ${count(agreed.files, 'file', 'files')} render there and nowhere else`;
    say(`ok ${check.name}: every link in ${count(files, 'document', 'documents')} resolves, each #anchor as GitHub and Forgejo render it; ${placed}`);
  }
}

// Text spec-graph wrote, its line breaks folded to one space.
function fold(text) {
  return text.replace(/[ \t]*\r?\n[ \t]*/g, ' ');
}

// A finding's hint, as the runner says it: two spaces, hint: and the text,
// where spec-graph wrote one that holds something; or nothing.
function hintOf(each) {
  return typeof each.hint === 'string' && NOT_BLANK.test(each.hint) ? `  hint: ${fold(each.hint).trim()}` : '';
}

// Whether a version, MAJOR.MINOR.PATCH and nothing else, is the one given or
// later. A version written otherwise, a prerelease among them, is not.
function atLeast(version, since) {
  const parts = /^(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$/.exec(version);
  if (parts === null) return false;
  for (let index = 0; index < since.length; index += 1) {
    const part = Number(parts[index + 1]);
    if (part !== since[index]) return part > since[index];
  }
  return true;
}

// spec-graph's JSON report of a run that exited 0 or 1, read by its envelope,
// one of REPORT_SHAPES: { shape, findings, problems, suppressed, files,
// documents }, each finding with its severity read as error, warning or note.
// Or { refused }, saying why the report is not read: it is no JSON, its
// envelope is none of the shapes, a list is missing, a finding or a problem is
// not one the runner reads, or the report does not match the run that wrote it.
function readReport(result, version) {
  let report;
  try {
    report = JSON.parse(result.stdout);
  } catch {
    return { refused: 'spec-graph did not write a JSON report' };
  }
  const isObject = (value) => typeof value === 'object' && value !== null && !Array.isArray(value);
  const shape = isObject(report) ? REPORT_SHAPES.find((each) => each.is(report)) : undefined;
  if (shape === undefined) {
    return { refused: `spec-graph wrote a JSON report this runner does not read: its envelope is neither ${REPORT_SHAPES.map((each) => each.name).join(' nor ')}` };
  }
  const list = report[shape.list];
  const suppressed = report.suppressed ?? [];
  if (!Array.isArray(list) || !Array.isArray(report.problems) || !Array.isArray(suppressed) || !Array.isArray(report.files) || !isObject(report.summary)) {
    return { refused: `spec-graph wrote a ${shape.name} report without its ${shape.list}, problems, files or summary` };
  }
  const read = [];
  for (const each of list) {
    const severity = isObject(each) && Object.hasOwn(shape.severities, each.severity) ? shape.severities[each.severity] : undefined;
    if (severity === undefined || typeof each.message !== 'string' || typeof each.rule !== 'string') {
      return { refused: `spec-graph wrote a ${shape.name} report with a finding this runner does not read: ${JSON.stringify(each)}` };
    }
    read.push({ ...each, severity });
  }
  for (const problem of report.problems) {
    if (!isObject(problem) || typeof problem.message !== 'string') {
      return { refused: `spec-graph wrote a ${shape.name} report with a problem this runner does not read: ${JSON.stringify(problem)}` };
    }
  }
  // The report against the run that wrote it, so what the runner believes is
  // bound to the binary that ran: the family's envelope names the command
  // check and the version installed, and either shape exits 1 where it reports
  // an error finding and 0 where it reports none.
  if (shape.envelope && report.command !== 'check') {
    return { refused: `spec-graph wrote a report of the command ${JSON.stringify(report.command)}, and the runner ran check` };
  }
  if (shape.envelope && report.toolVersion !== version) {
    return { refused: `spec-graph wrote a report of version ${JSON.stringify(report.toolVersion)}, and ${version} is installed` };
  }
  const errors = read.some((each) => each.severity === 'error');
  if (errors !== (result.status === 1)) {
    return { refused: `spec-graph exited ${result.status} with ${errors ? 'an error finding' : 'no error finding'} in its report` };
  }
  return { shape, findings: read, problems: report.problems, suppressed, files: report.files, documents: report.summary.documents };
}

// The second half of links-resolve in rendered mode: every anchor the
// namespace places in a file of the tree, a rule's, a todo's, a quantity's or
// a declared one, renders there, and nowhere else in it. Two readings must
// agree on it. The checks' own reader, the one that reads a declared file,
// models the blocks that can hide a heading and refuses what it does not
// model: each line it refuses is a finding, and an entry it does not show
// renders nowhere. And spec-graph's rendered mode: for each file F, in a
// directory of the run's own under the system's temporary directory,
// spec-graph reads a copy of F at its own path and one generated document of
// links, one to F#S for each anchor S, after the mode control. Run A reads F
// as it is: each link must bind, and a control link to an anchor F cannot
// render must not. Run B reads F with each anchor's slug on the anchor's own
// lines renamed to a token of the same shape, so no block changes: each link
// to S must then be broken, or another element renders S too, and each link
// to a token must bind, so the run read the renamed lines. Where the namespace
// places no anchor, the mode control runs alone, since it vouches for the main
// run's flag too. Whatever keeps a run from being read is a cannot, never a
// pass. Returns { failed, anchors, linked, files }, or undefined where the run
// cannot be completed.
function agreement(name, graph) {
  const placed = new Map();
  for (const { claim } of namespace().steps) {
    if (claim?.file === undefined) continue;
    if (!placed.has(claim.file)) placed.set(claim.file, new Map());
    const slugs = placed.get(claim.file);
    // A slug placed twice in a file, which slugs-resolve reports, is linked
    // once, said at its first line, and renamed on each of its lines.
    if (slugs.has(claim.slug)) slugs.get(claim.slug).lines.push(claim.line);
    else slugs.set(claim.slug, { slug: claim.slug, what: claim.what, line: claim.line, lines: [claim.line] });
  }
  let failed = 0;
  let anchors = 0;
  let linked = 0;
  const scratch = mkdtempSync(join(tmpdir(), 'dev-method-anchors-'));
  try {
    if (placed.size === 0) {
      const cannotAlone = (why) => {
        cannot(`${name}: the check that spec-graph reads anchors as GitHub and Forgejo render them cannot be completed: ${why}`);
        return undefined;
      };
      const alone = agreementRun(cannotAlone, graph, join(scratch, '0'), undefined, undefined, `${GENERATED_STEM}.md`, []);
      return alone === undefined ? undefined : { failed, anchors, linked, files: 0 };
    }
    let index = 0;
    for (const [file, slugs] of placed) {
      index += 1;
      const found = agreeIn(name, graph, join(scratch, String(index)), file, [...slugs.values()]);
      if (found === undefined) return undefined;
      failed += found.failed;
      linked += found.linked;
      anchors += slugs.size;
    }
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
  return { failed, anchors, linked, files: placed.size };
}

// The agreement of one file: { failed, linked }, the number of findings and of
// anchors linked, or undefined where the runs cannot be read.
function agreeIn(name, graph, directory, file, entries) {
  const cannotIn = (why) => {
    cannot(`${name}: ${file}  the check that its anchors render there cannot be completed: ${why}`);
    return undefined;
  };
  if (!LINKABLE_PATH.test(file)) {
    return cannotIn(
      "its path holds a character a generated link does not carry; a path of a file that holds anchors holds letters, marks and digits, and . _ ~ ! $ ' ( ) + , ; = @ / - only",
    );
  }
  // F and each directory above it, up to the root, as the tree holds them. A
  // symbolic link renders no heading where it stands: a forge shows it as the
  // path it points to. So each is a regular file or directory, or F is not read.
  const steps = file.split('/');
  for (let depth = 1; depth <= steps.length; depth += 1) {
    const last = depth === steps.length;
    const stat = lstatSync(join(root, ...steps.slice(0, depth)));
    if (last ? !stat.isFile() : !stat.isDirectory()) {
      return cannotIn(`${steps.slice(0, depth).join('/')} is not a regular ${last ? 'file' : 'directory'}, but a symbolic link or another kind, which a forge does not render as Markdown at this path`);
    }
  }
  const bytes = readFileSync(join(root, ...steps));
  if (!isUtf8(bytes)) return cannotIn('it is not UTF-8');
  const text = bytes.toString('utf8');
  // Names the file cannot render or be named by: each made longer until
  // neither the file's text nor its path, read as letters and digits only,
  // holds it. A front matter id, or a directory a README is named by, is in one
  // of the two.
  const squeeze = (value) => value.toLowerCase().replace(/[^\p{L}\p{N}]/gu, '');
  const held = [squeeze(text), squeeze(file)];
  const absent = (stem) => {
    let made = stem;
    for (let more = 1; held.some((each) => each.includes(squeeze(made))); more += 1) made = `${stem}-${letters(more)}`;
    return made;
  };
  const control = absent(CONTROL_STEM);
  const neutral = absent(NEUTRAL_STEM);
  const documentName = `${absent(GENERATED_STEM)}.md`;

  let failed = 0;
  const report = (entry, why, hint = '') => {
    failed += 1;
    say(`x ${name}: ${file}:${entry.line}  ${entry.what} ${why}${hint}`);
  };
  const reading = readEntryFile(file, text);
  for (const line of reading.findings) {
    failed += 1;
    say(`x ${name}: ${line}`);
  }
  // An anchor of other characters is no heading's rendered anchor, nor one a
  // project declares, so it renders nowhere for its entry, and is not linked;
  // nor is one on a line the checks' reader does not show.
  const linked = [];
  for (const entry of entries) {
    if (!LINKABLE_ANCHOR.test(entry.slug)) {
      report(entry, `is no anchor GitHub and Forgejo render in ${file}: a rendered heading's anchor holds letters, marks, digits, _ and - only`);
    } else if (!reading.shown(entry.line)) {
      report(entry, `stands in a code fence, an HTML comment or front matter of ${file}, as the checks read it, where no forge renders a heading, so ${file}#${entry.slug} reaches the top of the page`);
    } else linked.push(entry);
  }
  if (linked.length === 0) return { failed, linked: 0 };
  const links = linked.map((entry) => `- [link](<${file}#${entry.slug}>)`);

  // Run A: F as it is.
  const controlLine = FIRST_LINK + linked.length;
  const first = agreementRun(cannotIn, graph, join(directory, 'a'), file, bytes, documentName, [...links, `- [control](<${file}#${control}>)`]);
  if (first === undefined) return undefined;
  if (!first.has(controlLine)) return cannotIn(`spec-graph bound the control link to ${file}#${control}, so its run checked no anchor`);
  const bound = [];
  linked.forEach((entry, index) => {
    const broken = first.get(FIRST_LINK + index);
    if (broken === undefined) bound.push(entry);
    else report(entry, `is no anchor GitHub and Forgejo render in ${file}, as spec-graph's rendered mode reads it, so ${file}#${entry.slug} reaches the top of the page`, hintOf(broken));
  });

  // Run B: F with each slug renamed on its own lines, whole tokens only, and
  // each line's end kept as it is. Each bound entry's token is linked too.
  const parts = text.split(/(\r?\n)/);
  const tokens = new Map();
  for (const [index, entry] of linked.entries()) {
    const token = `${neutral}-${letters(index + 1)}`;
    tokens.set(entry, token);
    // A linked slug holds letters, marks, digits, _ and - only, each of which
    // stands for itself in an expression outside a class.
    const whole = new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_-])${entry.slug}(?![\\p{L}\\p{M}\\p{N}_-])`, 'gu');
    for (const line of entry.lines) {
      const at = 2 * (line - 1);
      if (at >= parts.length || !parts[at].match(whole)) {
        return cannotIn(`line ${line}, where ${entry.what} is read, does not hold ${entry.slug} as a whole word`);
      }
      parts[at] = parts[at].replace(whole, token);
    }
  }
  const renamed = bound.map((entry) => `- [renamed](<${file}#${tokens.get(entry)}>)`);
  // The lifted document: each heading a forge may render on a line the
  // checks' reader shows in F, renamed as above, lifted out of every block in
  // F's order, between a heading that opens it and one that closes it. Each
  // bound entry's link to it must be broken, and each control must bind.
  const rows = parts.filter((_, at) => at % 2 === 0);
  const lifting = lift(rows, reading.lines.map((each) => each.shown));
  const liftedName = `${absent(LIFTED_STEM)}.md`;
  const start = absent(LIFT_START_STEM);
  const end = absent(LIFT_END_STEM);
  const liftedText = [`## ${start}`, ...lifting.headings, `## ${end}`, ''].join('\n\n');
  const liftedLinks = bound.map((entry) => `- [lifted](<${liftedName}#${entry.slug}>)`);
  const controls = [`- [lift-start](<${liftedName}#${start}>)`, `- [lift-end](<${liftedName}#${end}>)`];
  const second = agreementRun(
    cannotIn,
    graph,
    join(directory, 'b'),
    file,
    Buffer.from(parts.join(''), 'utf8'),
    documentName,
    [...links, ...renamed, ...liftedLinks, ...controls],
    { name: liftedName, text: liftedText },
  );
  if (second === undefined) return undefined;
  for (const [index, entry] of bound.entries()) {
    if (second.has(FIRST_LINK + links.length + index)) {
      return cannotIn(`spec-graph did not bind ${file}#${tokens.get(entry)}, the anchor of ${entry.what} renamed on line ${entry.line}, so its run read no anchor there`);
    }
  }
  const controlAt = FIRST_LINK + links.length + renamed.length + liftedLinks.length;
  if (second.has(controlAt) || second.has(controlAt + 1)) {
    return cannotIn(`spec-graph did not bind both headings that open and close the document of headings lifted from ${file}, so its run did not read each lifted heading`);
  }
  for (const [index, entry] of bound.entries()) {
    const marked = lifting.marks.find(({ anchor }) => {
      const slug = entry.slug.toLowerCase();
      return anchor === slug || anchor === `user-content-${slug}` || (/^fn(?:ref)?-/.test(anchor) && slug.startsWith(anchor));
    });
    if (!second.has(FIRST_LINK + linked.indexOf(entry))) {
      report(
        entry,
        `is also rendered by another element of ${file}, as spec-graph's rendered mode reads it with this entry's anchor renamed, so ${file}#${entry.slug} may reach that element and not this entry: rename that element's heading, id or name, so only this entry renders ${entry.slug}`,
      );
    } else if (!second.has(FIRST_LINK + links.length + renamed.length + index)) {
      report(
        entry,
        `is also the anchor of a heading a forge may render on a line of ${file} the checks' reader shows, as spec-graph's rendered mode numbers the headings lifted from those lines with this entry's anchor renamed, so ${file}#${entry.slug} may reach that heading and not this entry: rename that heading, so only this entry renders ${entry.slug}`,
      );
    } else if (marked !== undefined) {
      report(
        entry,
        `is also written as an id, a name or a footnote's label on line ${marked.line} of ${file}, which a forge may render as an anchor, so ${file}#${entry.slug} may reach it and not this entry: rename it, so only this entry renders ${entry.slug}`,
      );
    }
  }
  return { failed, linked: linked.length };
}

// One agreement run: the generated document, and the copy of F at its own
// path where a file is given, read by spec-graph in rendered mode, exactly
// those paths. The broken references it reports on the generated document's
// links, by line, or undefined where the run cannot be read: spec-graph
// failed, wrote a report the runner does not read, met a duplicate document
// id, did not read each file, bound the mode control, or reported anything
// else on the generated document.
function agreementRun(cannotIn, graph, directory, file, bytes, documentName, links, lifted) {
  mkdirSync(directory, { recursive: true });
  const read = [documentName];
  if (lifted !== undefined) {
    writeFileSync(join(directory, lifted.name), lifted.text);
    read.unshift(lifted.name);
  }
  if (file !== undefined) {
    const copy = join(directory, ...file.split('/'));
    mkdirSync(dirname(copy), { recursive: true });
    writeFileSync(copy, bytes);
    read.unshift(file);
  }
  writeFileSync(join(directory, documentName), [GENERATED_TITLE, '', MODE_CONTROL, ...links, ''].join('\n'));
  const args = ['check', '--no-config', '--root', directory, '--format', 'json', '--anchors', 'rendered'];
  // F is read wherever the tree holds it, below a build directory's name too.
  for (const output of BUILD_OUTPUT) args.push('--ignore', `!${output}`);
  args.push(...read);
  const result = run(graph.bin, args);
  if (result === undefined) return undefined;
  if (result.status !== 0 && result.status !== 1) {
    sayEach(result.stderr, '- spec-graph wrote on stderr: ');
    return cannotIn(`spec-graph exited ${result.status}`);
  }
  const report = readReport(result, graph.version);
  if (report.refused !== undefined) return cannotIn(report.refused);
  if (report.shape !== REPORT_SHAPES[0]) return cannotIn(`spec-graph wrote a ${report.shape.name} report`);
  const duplicate = report.problems.find((problem) => problem.message.startsWith('duplicate document id'));
  if (duplicate !== undefined) return cannotIn(`spec-graph found a ${fold(duplicate.message)}`);
  for (const each of read) {
    if (!report.files.includes(each)) return cannotIn(`spec-graph did not read ${each}`);
  }
  const broken = new Map();
  for (const each of report.findings) {
    if (each.file !== documentName) continue;
    const index = each.line - FIRST_LINK;
    const linkLine = Number.isInteger(index) && index >= 0 && index < links.length;
    if (each.rule !== 'broken-reference' || broken.has(each.line) || !(each.line === MODE_LINE || linkLine)) {
      return cannotIn(`spec-graph reported ${each.rule} at line ${each.line} of the generated document, which the check does not read`);
    }
    broken.set(each.line, each);
  }
  if (!broken.has(MODE_LINE)) {
    return cannotIn(
      'spec-graph bound the mode control, a link to the generated document\'s own title by #Anchor-Links, which differs from the anchor GitHub and Forgejo render in case only, so its run did not read anchors as they render them',
    );
  }
  return broken;
}

// A file that holds anchors, as the checks' own reader reads it in rendered
// mode: { findings, shown(line) }. An entry's line is a second-level heading
// at the first column, or a declared heading or table row the reader shows.
// CommonMark settles which lines are headings before it reads any inline
// HTML, so a tag within a line, in a code span or not, cannot keep the next
// line from being a heading; and a line at the first column that continues
// no paragraph closes a block quote or a list item, with every fence or HTML
// block it holds. So only a block at the top level can hide such a line: a
// code fence, a comment block or front matter, which the reader models, so an
// entry in one is not shown; or a block it does not model, whose first line
// it refuses, as it refuses a line's own structure. Each of those refusals is
// a finding here. A refusal of a tag within a line, or of a block behind > or
// a list item's marker, is not, though slugs-resolve holds a declared file to
// it. And a line at the top level that starts with $$ or \[ and does not close
// it on the line is a finding: a forge's math extension may read it as the
// start of a display-math block, which hides the lines up to its end as a
// code fence does, and the reader models none. Gitea's default does so for
// $$, and for \[ where it is turned on; Forgejo 15 does so only in a wiki,
// so a repository's files on Forgejo are not affected today. One closed on
// its line hides nothing. And a line on which an anchor a forge may render is
// written with a character reference is a finding, as lift() finds it: the
// forge decodes it, and the checks model none of HTML's references.
//
// The reader takes a line indented by spaces for the top level's, where a fence
// or a tag that starts it may open a block. A fence opened on a list item's
// marker line, as in `- ``` `, keeps its lines in the item, in CommonMark,
// while each is blank or indented at least to the item's content, up to its
// closer; the first line that is not closes the item and the fence. Those
// lines are the item's, so the refusal of one as an indented opener is not a
// finding here. Only such a fence is followed, and only up to its closer, so
// any other indented opener stays a finding; and only behind a bullet or the
// number 1, the markers that start a list item even right after a line of a
// paragraph, where 2. continues the paragraph and a fence indented below it
// opens at the top level.
function readEntryFile(file, text) {
  const MATH_BLOCK = /^[ \t]*(?:\$\$(?!.*\$\$)|\\\[(?!.*\\\]))/;
  const LIST_FENCE = /^( {0,3}(?:[-*+]|1[.)]) {1,4})(`{3,}|~{3,})/;
  const { lines, refused } = classify(text);
  const refusedAt = new Map(refused.map((each) => [each.line, each]));
  const inItem = new Set();
  let open;
  for (const { number, text: line } of lines) {
    if (open !== undefined) {
      const indent = /^ */.exec(line)[0].length;
      if (line.trim() !== '' && indent < open.offset) open = undefined;
      else {
        inItem.add(number);
        const closer = /^ *(`{3,}|~{3,})[ \t]*$/.exec(line);
        if (closer !== null && closer[1][0] === open.character && closer[1].length >= open.length && indent <= open.offset + 3) open = undefined;
        continue;
      }
    }
    // The marker line's own refusal is of a fence behind a list item's marker.
    const opens = LIST_FENCE.exec(line);
    if (opens !== null && refusedAt.get(number)?.block === false) {
      open = { offset: opens[1].length, character: opens[2][0], length: opens[2].length };
    }
  }
  const why = new Map();
  for (const each of refused) if (each.block && !(each.opener && inItem.has(each.line))) why.set(each.line, each.text);
  for (const { number, text: line, shown } of lines) {
    if (shown && !why.has(number) && !inItem.has(number) && MATH_BLOCK.test(line)) {
      why.set(number, 'a line that starts with $$ or \\[ and does not close it, which a forge\'s math extension may read as the start of a display-math block, hiding every line up to its end as a code fence does, as Gitea does by default for $$; the checks read no such block, so a display-math block opens and closes on one line, or stands in a code fence');
    }
  }
  // An anchor written with a character reference, which a forge decodes as it
  // renders the anchor, and the checks do not.
  for (const line of lift(lines.map((each) => each.text), lines.map((each) => each.shown)).references) {
    if (!why.has(line)) {
      why.set(line, 'a heading\'s text with & and # or a letter up to ;, or an id, a name or a footnote\'s label with & and # or a letter, which a forge decodes as a character reference as it renders the anchor, and the checks do not: character references in anchors are not supported in rendered mode; write the character itself');
    }
  }
  const findings = [...why.entries()]
    .sort(([a], [b]) => a - b)
    .map(([line, text]) => `${file}:${line}  ${text}; with linkAnchors rendered, links-resolve reads each file that holds anchors so`);
  return { findings, lines, shown: (line) => lines[line - 1]?.shown === true };
}

// 1 as a, 26 as z, 27 as aa: a word of letters only, as a slug's words may be.
function letters(n) {
  let word = '';
  for (let left = n; left > 0; left = Math.floor((left - 1) / 26)) word = String.fromCharCode(97 + ((left - 1) % 26)) + word;
  return word;
}

// --- The checks, and parts of checks, that look across files ------------------

function runnerHeld(name) {
  if (name === 'rule-checks') topicNames(name);
  if (name === 'decision-records') recordNames(name);
  if (name === 'rule-dependencies') ruleDependencies(name);
  if (name === 'slugs-resolve') slugsResolve(name);
  if (name === PROBLEMS) problemRecords(name);
}

// The headings of a register or a topic document that are entries: each
// second-level heading, with where it is: its file and line, and both as one.
function entryHeadings(path) {
  if (!existsSync(join(root, ...path.split('/')))) return [];
  const entries = [];
  readFileSync(join(root, ...path.split('/')), 'utf8')
    .split(/\r?\n/)
    .forEach((line, index) => {
      const heading = /^## (\S+)\s*$/.exec(line);
      if (heading !== null) entries.push({ slug: heading[1], file: path, line: index + 1, where: `${path}:${index + 1}` });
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


// The files of the one tree the checks read, as walkTree in
// anchor-sources.mjs lists them for the rename tool too.
function sourceFiles(directory) {
  return walkTree(directory, tree.skips);
}

// One namespace for every anchor slug: a slug names exactly one rule, todo,
// quantity, principle or, with the problem-records module, shared class, so a citation needs no path. A topic
// document's name is no anchor's. A decision record's slug names one record.
// And every [[slug]] outside Markdown names one of them, or a decision record
// by its whole name.
// The one namespace of anchor slugs, read once, in order: each claim of a
// slug, { claim: { slug, where, what, file, line } }, where a principle and a
// shared class have no file or line, and each problem a declared anchor source has, { problem }.
// slugs-resolve claims and reports from it, and the agreement check of
// links-resolve links to each claim with a file, so both read the same entries.
function namespace() {
  if (namespaceRead !== undefined) return namespaceRead;
  const steps = [];
  const claim = (entry, what) => steps.push({ claim: { slug: entry.slug, where: entry.where, what, file: entry.file, line: entry.line } });
  const problem = (text) => steps.push({ problem: text });
  for (const principle of PRINCIPLES) claim({ slug: principle, where: 'METHOD.md of dev-method' }, `the principle ${principle}`);
  if (config.modules.includes(PROBLEMS)) {
    for (const shared of sharedClasses()) claim({ slug: shared, where: 'checks/problem-classes.md of dev-method' }, `the shared class ${shared}`);
  }
  for (const file of topicFiles()) {
    for (const entry of entryHeadings(`docs/rules/${file}`)) claim(entry, `the rule ${entry.slug}`);
  }
  for (const entry of entryHeadings('docs/todo.md')) claim(entry, `the todo ${entry.slug}`);
  for (const entry of entryHeadings('docs/quantities.md')) claim(entry, `the quantity ${entry.slug}`);

  // The anchors a project declares, from each file and form once. A declared
  // file is plain Markdown the checks can read, and every line it cannot is a
  // finding. Every heading of a declared level, and every row of a table a
  // source reads, is an anchor or a finding. In each file, each anchor's id is
  // the only one of its kind on the rendered page.
  for (const { file, source } of anchorTwice) {
    problem(`${file}  its ${describeSource(source)} are declared twice in anchorSources; declare a file and a form once`);
  }
  const byFile = new Map();
  for (const read of anchorReads) {
    if (!byFile.has(read.file)) {
      const text = readFileSync(join(root, ...read.file.split('/')), 'utf8');
      for (const refused of markdownRefusals(text)) problem(`${read.file}:${refused.line}  ${refused.text}`);
      byFile.set(read.file, { text, anchors: new Map() });
    }
    const { text } = byFile.get(read.file);
    const { anchors: found, problems } = anchorsIn(text, read.source);
    for (const each of problems) problem(`${read.file}:${each.line}  ${each.text}`);
    if (found.length + problems.length === 0) {
      problem(
        `${read.file}  the anchor source of ${describeSource(read.source)} reads nothing here: the file has no ${read.source.heading === undefined ? 'such table, the header compared exactly, case included' : 'heading of that level'}`,
      );
    }
    for (const anchor of found) {
      read.count += 1;
      claim({ slug: anchor.slug, file: read.file, line: anchor.line, where: `${read.file}:${anchor.line}` }, `the anchor ${anchor.slug}`);
      byFile.get(read.file).anchors.set(anchor.slug, anchor);
    }
  }
  for (const [file, { text, anchors: declared }] of byFile) {
    for (const each of renderedIdProblems(text, declared)) problem(`${file}:${each.line}  ${each.text}`);
  }
  namespaceRead = { steps };
  return namespaceRead;
}

function slugsResolve(name) {
  const before = findings;
  const anchors = new Map();
  for (const step of namespace().steps) {
    if (step.problem !== undefined) {
      finding(`${name}: ${step.problem}`);
      continue;
    }
    const { slug, where, what } = step.claim;
    const first = anchors.get(slug);
    if (first === undefined) anchors.set(slug, { where, what });
    else finding(`${name}: ${where}  ${slug} already names ${first.what} at ${first.where}; a slug names one thing in the tree`);
  }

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
              `${name}: ${fromRoot(path)}:${index + 1}  [[${cited}]] names nothing: no rule, todo, quantity, principle, ${config.modules.includes(PROBLEMS) ? 'shared class, ' : ''}anchor the project declares or decision record has that name`,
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
  // What each anchor source read, so a review sees one that reads thousands, or none.
  for (const read of anchorReads) say(`- ${name} read ${count(read.count, 'anchor', 'anchors')} in ${read.file} by the ${read.shown}`);
}

// --- Problem records ------------------------------------------------------------

// The shared classes of the vendored copy.
function sharedClasses() {
  sharedRead ??= classesIn(readFileSync(join(checksDir, 'problem-classes.md'), 'utf8'));
  return sharedRead;
}

// The entries of docs/todo.md, and what their **Class:** lines say:
// { problems: [{ line, says }], entries: [{ slug, classed }] }. A line in a
// fence or a comment is none: topicLines() gives it no text. classes: the
// slugs that are classes.
function todoClasses(classes) {
  const path = join(root, 'docs', 'todo.md');
  const problems = [];
  const entries = [];
  if (!existsSync(path)) return { problems, entries };
  const lines = topicLines(readFileSync(path, 'utf8'));
  let entry;
  let seen = false;
  for (const { number, text, rule } of lines) {
    if (rule !== entry?.slug) {
      entry = { slug: rule, classed: false };
      entries.push(entry);
      seen = false;
    }
    if (!CLASS_LINE.test(text)) continue;
    const value = text.replace(CLASS_LINE, '').trim();
    const slug = CLASS_VALUES.map((form) => form.exec(value)?.[1]).find((each) => each !== undefined);
    if (entry === undefined) problems.push({ line: number, says: 'is a class above the first entry' });
    else if (seen) problems.push({ line: number, says: 'is a second class line in one entry' });
    else if (!NO_CLASS.test(value) && !classes.has(slug)) problems.push({ line: number, says: 'names no class' });
    else entry.classed = true;
    seen = true;
  }
  return { problems, entries };
}

// What the problem-records module asks of the tree: the workflow that judges a
// Declaration is the method's own, copied whole, in each folder a forge reads;
// and a todo's **Class:** line names a class. No description is judged here.
function problemRecords(name) {
  const before = findings;
  const tracked = trackedWorkflows();
  if (tracked === undefined) return;
  const held = WORKFLOWS.filter(({ folder }) => tracked.some((file) => file.startsWith(`${folder}/`) && /\.ya?ml$/.test(file)));
  if (held.length === 0) {
    finding(`${name}: no workflow judges a Declaration: neither ${WORKFLOWS.map(({ folder }) => `${folder}/${WORKFLOW}`).join(' nor ')} is tracked by git`);
  }
  for (const { folder, vendored } of held) {
    const own = `${folder}/${WORKFLOW}`;
    const path = join(root, ...own.split('/'));
    if (!tracked.includes(own) || !existsSync(path) || !lstatSync(path).isFile()) {
      finding(`${name}: ${folder} holds a workflow and no ${WORKFLOW} that git tracks: copy checks/${vendored} there`);
      continue;
    }
    const line = workflowDiffers(readFileSync(join(checksDir, vendored), 'utf8'), readFileSync(path, 'utf8'));
    if (line !== 0) finding(`${name}: ${own}:${line} is not the line of checks/${vendored}`);
  }
  const { problems, entries } = todoClasses(new Set([...sharedClasses(), ...ownClasses]));
  for (const { line, says } of problems) finding(`${name}: docs/todo.md:${line} ${says}`);
  const classed = entries.filter((entry) => entry.classed).length;
  say(`- ${name}: docs/todo.md has ${count(classed, 'entry', 'entries')} with a **Class:** line and ${entries.length - classed} without`);
  if (findings === before) say(`ok ${name}: the workflow is the method's, and every class line names a class`);
  const judges = held.map(({ folder }) => `${folder}/${WORKFLOW}`).join(' and ');
  say(`- ${name}: no description was judged here${judges === '' ? ', and no workflow judges one' : `: that is for ${judges}, at each pull request`}`);
}

// The files git tracks in the two workflow folders, or undefined where that
// cannot be told, and the run cannot be completed.
function trackedWorkflows() {
  const git = spawnSync('git', ['-C', root, 'ls-files', '-z', '--', ...WORKFLOWS.map(({ folder }) => folder)], { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
  if (git.error !== undefined || git.status !== 0) {
    cannot(`${PROBLEMS}: git cannot say which workflows it tracks, so whether one judges a Declaration is unknown`);
    return undefined;
  }
  return git.stdout.split('\0').filter((each) => each !== '');
}

// A run that judges one description. It reads the version, the modules and the
// classes, which it has proved or accepted by now, the rules and the todos a
// Declaration names, and the description; and it says nothing about the rest.
function judge() {
  const event = options['pull-request'];
  if (!config.modules.includes(PROBLEMS)) {
    cannot(`dev-method.json does not list the module ${PROBLEMS}, so there is no Declaration to judge`);
    return;
  }
  if (!applied) {
    finding(`${ALWAYS}: dev-method.json  ${keyProblem ?? 'does not have its keys, and only them, in the order the check requires'}, so the classes and the authors it names are not known`);
    return;
  }
  const text = readInput(event ?? options.description, event === undefined ? '--description' : '--pull-request');
  if (text === undefined) return;
  let body = text;
  if (event !== undefined) {
    let request;
    try {
      request = JSON.parse(text)?.pull_request;
    } catch {
      cannot('--pull-request names a file that is not JSON, so it is no event of a forge');
      return;
    }
    if (request === null || typeof request !== 'object' || Array.isArray(request)) {
      cannot('the event has no pull request, so there is no description to judge');
      return;
    }
    body = request.body;
    const login = request.user?.login;
    const automated = (config.automatedAuthors ?? []).some((each) => accepts('automatedAuthors', each) === undefined && each.login === login);
    if (automated && !declares(body)) {
      say(`ok ${PROBLEMS}: ${JSON.stringify(login)} is an automated author of dev-method.json, whose pull requests need no Declaration`);
      return;
    }
  }
  const own = (config.problemClasses ?? []).filter((each) => accepts('problemClasses', each) === undefined).map((each) => each.name);
  const classes = new Set([...sharedClasses(), ...own]);
  const rules = new Set(topicFiles().flatMap((file) => entryHeadings(`docs/rules/${file}`).map((each) => each.slug)));
  const todosWithClass = new Set(todoClasses(classes).entries.filter((entry) => entry.classed).map((entry) => entry.slug));
  const { problems } = readDeclaration(body, { classes, rules, todos: todosWithClass });
  for (const { line, says } of problems) finding(`${PROBLEMS}: ${line === 0 ? '' : `description line ${line}: `}${says}`);
  if (problems.length === 0) say(`ok ${PROBLEMS}: the Declaration is well formed`);
}

// The text of a file a judging run was given, or undefined, and nothing was judged.
function readInput(path, flag) {
  if (path === '') {
    cannot(`${flag} was given an empty path, so there is nothing to judge`);
    return undefined;
  }
  try {
    const bytes = readFileSync(resolve(path));
    if (isUtf8(bytes)) return bytes.toString('utf8');
    cannot(`${flag} names a file that is not UTF-8`);
  } catch (error) {
    cannot(`${flag} names a file that cannot be read: ${error.code ?? error.message}`);
  }
  return undefined;
}

function count(n, one, many) {
  return `${n} ${n === 1 ? one : many}`;
}
