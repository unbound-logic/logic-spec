// The plan job's check that the test files a mutant's run leaves out as running no code of src/
// (REACHES_NO_SRC of run-tests.mjs) run none (rule mutation-test-bounds). run-tests.test.mjs follows
// their imports, which do not show a script, a process or a worker that a test starts, nor what
// such a script imports. So this runs each of those files once and looks at what was evaluated:
//
// - it copies the repository, its git directory and node_modules included, to a folder that does
//   not exist yet, and edits nothing but that copy;
// - in the copy, each module of src/ first appends its name to one file, the marks, whose absolute
//   path is part of the module's text, before any code of its own. So a mark is left by whatever
//   process evaluates the module, with whatever environment, and also by one that throws or is
//   killed afterwards, and by a copy or a build of the module in another folder. The mark stands on
//   the module's first line, so that no line of it moves;
// - it runs CONTROL first, a test file that does run src/: with no mark from it, the marks do not
//   work, and finding none elsewhere would show nothing;
// - it then runs each file of the list, one after another, so that a mark belongs to one file.
//
// It fails when a file fails, when CONTROL leaves no mark, when a file of the list leaves one, or
// when a file changes a module of the copy, whose mark may then be gone for that file and for those
// after it. It sees only what ran: not a route that a file did not take this time, nor code run from
// a module's text with its mark taken out. A listed file that fails is no evidence either, so it
// fails too.
//
//   node scripts/mutation/src-marks.mjs <a folder outside the repository that does not exist yet>

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

/** A test file that runs code of src/, by a plain import. */
const CONTROL = "test/item-key.test.ts";

/** How long one test file may take: far more than any does, so that a hang names its file before the job's limit. */
const FILE_LIMIT_MS = 5 * 60_000;

const fail = (message) => {
  console.error(`::error::${message}`);
  process.exit(1);
};

const root = process.cwd();
const [target, ...rest] = process.argv.slice(2);
if (!target || rest.length > 0) fail("src-marks takes one argument, a folder that does not exist yet");
const copy = path.resolve(root, target);
if (!path.relative(root, copy).startsWith("..") && !path.isAbsolute(path.relative(root, copy))) fail(`src-marks copies the repository to a folder outside it, not to ${copy}`);
const marks = `${copy}.marks`;
for (const used of [copy, marks]) if (fs.lstatSync(used, { throwIfNoEntry: false })) fail(`src-marks writes only to a copy that it makes, and ${used} exists already`);
// In a linked worktree .git is a file that names the git directory of another checkout, which git
// would then read and write from the copy.
if (!fs.lstatSync(path.join(root, ".git"), { throwIfNoEntry: false })?.isDirectory()) fail("src-marks copies a whole checkout, whose .git is a directory");

const lists = spawnSync(process.execPath, ["scripts/mutation/run-tests.mjs", "--left-out"], { cwd: root, encoding: "utf8" });
if (lists.status !== 0) fail(`run-tests.mjs --left-out failed: ${lists.stderr}`);
const listed = JSON.parse(lists.stdout).REACHES_NO_SRC;
if (!Array.isArray(listed) || listed.length === 0) fail("run-tests.mjs --left-out names no file of REACHES_NO_SRC");
// `node --test` reads a name as a pattern, and one that matches no file passes with nothing run.
for (const file of listed) if (!/^test\/[A-Za-z0-9._/-]+$/.test(file)) fail(`src-marks runs a test file by a name of letters, digits, ".", "_", "-" and "/" under test/, which ${JSON.stringify(file)} is not`);

// Links stay as they are written, so that those of node_modules lead into the copy.
fs.cpSync(root, copy, { recursive: true, verbatimSymlinks: true, preserveTimestamps: true });
const marked = new Map();
const modules = fs.readdirSync(path.join(copy, "src"), { recursive: true, withFileTypes: true }).filter((entry) => !entry.isDirectory());
for (const entry of modules) {
  const file = path.join(entry.parentPath, entry.name);
  const name = path.relative(copy, file).replaceAll("\\", "/");
  if (!entry.isFile() || !name.endsWith(".ts")) fail(`src-marks knows how to mark a .ts module, and ${name} is none`);
  const mark = `import { appendFileSync as leaveSrcMark } from "node:fs"; leaveSrcMark(${JSON.stringify(marks)}, ${JSON.stringify(`${name}\n`)}); `;
  const text = fs.readFileSync(file, "utf8");
  if (text.startsWith("#!")) fail(`src-marks cannot put a mark before the "#!" line of ${name}`);
  marked.set(name, mark + text);
  fs.writeFileSync(file, mark + text);
}

/** The modules of the copy that no longer hold the text that this check gave them. */
const changed = () => [...marked].filter(([name, text]) => {
  const file = path.join(copy, name);
  return !fs.existsSync(file) || fs.readFileSync(file, "utf8") !== text;
}).map(([name]) => name);

/** The modules that left a mark since the last call. */
function takeMarks() {
  const text = fs.existsSync(marks) ? fs.readFileSync(marks, "utf8") : "";
  fs.rmSync(marks, { force: true });
  return [...new Set(text.split("\n").filter((line) => line !== ""))].sort();
}

// The tests run as `npm test` runs them; without NODE_TEST_CONTEXT, which a test runner above this
// one sets, a file reports to its own.
const env = { ...process.env };
delete env.NODE_TEST_CONTEXT;

/** Runs a test file in the copy, and returns why it failed, if it did, and the modules it evaluated. */
function run(file) {
  const start = Date.now();
  const r = spawnSync(process.execPath, ["--test", file], { cwd: copy, env, encoding: "utf8", timeout: FILE_LIMIT_MS, killSignal: "SIGKILL", maxBuffer: 256 * 1024 * 1024 });
  const evaluated = takeMarks();
  const failure = r.error ? r.error.message : r.status === 0 ? undefined : `exit ${r.status ?? r.signal}`;
  console.log(`${file}: ${failure ?? "passes"}, ${((Date.now() - start) / 1000).toFixed(1)} s, evaluated ${evaluated.length === 0 ? "nothing of src/" : evaluated.join(", ")}`);
  if (failure) console.log(`${r.stdout ?? ""}${r.stderr ?? ""}`);
  return { failure, evaluated };
}

const IN_THE_COPY = "in a copy in which the first line of each module of src/ leaves a mark";
const problems = [];
const control = run(CONTROL);
if (control.failure) problems.push(`${CONTROL}, the control, fails ${IN_THE_COPY}: ${control.failure}`);
if (control.evaluated.length === 0) problems.push(`${CONTROL}, the control, runs code of src/ but left no mark, so that no mark from another file shows nothing`);
for (const file of listed) {
  const { failure, evaluated } = run(file);
  if (failure) problems.push(`${file} fails ${IN_THE_COPY}: ${failure}`);
  if (evaluated.length > 0) {
    problems.push(`${file} is in REACHES_NO_SRC of run-tests.mjs but ran ${evaluated.join(", ")}, so it may kill mutants: take it off that list, and if its imports do not show it, add it to RUNS_SRC_OTHERWISE of run-tests.test.mjs with the route`);
  }
  const without = changed();
  if (without.length > 0) {
    problems.push(`${file} changed ${without.join(", ")} of the copy it runs in, so a missing mark shows nothing any more, and no file after it was run: let it write to a folder of its own`);
    break;
  }
}
for (const problem of problems) console.error(`::error::${problem}`);
if (problems.length === 0) console.log(`None of the ${listed.length} test files of REACHES_NO_SRC evaluated a module of src/, and the control did.`);
else process.exitCode = 1;
