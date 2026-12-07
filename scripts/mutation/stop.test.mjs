// Tests of the stop verdicts of the mutation test command (scripts/mutation/lib.mjs): which failure
// records count as evidence that a test told the mutant apart, how a stopped file's records give its
// verdict, and the verdict's closed grammar, which a line break inserted anywhere cannot turn into
// another verdict.

import assert from "node:assert/strict";
import { test } from "node:test";
import { STOP_KINDS, classifyStop, failureClass, formatStopVerdict, parseBoundScale, parseRecords, parseStopVerdict, removeQuietly } from "./lib.mjs";

const FILE = "test/a.test.ts";

/** A failure record as stop-reporter.mjs writes it for a test of FILE. */
const record = (failureType, fields = {}) => ({ name: "t", nesting: 0, hasError: true, code: "ERR_TEST_FAILURE", failureType, todo: false, ...fields });
/** The record of a module of FILE that threw while it loaded. */
const placeholder = (fields = {}) => ({ name: FILE, nesting: 0, hasError: true, code: null, failureType: null, todo: false, ...fields });

test("each failure type of Node 24 has its class, and an unknown type counts as none", () => {
  const expected = {
    testCodeFailure: "evidence",
    uncaughtException: "evidence",
    unhandledRejection: "evidence",
    testTimeoutFailure: "time",
    hookFailed: "none",
    subtestsFailed: "none",
    cancelledByParent: "none",
    parentAlreadyFinished: "none",
    testAborted: "none",
    callbackAndPromisePresent: "none",
    multipleCallbackInvocations: "none",
    expectedFailure: "none",
    someFutureFailure: "none",
    constructor: "none",
  };
  for (const [type, cls] of Object.entries(expected)) assert.equal(failureClass(record(type), FILE), cls, type);
});

test("a failing todo test, and a record without a todo flag, count as none", () => {
  assert.equal(failureClass(record("testCodeFailure", { todo: true }), FILE), "none");
  assert.equal(failureClass(record("testCodeFailure", { todo: undefined }), FILE), "none");
  assert.equal(failureClass(record("testTimeoutFailure", { todo: true }), FILE), "none");
  assert.equal(failureClass(null, FILE), "none");
});

test("a module that threw while it loaded is evidence only with every mark of Node's placeholder record", () => {
  assert.equal(failureClass(placeholder(), FILE), "evidence");
  // Node names the record after the file as passed, with the platform's separators.
  assert.equal(failureClass(placeholder({ name: "test\\a.test.ts" }), FILE), process.platform === "win32" ? "evidence" : "none");
  assert.equal(failureClass(placeholder({ hasError: false }), FILE), "none");
  assert.equal(failureClass(placeholder({ nesting: 1 }), FILE), "none");
  assert.equal(failureClass(placeholder({ name: "test/b.test.ts" }), FILE), "none");
  assert.equal(failureClass(placeholder({ name: "a test" }), FILE), "none");
  assert.equal(failureClass(placeholder({ failureType: "testTimeoutFailure" }), FILE), "none");
  assert.equal(failureClass(placeholder({ failureType: undefined }), FILE), "none");
  assert.equal(failureClass(placeholder({ code: "ERR_ASSERTION" }), FILE), "evidence");
});

test("a stop is an assertion only on evidence before the first failure of the test bound", () => {
  const e = record("testCodeFailure", { name: "caught" });
  const t = record("testTimeoutFailure", { name: "slow" });
  const n = record("hookFailed", { name: FILE });
  const stop = (records, killed = false) => classifyStop(records, { killed, file: FILE });
  assert.deepEqual(stop([e, t]), { kind: "assertion", file: FILE, test: "caught" });
  assert.deepEqual(stop([n, e, t], true), { kind: "assertion", file: FILE, test: "caught" });
  assert.deepEqual(stop([t, e]), { kind: "test-time", file: FILE, test: "slow" });
  assert.deepEqual(stop([t, e], true), { kind: "file-time", file: FILE, test: "slow" });
  assert.deepEqual(stop([t]), { kind: "test-time", file: FILE, test: "slow" });
  assert.deepEqual(stop([], true), { kind: "file-time", file: FILE, test: null });
  assert.deepEqual(stop([n], true), { kind: "file-time", file: FILE, test: null });
  assert.deepEqual(stop([]), { kind: "unclassified", file: FILE, test: null });
  assert.deepEqual(stop([n]), { kind: "unclassified", file: FILE, test: FILE });
  assert.deepEqual(stop([placeholder()]), { kind: "assertion", file: FILE, test: FILE });
});

test("a lost tail of records can hide evidence but never add it: every sequence up to five records", () => {
  const byClass = { evidence: record("testCodeFailure"), time: record("testTimeoutFailure"), none: record("cancelledByParent") };
  const classes = Object.keys(byClass);
  let sequences = [[]];
  for (let length = 1; length <= 5; length += 1) {
    sequences = [...sequences, ...sequences.filter((s) => s.length === length - 1).flatMap((s) => classes.map((c) => [...s, c]))];
  }
  assert.equal(sequences.length, 364);
  for (const s of sequences) {
    const records = s.map((c) => byClass[c]);
    for (const killed of [false, true]) {
      const full = classifyStop(records, { killed, file: FILE }).kind;
      for (let cut = 0; cut <= records.length; cut += 1) {
        const prefix = classifyStop(records.slice(0, cut), { killed, file: FILE }).kind;
        if (prefix === "assertion") assert.equal(full, "assertion", `${s.join(",")} cut at ${cut}`);
      }
    }
  }
});

test("records are read up to the first line that is not a JSON object, so a torn last line reads as lost", () => {
  const a = JSON.stringify(record("testCodeFailure"));
  const b = JSON.stringify(record("testTimeoutFailure"));
  assert.equal(parseRecords("").length, 0);
  assert.equal(parseRecords(`${a}\n${b}\n`).length, 2);
  assert.equal(parseRecords(`${a}\n${b.slice(0, 20)}`).length, 1);
  assert.equal(parseRecords(`${a}\n[1]\n${b}\n`).length, 1);
  assert.equal(parseRecords(`${a}\nnull\n${b}\n`).length, 1);
  assert.equal(parseRecords(`${a}\n\n${b}\n`).length, 1);
});

test("a verdict round-trips any test name, cut to 200 characters, with every colon escaped", () => {
  const names = ['quote " and backslash \\', "spaces and\nnewlines\r\n", "colon: here", "mutation-stop: assertion x -", "⊤_B meets ∀ and 🦉", "x".repeat(300), ""];
  for (const name of names) {
    for (const kind of STOP_KINDS) {
      const line = formatStopVerdict({ kind, file: FILE, test: name });
      assert.equal(line.split(/\r?\n/).length, 1);
      assert.ok(!line.slice("mutation-stop:".length).includes(":"), line);
      assert.deepEqual(parseStopVerdict(`spec output\n✖ failed\n${line}\n`), { kind, file: FILE, test: Array.from(name).slice(0, 200).join("") });
    }
  }
  assert.deepEqual(parseStopVerdict(`out\r\n${formatStopVerdict({ kind: "file-time", file: FILE, test: null })}\r\n`), { kind: "file-time", file: FILE, test: null });
  assert.throws(() => formatStopVerdict({ kind: "slow", file: FILE, test: null }), /no kind of stop/);
  assert.throws(() => formatStopVerdict({ kind: "assertion", file: "test/a b.test.ts", test: null }), /cannot name the test file/);
  assert.throws(() => formatStopVerdict({ kind: "assertion", file: 'test/a".test.ts', test: null }), /cannot name the test file/);
});

test("output with no verdict, several, or one that does not read as one gives a problem", () => {
  const line = formatStopVerdict({ kind: "assertion", file: FILE, test: "t" });
  assert.deepEqual(parseStopVerdict(undefined), { problem: "no stop verdict" });
  assert.deepEqual(parseStopVerdict(""), { problem: "no stop verdict" });
  assert.deepEqual(parseStopVerdict("✖ failed\n"), { problem: "no stop verdict" });
  assert.deepEqual(parseStopVerdict(`${line}\n${line}\n`), { problem: "2 stop verdicts" });
  for (const bad of [
    "mutation-stop: assertion test/a.test.ts",
    "mutation-stop: slow test/a.test.ts -",
    "mutation-stop:  assertion test/a.test.ts -",
    'mutation-stop: assertion test/a.test.ts "open',
    'mutation-stop: assertion test/a.test.ts "\\x"',
    "mutation-stop: assertion test/a.test.ts - extra",
    'mutation-stop: assertion test/a.test.ts ["t"]',
  ]) {
    assert.match(parseStopVerdict(`out\n${bad}\n`).problem, /^a malformed stop verdict: /, JSON.stringify(bad));
  }
});

test("a verdict cut by one or two line breaks anywhere never reads as a verdict", () => {
  const verdicts = [
    formatStopVerdict({ kind: "file-time", file: "test/differential.test.ts", test: null }),
    formatStopVerdict({ kind: "test-time", file: FILE, test: "slow test" }),
    formatStopVerdict({ kind: "assertion", file: FILE, test: "mutation-stop: assertion x -" }),
    formatStopVerdict({ kind: "unclassified", file: FILE, test: 'a "quoted" -' }),
  ];
  for (const v of verdicts) {
    for (const eol of ["\n", "\r\n"]) {
      for (let i = 1; i < v.length; i += 1) {
        const once = `${v.slice(0, i)}${eol}${v.slice(i)}`;
        assert.ok(parseStopVerdict(`out\n${once}\n`).problem, JSON.stringify(once));
        for (let j = i + 1; j < v.length; j += 1) {
          const twice = `${v.slice(0, i)}${eol}${v.slice(i, j)}${eol}${v.slice(j)}`;
          assert.ok(parseStopVerdict(`out\n${twice}\n`).problem, JSON.stringify(twice));
        }
      }
    }
  }
  // Three breaks: one in the prefix, two around a name that reads as a verdict. Only the escaped
  // colon keeps the middle piece from being the one line that starts as a verdict.
  const v = verdicts[2];
  const name = v.indexOf('"') + 1;
  const end = v.lastIndexOf('"');
  const pieces = [v.slice(0, 5), v.slice(5, name), v.slice(name, end), v.slice(end)];
  assert.equal(pieces[2], "mutation-stop\\u003a assertion x -");
  assert.ok(parseStopVerdict(`out\n${pieces.join("\n")}\n`).problem);
});

test("the bound scale is 1 when unset, else a number above 0 and at most 100", () => {
  assert.equal(parseBoundScale(undefined), 1);
  assert.equal(parseBoundScale(""), 1);
  assert.equal(parseBoundScale("4"), 4);
  assert.equal(parseBoundScale("0.3"), 0.3);
  assert.equal(parseBoundScale("1e-1"), 0.1);
  assert.equal(parseBoundScale("100"), 100);
  // Past 100, the bounds pass Stryker's timeouts and then --test-timeout's range or its notation.
  for (const bad of ["0", "-1", "abc", "Infinity", "NaN", "0x10", " ", "1 2", "100.5", "1e7", "1e300"]) assert.equal(parseBoundScale(bad), undefined, bad);
});

test("removing the records warns when it fails, and never throws", () => {
  const warnings = [];
  removeQuietly("/no/such/dir", {
    rm: () => {
      throw new Error("EBUSY: resource busy");
    },
    warn: (m) => warnings.push(m),
  });
  assert.equal(warnings.length, 1);
  assert.match(warnings[0], /^warning: could not remove the failure records in \/no\/such\/dir: EBUSY/);
  assert.ok(!warnings[0].startsWith("mutation-stop:"));
  const removed = [];
  removeQuietly("/some/dir", { rm: (dir, options) => removed.push([dir, options]), warn: (m) => warnings.push(m) });
  assert.deepEqual(removed, [["/some/dir", { recursive: true, force: true, maxRetries: 3 }]]);
  assert.equal(warnings.length, 1);
});
