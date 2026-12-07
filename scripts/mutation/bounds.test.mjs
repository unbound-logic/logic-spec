// Tests of the time bounds of the mutation test command (scripts/mutation/lib.mjs, "time bounds"):
// each file's bound relative to its dry-run time above a floor, the command's deadline before
// Stryker's timeout, the timeout settings Stryker is given at a scale, and the dry-run record, which
// a mutant run refuses unless it names exactly the test files the command runs. The repository's
// own stryker.config.json is checked against the construction the deadline rests on: while a mutant
// run is at most timeoutFactor times slower than its dry run, the deadline cuts no file's own bound
// short, at the scale of a shard's run and of a confirmation rerun.

import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";
import {
  DEADLINE_MARGIN_MS,
  FILE_FLOOR_MS,
  TEST_FLOOR_MS,
  commandDeadline,
  fileBounds,
  formatDryRun,
  parseDryRun,
  readTimeouts,
  strykerTimeouts,
} from "./lib.mjs";

const CONFIG = fs.readFileSync(new URL("../../stryker.config.json", import.meta.url), "utf8");

test("a file's bound is the floor, or its factor times its dry-run time when that is more, times the scale", () => {
  assert.deepEqual(fileBounds({ scale: 1, factor: 10 }), { testMs: TEST_FLOOR_MS, fileMs: FILE_FLOOR_MS });
  assert.deepEqual(fileBounds({ scale: 1, factor: 10, dryMs: 200 }), { testMs: TEST_FLOOR_MS, fileMs: FILE_FLOOR_MS });
  assert.deepEqual(fileBounds({ scale: 1, factor: 10, dryMs: 2000 }), { testMs: 20000, fileMs: FILE_FLOOR_MS });
  assert.deepEqual(fileBounds({ scale: 1, factor: 10, dryMs: 13600 }), { testMs: 136000, fileMs: 136000 });
  assert.deepEqual(fileBounds({ scale: 4, factor: 10, dryMs: 200 }), { testMs: 4 * TEST_FLOOR_MS, fileMs: 4 * FILE_FLOOR_MS });
  assert.deepEqual(fileBounds({ scale: 0.1, factor: 10, dryMs: 6000 }), { testMs: 6000, fileMs: 6000 });
  // Rounded up to whole milliseconds.
  assert.deepEqual(fileBounds({ scale: 1, factor: 10, dryMs: 4000.04 }), { testMs: 40001, fileMs: 40001 });
});

test("Stryker is given the timeout settings times the scale, its fixed part rounded up", () => {
  assert.deepEqual(strykerTimeouts({ factor: 10, ms: 40000 }, 1), { factor: 10, ms: 40000 });
  assert.deepEqual(strykerTimeouts({ factor: 10, ms: 40000 }, 4), { factor: 40, ms: 160000 });
  assert.deepEqual(strykerTimeouts({ factor: 10, ms: 40001 }, 0.1), { factor: 1, ms: 4001 });
});

test("the deadline is Stryker's timeout for the dry run's time, less the margin", () => {
  assert.equal(commandDeadline({ factor: 10, ms: 40000 }, 40400), 10 * 40400 + 40000 - DEADLINE_MARGIN_MS);
  assert.equal(commandDeadline({ factor: 40, ms: 160000 }, 20000), 40 * 20000 + 160000 - DEADLINE_MARGIN_MS);
});

test("the timeout settings need a factor of at least 1 and room for the floor and the margin", () => {
  assert.deepEqual(readTimeouts('{ "timeoutFactor": 10, "timeoutMS": 40000 }'), { factor: 10, ms: 40000 });
  assert.deepEqual(readTimeouts(`{ "timeoutFactor": 1, "timeoutMS": ${FILE_FLOOR_MS + DEADLINE_MARGIN_MS} }`), { factor: 1, ms: FILE_FLOOR_MS + DEADLINE_MARGIN_MS });
  for (const [text, why] of [
    ['{ "timeoutMS": 40000 }', /timeoutFactor must be a number of at least 1, not undefined/],
    ['{ "timeoutFactor": 0.5, "timeoutMS": 40000 }', /timeoutFactor must be a number of at least 1, not 0\.5/],
    ['{ "timeoutFactor": "10", "timeoutMS": 40000 }', /timeoutFactor must be/],
    ['{ "timeoutFactor": 10 }', /timeoutMS must be a whole number of at least 35000, not undefined/],
    [`{ "timeoutFactor": 10, "timeoutMS": ${FILE_FLOOR_MS + DEADLINE_MARGIN_MS - 1} }`, /timeoutMS must be a whole number of at least 35000/],
    ['{ "timeoutFactor": 10, "timeoutMS": 40000.5 }', /timeoutMS must be a whole number/],
  ]) {
    assert.throws(() => readTimeouts(text), why, text);
  }
  assert.throws(() => readTimeouts("not json"));
});

test("with the repository's settings, the deadline cuts no file's bound short while a run is at most timeoutFactor times slower than its dry run", () => {
  const timeouts = readTimeouts(CONFIG);
  const { factor } = timeouts;
  for (const scale of [1, 4]) {
    const stryker = strykerTimeouts(timeouts, scale);
    for (const total of [0, 500, 5000, 16200, 22000, 40400, 70000]) {
      for (const share of [0, 0.05, 0.23, 0.34, 0.5, 1]) {
        const dryMs = share * total;
        // The files before it took at most `factor` times their dry-run time; this one its own bound.
        const before = factor * (total - dryMs);
        const reach = before + fileBounds({ scale, factor, dryMs }).fileMs;
        assert.ok(reach <= commandDeadline(stryker, total), `scale ${scale}, dry run ${total} ms, file ${dryMs} ms: ${reach} ms past the deadline ${commandDeadline(stryker, total)} ms`);
      }
    }
  }
});

test("a dry-run record round-trips, and one that is not a record or names other files is refused", () => {
  const order = ["test/a.test.ts", "test/b.test.ts"];
  const text = formatDryRun(
    new Map([
      ["test/a.test.ts", 210],
      ["test/b.test.ts", 6000],
    ]),
    6400,
  );
  const read = parseDryRun(text, order);
  assert.equal(read.total, 6400);
  assert.deepEqual([...read.files], [
    ["test/a.test.ts", 210],
    ["test/b.test.ts", 6000],
  ]);
  const bad = (record) => JSON.stringify(record);
  for (const [record, why] of [
    [bad({ format: 2, total: 1, files: {} }), /no dry-run record of format 1/],
    [bad({ format: 1, total: -1, files: {} }), /its total is no time/],
    [bad({ format: 1, total: 1, files: [] }), /its files are no object/],
    [bad({ format: 1, total: 1, files: { "test/a.test.ts": 1, "test/b.test.ts": "2" } }), /the time of "test\/b\.test\.ts" is no time/],
    [bad({ format: 1, total: 1, files: { "test/a.test.ts": 1 } }), /missing \["test\/b\.test\.ts"\]/],
    [bad({ format: 1, total: 1, files: { "test/a.test.ts": 1, "test/b.test.ts": 2, "test/c.test.ts": 3 } }), /extra \["test\/c\.test\.ts"\]/],
    ["null", /no dry-run record/],
  ]) {
    assert.throws(() => parseDryRun(record, order), why, record);
  }
  assert.throws(() => parseDryRun('{ "format": 1, "total"', order));
});
