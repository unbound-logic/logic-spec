// Tests of the time bounds of the mutation test command (scripts/mutation/lib.mjs, "time bounds"):
// each file's bound relative to its dry-run time above a floor, the command's deadline before
// Stryker's timeout, the timeout settings Stryker is given at a scale, and the dry-run record, which
// a mutant run refuses unless it names exactly the test files the command runs. The repository's
// own stryker.config.json is checked against the construction the deadline rests on: while a mutant
// run is at most timeoutFactor times slower than its dry run, the deadline cuts no file's own bound
// short, at the scale of a shard's run and of a confirmation rerun. The margins a run's ratio record
// gives feed only a warning, so a line that cannot be read is skipped, never fatal. The heap cap is
// checked against the mutation workflow's concurrency and a runner's memory. Every run step of every
// workflow turns core dumps off first. The workflows are read in the subset of YAML they are
// written in, and a line outside it fails the test rather than leave a step unread.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import { test } from "node:test";
import {
  BUDGET_STOP,
  DEADLINE_MARGIN_MS,
  DRY_RUN_SCALE,
  FILE_FLOOR_MS,
  HEAP_CAP_MB,
  HEAP_OVERHEAD_MB,
  HEAP_PEAK_LIMIT,
  HEAP_ROOM,
  MAX_DEADLINE_AHEAD_MS,
  RUNNER_MEMORY_MB,
  TEST_FLOOR_MS,
  commandDeadline,
  dryRunScale,
  fileBounds,
  fitsDeadline,
  formatDryRun,
  formatMargins,
  formatRatio,
  formatStopVerdict,
  margins,
  parseDryRun,
  parseHeapPeak,
  parseRatios,
  parseRunDeadline,
  parseStopVerdict,
  parseTimeLeft,
  readTimeouts,
  strykerTimeouts,
} from "./lib.mjs";

const CONFIG = fs.readFileSync(new URL("../../stryker.config.json", import.meta.url), "utf8");
const WORKFLOW = fs.readFileSync(new URL("../../.github/workflows/mutation.yml", import.meta.url), "utf8");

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
    { heap: new Map([["test/a.test.ts", 1000], ["test/b.test.ts", 2000]]) },
  );
  assert.deepEqual(JSON.parse(text).heap, { "test/a.test.ts": 1000, "test/b.test.ts": 2000 });
  const read = parseDryRun(text, order);
  assert.equal(read.total, 6400);
  assert.deepEqual([...read.files], [
    ["test/a.test.ts", 210],
    ["test/b.test.ts", 6000],
  ]);
  const bad = (record) => JSON.stringify(record);
  for (const [record, why] of [
    [bad({ format: 1, total: 1, files: {} }), /no dry-run record of format 2/],
    [bad({ format: 2, total: -1, files: {} }), /its total is no time/],
    [bad({ format: 2, total: 1, files: [] }), /its files are no object/],
    [bad({ format: 2, total: 1, files: { "test/a.test.ts": 1, "test/b.test.ts": "2" } }), /the time of "test\/b\.test\.ts" is no time/],
    [bad({ format: 2, total: 1, files: { "test/a.test.ts": 1 } }), /missing \["test\/b\.test\.ts"\]/],
    [bad({ format: 2, total: 1, files: { "test/a.test.ts": 1, "test/b.test.ts": 2, "test/c.test.ts": 3 } }), /extra \["test\/c\.test\.ts"\]/],
    ["null", /no dry-run record/],
  ]) {
    assert.throws(() => parseDryRun(record, order), why, record);
  }
  assert.throws(() => parseDryRun('{ "format": 2, "total"', order));
});

test("a mutant run's ratio line holds the largest ratio over the files that passed whose bound is relative, and the command's ratio", () => {
  // At factor 10, b's 4 s give it bounds of 40 s, above both floors; a's 0.2 s leave it at the floors.
  const dry = parseDryRun(formatDryRun(new Map([["test/a.test.ts", 200], ["test/b.test.ts", 4000]]), 4400, { factor: 10, scale: 1 }), ["test/a.test.ts", "test/b.test.ts"]);
  assert.equal(dry.factor, 10);
  assert.equal(dry.scale, 1);
  const line = (passed, elapsed) => JSON.parse(formatRatio(new Map(passed), dry, elapsed, 10));
  assert.deepEqual(line([["test/a.test.ts", 500], ["test/b.test.ts", 9000]], 9600), { passed: 2, max: 2.25, file: "test/b.test.ts", elapsed: 2.182 });
  assert.deepEqual(line([["test/a.test.ts", 300], ["test/b.test.ts", 12000]], 12400), { passed: 2, max: 3, file: "test/b.test.ts", elapsed: 2.818 });
  assert.deepEqual(line([["test/a.test.ts", 5000]], 5100), { passed: 1, max: null, file: null, elapsed: 1.159 }, "a file at the floors gives no ratio");
  assert.deepEqual(line([], 30000), { passed: 0, max: null, file: null, elapsed: 6.818 });
  // A file just above the test floor's share counts; one at it does not.
  const edge = parseDryRun(formatDryRun(new Map([["test/a.test.ts", 1500], ["test/b.test.ts", 1501]]), 3001), ["test/a.test.ts", "test/b.test.ts"]);
  assert.equal(JSON.parse(formatRatio(new Map([["test/a.test.ts", 3000], ["test/b.test.ts", 1501]]), edge, 4501, 10)).file, "test/b.test.ts");
  assert.equal(formatRatio(new Map(), parseDryRun(formatDryRun(new Map([["test/a.test.ts", 0]]), 0), ["test/a.test.ts"]), 10, 10), '{"passed":0,"max":null,"file":null,"elapsed":null}\n');
});

test("a ratio record is read line by line, and a line that does not read as one is skipped and counted, never fatal", () => {
  const good = '{"passed":2,"max":2.5,"file":"test/a.test.ts","elapsed":2.1}';
  const text = [
    good,
    '{"passed":0,"max":null,"file":null,"elapsed":0.4}',
    '{"passed":1,"max":1.2,"fi', // torn by a kill
    "not json",
    "null",
    "[1,2]",
    '{"passed":-1,"max":1,"file":"x","elapsed":1}',
    '{"passed":1,"max":"2","file":"x","elapsed":1}',
    '{"passed":1,"max":2,"file":3,"elapsed":1}',
    '{"passed":1,"max":2,"file":"x","elapsed":-1}',
    "",
    "   ",
  ].join("\r\n");
  const { runs, skipped } = parseRatios(text);
  assert.equal(runs.length, 2);
  assert.equal(skipped, 8);
  assert.deepEqual(parseRatios(undefined), { runs: [], skipped: 0 });
  assert.deepEqual(parseRatios(""), { runs: [], skipped: 0 });
});

test("a run's margins name its slowest file with its bound and the largest ratios, and flag a ratio past half the room, the factor times the scale", () => {
  const dry = formatDryRun(new Map([["test/a.test.ts", 200], ["test/differential.test.ts", 13600]]), 40400, { factor: 10, scale: 1 });
  const ratios = ['{"passed":3,"max":2.2,"file":"test/differential.test.ts","elapsed":2.5}', '{"passed":1,"max":4.9,"file":"test/a.test.ts","elapsed":0.2}', "torn{"].join("\n");
  const m = margins(dry, ratios);
  assert.deepEqual(m, {
    totalMs: 40400,
    factor: 10,
    scale: 1,
    room: 10,
    slowest: { file: "test/differential.test.ts", dryMs: 13600, fileMs: 136000 },
    max: { ratio: 4.9, file: "test/a.test.ts" },
    maxElapsed: 2.5,
    heap: null,
    runs: 2,
    skipped: 1,
    tight: false,
  });
  assert.equal(
    formatMargins("shard 7 first pass", m),
    "shard 7 first pass: D 40.4 s, slowest test/differential.test.ts 13.6 s -> bound 136.0 s, max t/d 4.9 (test/a.test.ts), max elapsed/D 2.5, factor 10, scale 1, heap -, 2 run(s), 1 line(s) skipped",
  );
  // The dry run's largest heap peak, against the limit the dry run refuses above.
  const measured = formatDryRun(new Map([["test/a.test.ts", 200], ["test/b.test.ts", 300]]), 600, { factor: 10, scale: 1, heap: new Map([["test/a.test.ts", 150382496], ["test/b.test.ts", 2 ** 20]]) });
  assert.deepEqual(margins(measured, undefined).heap, { peak: 150382496, file: "test/a.test.ts" });
  assert.match(formatMargins("shard 0 first pass", margins(measured, undefined)), /, heap 143\.4\/256\.0 MiB \(test\/a\.test\.ts\), 0 run\(s\)$/);
  assert.equal(margins(dry, '{"passed":1,"max":5.1,"file":"test/a.test.ts","elapsed":1}').tight, true);
  assert.equal(margins(dry, '{"passed":0,"max":null,"file":null,"elapsed":5.1}').tight, true);
  assert.equal(margins(dry, '{"passed":0,"max":null,"file":null,"elapsed":5}').tight, false);
  // A rerun at scale 4 has four times the room.
  const wide = formatDryRun(new Map([["test/a.test.ts", 200]]), 400, { factor: 10, scale: 4 });
  assert.equal(margins(wide, '{"passed":1,"max":19.9,"file":"test/a.test.ts","elapsed":1}').tight, false);
  assert.equal(margins(wide, '{"passed":1,"max":20.1,"file":"test/a.test.ts","elapsed":1}').tight, true);
  assert.equal(margins(wide, undefined).room, 40);
  // A record without a scale counts as scale 1.
  assert.equal(margins(formatDryRun(new Map([["test/a.test.ts", 200]]), 400, { factor: 10 }), undefined).room, 10);
});

test("margins without a readable dry-run record leave their fields empty, and never throw", () => {
  for (const dry of [undefined, "{", "null", '{"total":"x"}']) {
    const m = margins(dry, '{"passed":1,"max":9,"file":"test/a.test.ts","elapsed":9}');
    assert.equal(m.totalMs, null, String(dry));
    assert.equal(m.tight, false, "no factor, so no warning");
    assert.equal(formatMargins("shard 0 first pass", m), "shard 0 first pass: no dry-run record");
  }
  assert.deepEqual(margins(formatDryRun(new Map(), 0), undefined).slowest, null);
});

test("the dry run that records takes its bounds at a scale of at least 4, so that it measures a slow runner rather than stops it", () => {
  assert.equal(DRY_RUN_SCALE, 4);
  assert.deepEqual([0.1, 1, 4, 25].map(dryRunScale), [4, 4, 4, 25]);
  assert.equal(fileBounds({ scale: dryRunScale(1), factor: 10 }).fileMs, 4 * FILE_FLOOR_MS);
});

test("the plan job's dry run, with every mutant planted, has the bounds of a shard's dry run and more than Stryker's own five minutes", () => {
  const lines = WORKFLOW.split(/\r?\n/).map((l) => l.trim());
  const runs = lines.flatMap((l, i) => (/npx stryker run --dryRunOnly/.test(l) ? [i] : []));
  assert.equal(runs.length, 1, "the plan job's one dry run");
  const start = lines.lastIndexOf("run: |", runs[0]);
  assert.ok(lines.slice(start, runs[0]).includes(`export MUTATION_BOUND_SCALE="${DRY_RUN_SCALE}"`), "the step exports the scale of a recording dry run");
  const minutes = Number(/ --dryRunTimeoutMinutes (\d+) /.exec(lines[runs[0]])?.[1]);
  const job = Number(/^\s+timeout-minutes: (\d+)/m.exec(WORKFLOW.slice(WORKFLOW.search(/^ {2}plan:/m)))?.[1]);
  assert.ok(minutes > 5 && minutes <= job / 2, `${minutes} minutes, over Stryker's 5 and at most half the job's ${job}`);
});

test("each Stryker run of a shard takes the timeout settings run-tests' --limits gives for the step's own scale", () => {
  const lines = WORKFLOW.split(/\r?\n/);
  const runs = lines.flatMap((l, i) => (/npx stryker run --mutate/.test(l) ? [i] : []));
  assert.equal(runs.length, 2, "the first pass and the rerun");
  for (const i of runs) {
    let start = i;
    while (start > 0 && !/^\s+run: \|$/.test(lines[start])) start -= 1;
    const step = lines.slice(start, i).map((l) => l.trim());
    const at = (re) => step.findIndex((l) => re.test(l));
    const scale = at(/^export MUTATION_BOUND_SCALE="\$[A-Z_]+"$/);
    const limits = at(/^limits=\$\(node scripts\/mutation\/run-tests\.mjs --limits\)$/);
    const factor = at(/^timeout_factor=\$\(echo "\$limits" \| sed -n 's\/\^timeout_factor=\/\/p'\)$/);
    const ms = at(/^timeout_ms=\$\(echo "\$limits" \| sed -n 's\/\^timeout_ms=\/\/p'\)$/);
    assert.ok(scale >= 0 && scale < limits && limits < factor && limits < ms, `line ${i + 1}: the step exports its scale, then reads --limits, then the timeout settings from it`);
    assert.match(lines[i], / --timeoutFactor "\$timeout_factor" --timeoutMS "\$timeout_ms"(\s|$)/, `line ${i + 1}`);
  }
});

test("the rerun refuses a rerun scale from the plan that is not a number, rather than run at scale 1", () => {
  const lines = WORKFLOW.split(/\r?\n/).map((l) => l.trim());
  const guard = lines.findIndex((l) => l.startsWith('case "$CONFIRM_SCALE" in '));
  const exported = lines.indexOf('export MUTATION_BOUND_SCALE="$CONFIRM_SCALE"');
  assert.ok(guard >= 0 && exported > guard, "the step refuses the scale before it exports it");
  assert.match(lines[guard], /^case "\$CONFIRM_SCALE" in ''\|\*\[!0-9\.\]\*\) echo "::error::[^"]*"; exit 1 ;; esac$/);
  if (process.platform === "win32") return;
  for (const [value, status] of [["", 1], ["4", 0], ["0.4", 0], ["four", 1], ["4 ", 1], ["-4", 1]]) {
    const r = spawnSync("bash", ["-c", lines[guard]], { env: { ...process.env, CONFIRM_SCALE: value }, encoding: "utf8" });
    assert.equal(r.status, status, `CONFIRM_SCALE=${JSON.stringify(value)}: ${r.stdout}${r.stderr}`);
  }
});

test("the heap cap leaves the room it promises, and four files at once with it stay within half a runner's memory", () => {
  const workflow = fs.readFileSync(new URL("../../.github/workflows/mutation.yml", import.meta.url), "utf8");
  const concurrency = Number(/^\s*CONCURRENCY:\s*(\d+)\s*$/m.exec(workflow)?.[1]);
  assert.ok(Number.isInteger(concurrency) && concurrency >= 1, "the mutation workflow sets CONCURRENCY");
  assert.ok(Number.isInteger(HEAP_CAP_MB) && HEAP_CAP_MB > 0);
  assert.ok(HEAP_ROOM >= 4, "a mutant run has room for four times the dry run's peak at least");
  assert.equal(HEAP_PEAK_LIMIT, (HEAP_CAP_MB / HEAP_ROOM) * 2 ** 20);
  assert.ok(
    concurrency * (HEAP_CAP_MB + HEAP_OVERHEAD_MB) <= RUNNER_MEMORY_MB / 2,
    `${concurrency} files at once, each ${HEAP_CAP_MB} + ${HEAP_OVERHEAD_MB} MiB, pass half of a runner's ${RUNNER_MEMORY_MB} MiB`,
  );
});

test("a heap reporter's line reads as a whole number of bytes, and anything else as none", () => {
  assert.equal(parseHeapPeak('{"peak":150382496}\n'), 150382496);
  assert.equal(parseHeapPeak('{"peak":0}'), 0);
  for (const text of [undefined, "", "{", "null", "[]", "{}", '{"peak":-1}', '{"peak":1.5}', '{"peak":"1"}', '{"peak":1e300}', '{"peak":1}\n{"peak":2}']) {
    assert.equal(parseHeapPeak(text), undefined, String(text));
  }
});

/**
 * A workflow read as a tree, in the subset of YAML the workflows are written in, so that no step
 * escapes the checks below by a form they do not read. Every line is a blank line, a comment, a key,
 * a list item or a line of a `|` block, and any other line throws, naming the file and line:
 * - a key is `name:` at the indentation of its mapping, its name made of letters, digits, `_` and
 *   `-`, followed by nothing (a block nested deeper on the next lines, or no value), by ` |` (a
 *   block of the lines indented deeper than the key, the first setting the block's indentation), or
 *   by a space and a scalar;
 * - a list item is `- ` at the indentation of its list, followed by a key, which starts a mapping
 *   whose keys sit two columns further in, or by a scalar;
 * - a scalar, with an optional comment after it, is plain, starting with a letter, a digit or one of
 *   `$ _ . / ( ~` and holding no `: ` and no final `:`; or quoted, single or double, closed on its
 *   line; or a flow list `[…]` of plain words or double-quoted strings.
 * So a flow mapping, a quoted or explicit (`? `) key, a space before a key's colon, more than one
 * space after a dash, a tab, an anchor, alias or tag, a block other than `|`, a plain scalar that
 * runs on to the next line and a list item at the indentation of a mapping's keys all throw, and so
 * does a key given twice in one mapping. A form the workflows come to need is added here, by name.
 */
function readWorkflow(file, text) {
  const source = text.split(/\r?\n/);
  if (source.at(-1) === "") source.pop();
  const lines = [...source];
  let i = 0;
  const fail = (why, at = i) => {
    throw new Error(`${file}:${at + 1}: ${why}: ${JSON.stringify(source[at] ?? "")}`);
  };
  const indent = (line) => /^ */.exec(line)[0].length;
  const skip = () => {
    while (i < lines.length && /^ *(?:#.*)?$/.test(lines[i])) i += 1;
  };
  const KEY = /^([A-Za-z_][\w-]*):(?: (.*))?$/;
  const scalar = (text, at) => {
    const quoted = /^("(?:[^"\\]|\\.)*"|'(?:[^']|'')*')(?: +#.*)?$/.exec(text);
    if (quoted !== null) return { kind: "scalar", text: quoted[1].slice(1, -1), line: at + 1 };
    const flow = /^\[([^[\]{}]*)\](?: +#.*)?$/.exec(text);
    if (flow !== null) {
      const items = flow[1].split(",").map((item) => item.trim());
      if (!items.every((item) => /^[\w./*-]+$|^"[^"\\]*"$/.test(item))) fail("a flow list that holds more than plain words and double-quoted strings", at);
      return { kind: "flow", items, line: at + 1 };
    }
    const plain = /^(.*?)(?: +#.*)?$/.exec(text)[1];
    if (!/^[A-Za-z0-9$_./(~]/.test(plain) || /: |:$|\t/.test(plain)) fail("a value that is no plain, quoted or flow-list scalar of the subset", at);
    return { kind: "scalar", text: plain.trimEnd(), line: at + 1 };
  };
  const readBlock = (ind, at) => {
    const text = [];
    let inner;
    while (i < lines.length) {
      const line = lines[i];
      if (/^ *$/.test(line)) {
        text.push("");
        i += 1;
        continue;
      }
      const n = indent(line);
      if (inner === undefined) {
        if (n <= ind) break;
        inner = n;
      }
      if (n < inner) {
        if (n > ind) fail("a line of a | block indented less than its first line");
        break;
      }
      text.push(line.slice(inner));
      i += 1;
    }
    if (inner === undefined) fail("a | block with no line", at);
    while (text.at(-1) === "") text.pop();
    return { kind: "block", lines: text, line: at + 1 };
  };
  const readValue = (rest, ind, at) => {
    if (rest === undefined) {
      skip();
      if (i >= lines.length || indent(lines[i]) <= ind) return { kind: "empty", line: at + 1 };
      const inner = indent(lines[i]);
      return lines[i].slice(inner).startsWith("- ") ? readList(inner) : readMap(inner);
    }
    if (rest === "|") return readBlock(ind, at);
    return scalar(rest, at);
  };
  const readMap = (ind) => {
    const entries = new Map();
    for (;;) {
      skip();
      if (i >= lines.length || indent(lines[i]) < ind) break;
      if (indent(lines[i]) > ind) fail("a line indented deeper than the keys of its mapping");
      const key = KEY.exec(lines[i].slice(ind));
      if (key === null) fail(lines[i].slice(ind).startsWith("- ") ? "a list item at the indentation of a mapping's keys" : "a line that is no key of the subset");
      if (entries.has(key[1])) fail(`the key ${key[1]} given twice in one mapping`);
      const at = i;
      i += 1;
      entries.set(key[1], { line: at + 1, value: readValue(key[2], ind, at) });
    }
    return { kind: "map", entries };
  };
  const readList = (ind) => {
    const items = [];
    for (;;) {
      skip();
      if (i >= lines.length || indent(lines[i]) < ind) break;
      if (indent(lines[i]) > ind) fail("a line indented deeper than the items of its list");
      const rest = lines[i].slice(ind);
      if (!rest.startsWith("- ")) fail("a line that is no item of its list");
      const at = i;
      if (KEY.test(rest.slice(2))) {
        lines[i] = " ".repeat(ind + 2) + rest.slice(2);
        items.push({ line: at + 1, value: readMap(ind + 2) });
      } else {
        items.push({ line: at + 1, value: scalar(rest.slice(2), at) });
        i += 1;
      }
    }
    return { kind: "list", items };
  };
  return readMap(0);
}

/** The keys a step may hold. */
const STEP_KEYS = new Set(["name", "id", "if", "uses", "with", "env", "run", "continue-on-error", "timeout-minutes", "working-directory"]);

/**
 * The steps of a workflow's jobs, read by readWorkflow, each with the line of its `run:` key, its
 * name and the lines of its script. A `run` key anywhere but in a step, a `shell` key anywhere, a
 * step that uses a local action and a job that calls a workflow from outside `.github/workflows/`
 * throw: each would run a script these checks do not read, or run one in another shell than bash.
 * A step holds only the keys of STEP_KEYS, by allowlist: any other, whether a key GitHub reads that
 * these checks do not or a wrongly cased one, throws.
 */
function workflowSteps(file, text) {
  const root = readWorkflow(file, text);
  const fail = (line, why) => {
    throw new Error(`${file}:${line}: ${why}`);
  };
  const stepMaps = new Set();
  const steps = [];
  const jobs = root.entries.get("jobs");
  if (jobs !== undefined && jobs.value.kind !== "map") fail(jobs.line, "jobs: that is not a mapping");
  for (const [name, job] of jobs?.value.entries ?? []) {
    if (job.value.kind !== "map") fail(job.line, `the job ${name} is not a mapping`);
    const calls = job.value.entries.get("uses");
    if (calls !== undefined && !(calls.value.kind === "scalar" && calls.value.text.startsWith("./.github/workflows/"))) fail(calls.line, `the job ${name} calls a workflow these checks do not read`);
    const list = job.value.entries.get("steps");
    if (list === undefined) continue;
    if (list.value.kind !== "list") fail(list.line, `the steps of the job ${name} are not a block list`);
    for (const item of list.value.items) {
      if (item.value.kind !== "map") fail(item.line, "a step that is not a mapping");
      stepMaps.add(item.value);
      for (const [key, entry] of item.value.entries) {
        if (key === "shell") fail(entry.line, "a shell: key, where every run step takes the default shell, bash with -e");
        if (!STEP_KEYS.has(key)) fail(entry.line, `the key ${key}: in a step, none of ${[...STEP_KEYS].join(", ")}`);
      }
      const get = (key) => item.value.entries.get(key);
      const uses = get("uses");
      if (uses !== undefined && (uses.value.kind !== "scalar" || uses.value.text.startsWith("."))) fail(uses.line, "a step that uses a local action, whose steps these checks do not read");
      const run = get("run");
      if (run === undefined) continue;
      if (run.value.kind !== "block" && run.value.kind !== "scalar") fail(run.line, "a run: that is neither a scalar nor a | block");
      const label = get("name");
      steps.push({ line: run.line, name: label?.value.kind === "scalar" ? label.value.text : undefined, script: run.value.kind === "block" ? run.value.lines : [run.value.text] });
    }
  }
  const walk = (node) => {
    if (node.kind === "map") {
      for (const [key, entry] of node.entries) {
        if (key === "shell") fail(entry.line, "a shell: key, where every run step takes the default shell, bash with -e");
        if (key === "run" && !stepMaps.has(node)) fail(entry.line, "a run: key that is not a step's");
        walk(entry.value);
      }
    }
    if (node.kind === "list") for (const item of node.items) walk(item.value);
  };
  walk(root);
  return steps;
}

test("a workflow is read in the subset of YAML it is written in, and a line outside that subset throws, naming its file and line", () => {
  const job = (steps) => ["on:", "  push:", "    branches: [main] # a comment", "jobs:", "  a:", "    runs-on: ubuntu-latest", "    steps:", ...steps, ""].join("\n");
  const read = (steps) => workflowSteps("w.yml", job(steps));
  assert.deepEqual(read([
    "      - run: npm ci",
    "      # A comment.",
    "      - name: \"Check: all\"",
    "        env:",
    "          A: ${{ github.token }}",
    "          B: 'it''s'",
    "        run: |",
    "          ulimit -c 0",
    "          if [ -n \"$A\" ]; then",
    "",
    "            npm test # in the script",
    "          fi",
    "",
    "      - uses: actions/checkout@0123 # v4",
    "        with:",
    "          fetch-depth: 0",
  ]), [
    { line: 8, name: undefined, script: ["npm ci"] },
    { line: 14, name: "Check: all", script: ["ulimit -c 0", "if [ -n \"$A\" ]; then", "", "  npm test # in the script", "fi"] },
  ]);
  assert.deepEqual(read(["      - run: |", "          ulimit -c 0", "          npm test", "        env:", "          A: b"]), [{ line: 8, name: undefined, script: ["ulimit -c 0", "npm test"] }]);
  assert.deepEqual(read(["      - name: Last", "        run: node --test"]), [{ line: 9, name: "Last", script: ["node --test"] }]);
  assert.deepEqual(read([
    "      - name: Every key",
    "        id: every",
    "        if: always()",
    "        env:",
    "          A: b",
    "        continue-on-error: true",
    "        timeout-minutes: 5",
    "        working-directory: formal",
    "        run: ulimit -c 0",
    "      - uses: actions/checkout@0123",
    "        with:",
    "          fetch-depth: 0",
  ]), [{ line: 16, name: "Every key", script: ["ulimit -c 0"] }]);
  assert.deepEqual(workflowSteps("w.yml", ["on:", "  workflow_call:", "jobs:", "  a:", "    uses: ./.github/workflows/b.yml", ""].join("\n")), []);
  for (const [steps, why] of [
    [["      -   run: npm test"], /no plain, quoted or flow-list scalar/],
    [["      - \"run\": npm test"], /no plain, quoted or flow-list scalar/],
    [["      - name: x", "        'run': npm test"], /no key of the subset/],
    [["      - run : npm test"], /no plain, quoted or flow-list scalar/],
    [["      - { run: npm test }"], /no plain, quoted or flow-list scalar/],
    [["      - ? run", "        : npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: >", "          npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: >-", "          npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: |-", "          npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: |+", "          npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: |2", "          npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: | ", "          npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: \"npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run: ", "          npm test"], /no plain, quoted or flow-list scalar/],
    [["      - run:", "          npm test"], /no key of the subset/],
    [["      - run: echo a", "          npm test"], /deeper than the keys/],
    [["      - run: |", "            ulimit -c 0", "          npm test"], /indented less than its first line/],
    [["      - run: |", "          ulimit -c 0", "\tnpm test"], /no key of the subset/],
    [["      - name: x", "        run: |"], /a \| block with no line/],
    [["      - name: x", "        run: a", "        run: b"], /given twice/],
    [["      - name: x", "        shell: bash", "        run: npm test"], /a shell: key/],
    [["      - name: x", "        with:", "          run: npm test"], /not a step's/],
    [["      - *step"], /no plain, quoted or flow-list scalar/],
    [["      - name: &a x"], /no plain, quoted or flow-list scalar/],
    [["      - name: !!str x"], /no plain, quoted or flow-list scalar/],
    [["      - uses: ./.github/actions/test"], /local action/],
    [["      - name: x", "        needs: [a, {run: b}]"], /no plain, quoted or flow-list scalar/],
    [["      - name: x", "        needs: [a, b: c]"], /flow list that holds more/],
    [["      - run: npm ci", "      -", "        run: npm test"], /no item of its list/],
    [["      -", "        run: npm test"], /no key of the subset/],
    [["      - name: x", "        Run: npm test"], /w.yml:9: the key Run: in a step, none of name, id, if, uses, with, env, run, continue-on-error, timeout-minutes, working-directory/],
    [["      - name: x", "        continue_on_error: true", "        run: npm test"], /the key continue_on_error: in a step/],
    [["      - uses: docker://alpine@sha256:0123", "        args: npm test"], /the key args: in a step/],
    [["      - uses: docker://alpine@sha256:0123", "        entrypoint: /bin/sh"], /the key entrypoint: in a step/],
    [["      - run: npm test", "        RUN: npm ci"], /the key RUN: in a step/],
    [["      - name: x", "        steps:", "          - run: npm test"], /the key steps: in a step/],
  ]) {
    assert.throws(() => read(steps), why, JSON.stringify(steps));
  }
  const workflow = (lines) => () => workflowSteps("w.yml", [...lines, ""].join("\n"));
  assert.throws(workflow(["jobs:", "  a:", "    steps: [{run: npm test}]"]), /no plain, quoted or flow-list scalar|not a block list/);
  assert.throws(workflow(["jobs:", "  a:", "    steps: [npm]"]), /not a block list/);
  assert.throws(workflow(["defaults:", "  run:", "    shell: bash"]), /not a step's|a shell: key/);
  assert.throws(workflow(["jobs:", "  a:", "    run: npm test"]), /not a step's/);
  assert.throws(workflow(["jobs:", "  a:", "    uses: o/r/.github/workflows/x.yml@v1"]), /calls a workflow these checks do not read/);
  assert.throws(workflow(["jobs:", "  a:", "    steps:", "    - run: npm test"]), /a list item at the indentation of a mapping's keys/);
  assert.throws(workflow(["jobs:", "  a:", "    steps:", "      - run: npm test", "       - run: npm ci"]), /deeper than the items/);
  assert.throws(workflow(["---", "jobs:"]), /no key of the subset/);
  assert.throws(workflow(["\"jobs\":", "  a:"]), /w\.yml:1: a line that is no key of the subset/);
});

test("every run step of every workflow turns core dumps off first, a limit every process it starts inherits", () => {
  const dir = new URL("../../.github/workflows/", import.meta.url);
  // Every workflow GitHub reads, so that a new one is held without being named here.
  const workflows = fs.readdirSync(dir).filter((name) => /\.ya?ml$/.test(name)).sort();
  assert.ok(workflows.includes("mutation.yml") && workflows.includes("verify.yml"), `the workflows are found: ${JSON.stringify(workflows)}`);
  const found = [];
  for (const name of workflows) {
    for (const step of workflowSteps(name, fs.readFileSync(new URL(name, dir), "utf8"))) {
      const label = `${name}: ${step.name ?? step.script.find((l) => l !== "ulimit -c 0") ?? step.script[0]}`;
      found.push(label);
      assert.equal(step.script[0], "ulimit -c 0", `${label} turns core dumps off before anything else`);
    }
  }
  // Steps the reader must find, so that a reader that finds none fails.
  for (const step of [
    "mutation.yml: Run the tests without a mutant, and time them as a shard runs them",
    "mutation.yml: Run the test files a mutant leaves out as running no code of src/, over a copy that shows it",
    "mutation.yml: Start Stryker once, running no mutant",
    "mutation.yml: Stamp the shard's start",
    "mutation.yml: Mutate this shard's share",
    "mutation.yml: Rerun the kills that rest on elapsed time alone",
    "verify.yml: npm run verify, or only its documentation checks",
    "fuzz.yml: Run the fuzzing suites"
  ]) {
    assert.ok(found.includes(step), `${step} is read: ${JSON.stringify(found)}`);
  }
});

test("the shard job stamps its start first, both Stryker steps take the deadline from it, and SHARD_MINUTES is the job's limit", () => {
  const job = readWorkflow("mutation.yml", WORKFLOW).entries.get("jobs").value.entries.get("mutate").value;
  const scalarOf = (map, key) => {
    const entry = map.entries.get(key);
    assert.equal(entry?.value.kind, "scalar", `${key} is a scalar`);
    return entry.value.text;
  };
  const env = job.entries.get("env").value;
  const minutes = scalarOf(env, "SHARD_MINUTES");
  const reserve = scalarOf(env, "R_MINUTES");
  assert.equal(minutes, scalarOf(job, "timeout-minutes"), "SHARD_MINUTES repeats the job's time limit");
  assert.match(reserve, /^[1-9][0-9]*$/);
  assert.ok(Number(reserve) < Number(minutes) / 2, "the reserve leaves most of the job to the mutant runs");
  // The stamp is the job's first step, before checkout, and runs nothing else.
  const first = job.entries.get("steps").value.items[0].value;
  assert.equal(first.entries.get("uses"), undefined);
  assert.deepEqual(first.entries.get("run").value.lines, ["ulimit -c 0", 'echo "MUTATION_SHARD_STARTED_MS=$(date +%s%3N)" >> "$GITHUB_ENV"']);
  // Each Stryker step refuses a missing stamp, then exports the deadline before it runs Stryker.
  const guard = `case "$MUTATION_SHARD_STARTED_MS" in ''|*[!0-9]*) echo "::error::the shard job recorded no start: '$MUTATION_SHARD_STARTED_MS'"; exit 1 ;; esac`;
  const deadline = "export MUTATION_RUN_DEADLINE=$((MUTATION_SHARD_STARTED_MS + (SHARD_MINUTES - R_MINUTES) * 60000))";
  const strykerSteps = job.entries
    .get("steps")
    .value.items.map((item) => item.value.entries.get("run")?.value.lines ?? [])
    .filter((lines) => lines.some((l) => l.startsWith("npx stryker run ")));
  assert.equal(strykerSteps.length, 2, "the first pass and the rerun");
  for (const lines of strykerSteps) {
    const at = lines.indexOf(guard);
    const stryker = lines.findIndex((l) => l.startsWith("npx stryker run "));
    assert.ok(at >= 0 && lines[at + 1] === deadline && at + 1 < stryker, JSON.stringify(lines));
  }
  if (process.platform === "win32") return;
  // The deadline the two lines give, from a stamp, and their refusal of none.
  const script = `${guard}\n${deadline}\necho "$MUTATION_RUN_DEADLINE"`;
  const ok = spawnSync("bash", ["-c", script], { env: { ...process.env, MUTATION_SHARD_STARTED_MS: "1800000000000", SHARD_MINUTES: minutes, R_MINUTES: reserve }, encoding: "utf8" });
  assert.equal(ok.status, 0, ok.stderr);
  assert.equal(ok.stdout.trim(), String(1800000000000 + (Number(minutes) - Number(reserve)) * 60000));
  for (const stamp of ["", "17e11", "x"]) {
    const r = spawnSync("bash", ["-c", script], { env: { ...process.env, MUTATION_SHARD_STARTED_MS: stamp, SHARD_MINUTES: minutes, R_MINUTES: reserve }, encoding: "utf8" });
    assert.equal(r.status, 1, `stamp ${JSON.stringify(stamp)}: ${r.stdout}`);
  }
});

test("the plan job runs the marks check in every run, in a step whose failure fails the job", () => {
  const job = readWorkflow("mutation.yml", WORKFLOW).entries.get("jobs").value.entries.get("plan").value;
  const checks = job.entries.get("steps").value.items.filter((item) => (item.value.entries.get("run")?.value.lines ?? []).some((l) => l.includes("src-marks")));
  assert.equal(checks.length, 1);
  assert.deepEqual([...checks[0].value.entries.keys()], ["name", "run"], "no if:, no continue-on-error:");
  assert.deepEqual(checks[0].value.entries.get("run").value.lines, ["ulimit -c 0", 'node scripts/mutation/src-marks.mjs "$RUNNER_TEMP/marked"']);
  assert.deepEqual([...job.entries.keys()].filter((key) => ["if", "continue-on-error"].includes(key)), []);
});

test("a shard deadline reads as a whole number of milliseconds at most 360 minutes ahead, and a run fits it only when its own deadline plus the margin ends by it", () => {
  const now = 1_800_000_000_000;
  assert.equal(parseRunDeadline(undefined, now), null, "unset: no deadline, as by hand");
  assert.equal(parseRunDeadline("", now), null);
  assert.equal(parseRunDeadline(String(now + 60000), now), now + 60000);
  assert.equal(parseRunDeadline(String(now - 60000), now), now - 60000, "a deadline already past is a deadline");
  assert.equal(parseRunDeadline(String(now + MAX_DEADLINE_AHEAD_MS), now), now + MAX_DEADLINE_AHEAD_MS);
  assert.equal(MAX_DEADLINE_AHEAD_MS, 360 * 60000);
  for (const bad of [String(now + MAX_DEADLINE_AHEAD_MS + 1), "1.5", "-1", "01", " 1", "1e12", "abc", "9".repeat(20)]) assert.equal(parseRunDeadline(bad, now), undefined, bad);
  const stryker = strykerTimeouts({ factor: 10, ms: 60000 }, 1);
  // The run's own deadline plus the margin: Stryker's timeout for the run at a net time equal to the
  // dry run's and no overhead, a lower bound of it.
  const bound = commandDeadline(stryker, 2000) + DEADLINE_MARGIN_MS;
  assert.equal(bound, 10 * 2000 + 60000, "the factor times the dry run's time, plus Stryker's fixed part");
  assert.equal(fitsDeadline(now, stryker, 2000, now + bound), true, "ending by the deadline fits");
  assert.equal(fitsDeadline(now, stryker, 2000, now + bound - 1), false);
  assert.equal(formatStopVerdict(BUDGET_STOP), "mutation-stop: budget - -");
  assert.deepEqual(parseStopVerdict(formatStopVerdict(BUDGET_STOP)), { kind: "budget", file: "-", test: null });
});

test("a shard's time left reads as whole seconds and a positive reserve, and anything else as none", () => {
  assert.deepEqual(parseTimeLeft('{"left":600,"reserve":900}'), { left: 600, reserve: 900 });
  assert.deepEqual(parseTimeLeft('{"left":-30,"reserve":900}'), { left: -30, reserve: 900 });
  for (const bad of [undefined, "", "{", "null", "[]", '{"left":"600","reserve":900}', '{"left":1.5,"reserve":900}', '{"left":600,"reserve":0}', '{"reserve":900}']) assert.equal(parseTimeLeft(bad), null, String(bad));
});
