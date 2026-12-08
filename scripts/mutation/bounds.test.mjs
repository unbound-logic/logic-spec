// Tests of the time bounds of the mutation test command (scripts/mutation/lib.mjs, "time bounds"):
// each file's bound relative to its dry-run time above a floor, the command's deadline before
// Stryker's timeout, the timeout settings Stryker is given at a scale, and the dry-run record, which
// a mutant run refuses unless it names exactly the test files the command runs. The repository's
// own stryker.config.json is checked against the construction the deadline rests on: while a mutant
// run is at most timeoutFactor times slower than its dry run, the deadline cuts no file's own bound
// short, at the scale of a shard's run and of a confirmation rerun. The margins a run's ratio record
// gives feed only a warning, so a line that cannot be read is skipped, never fatal. The heap cap is
// checked against the mutation workflow's concurrency and a runner's memory. Each workflow step that
// runs tests turns core dumps off first, and the steps are read default-deny: a `run:` in a form the
// reader does not read fails the test rather than leave its step unchecked.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import { test } from "node:test";
import {
  DEADLINE_MARGIN_MS,
  DRY_RUN_SCALE,
  FILE_FLOOR_MS,
  HEAP_CAP_MB,
  HEAP_OVERHEAD_MB,
  HEAP_PEAK_LIMIT,
  HEAP_ROOM,
  RUNNER_MEMORY_MB,
  TEST_FLOOR_MS,
  commandDeadline,
  dryRunScale,
  fileBounds,
  formatDryRun,
  formatMargins,
  formatRatio,
  margins,
  parseDryRun,
  parseHeapPeak,
  parseRatios,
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
 * The script of each step of a workflow that has a `run:` key, read default-deny, so that no step is
 * skipped because its form went unread: every line that holds a `run:` key is the key of a step, at
 * 6 spaces with the step's dash or at 8 without; its value is one plain line, or `|` with a block
 * whose first line is indented 10 spaces; and the line after the value or the block is the step's
 * next key, the next step, a comment or a line of the job or above. Anything else throws, naming the
 * file and line. A block's lines indented past 10 spaces stay in its script.
 */
function runScripts(file, text) {
  const lines = text.split(/\r?\n/);
  const at = (i) => `${file}:${i + 1}`;
  const blank = (l) => /^\s*$/.test(l);
  const follows = (l) => /^ {6}- \S|^ {8}[A-Za-z_][\w-]*:(?:\s|$)|^ {0,8}#|^ {0,4}\S/.test(l);
  const nextLine = (from) => {
    let j = from;
    while (j < lines.length && blank(lines[j])) j += 1;
    return j;
  };
  const steps = [];
  for (const [i, line] of lines.entries()) {
    if (!/^\s*(?:- )?run:(?:\s|$)/.test(line)) continue;
    const key = /^ {6}(?:- | {2})run:(?: (.*))?$/.exec(line);
    if (key === null) throw new Error(`${at(i)}: a run: key that is not a step's, at 6 spaces with its dash or 8 without`);
    let start = i;
    while (start >= 0 && !/^ {6}- /.test(lines[start])) {
      if (start < i && /^ {0,5}\S/.test(lines[start])) throw new Error(`${at(i)}: a run: key outside a step`);
      start -= 1;
    }
    if (start < 0) throw new Error(`${at(i)}: a run: key outside a step`);
    let end = i + 1;
    while (end < lines.length && !/^ {6}- |^ {0,4}\S/.test(lines[end])) end += 1;
    const value = key[1] ?? "";
    let script;
    let after;
    if (value === "|") {
      const first = nextLine(i + 1);
      if (first >= lines.length || !/^ {10}\S/.test(lines[first])) throw new Error(`${at(first)}: the first line of a run: | block is not indented 10 spaces`);
      script = [];
      let j = first;
      for (; j < lines.length && (blank(lines[j]) || lines[j].startsWith(" ".repeat(10))); j += 1) {
        if (!blank(lines[j])) script.push(lines[j].trim());
      }
      after = nextLine(j);
    } else if (/^[A-Za-z0-9./$_]/.test(value) && !/\s#/.test(value)) {
      script = [value.trim()];
      after = nextLine(i + 1);
    } else {
      throw new Error(`${at(i)}: run: ${JSON.stringify(value)} is neither one plain line nor a | block`);
    }
    if (after < lines.length && !follows(lines[after])) {
      throw new Error(`${at(after)}: a line after a run: value that is neither in its block nor the step's next key, the next step, a comment or a line of the job`);
    }
    const name = lines.slice(start, end).map((l) => /^ {6}(?:- | {2})name: (.*)$/.exec(l)?.[1]).find(Boolean);
    steps.push({ line: i + 1, name, script });
  }
  return steps;
}

test("a workflow's run steps are read whole, and a form the reader cannot read throws instead of being skipped", () => {
  const job = (steps) => ["jobs:", "  a:", "    runs-on: ubuntu-latest", "    steps:", ...steps, ""].join("\n");
  const read = (steps) => runScripts("w.yml", job(steps));
  assert.deepEqual(read(["      - run: npm ci", "      - name: Check", "        env:", "          A: b", "        run: |", "          ulimit -c 0", "          if [ -n \"$A\" ]; then", "            npm test", "          fi", "", "      # A comment.", "      - uses: x"]), [
    { line: 5, name: undefined, script: ["npm ci"] },
    { line: 9, name: "Check", script: ["ulimit -c 0", "if [ -n \"$A\" ]; then", "npm test", "fi"] },
  ]);
  assert.deepEqual(read(["      - run: |", "          ulimit -c 0", "          npm test", "        env:", "          A: b"]), [{ line: 5, name: undefined, script: ["ulimit -c 0", "npm test"] }]);
  assert.deepEqual(read(["      - name: Last", "        run: node --test"]), [{ line: 6, name: "Last", script: ["node --test"] }]);
  for (const [steps, why] of [
    [["      - run: |", "            ulimit -c 0", "            npm test"], /not indented 10 spaces/],
    [["      - run: |", "         npm test"], /not indented 10 spaces/],
    [["      - run: |", "          ulimit -c 0", "         npm test"], /a line after a run: value/],
    [["      - run: |", "          ulimit -c 0", "\tnpm test"], /a line after a run: value/],
    [["      - run: >", "          npm test"], /neither one plain line nor a \| block/],
    [["      - run: >-", "          npm test"], /neither one plain line nor a \| block/],
    [["      - run: |-", "          npm test"], /neither one plain line nor a \| block/],
    [["      - run: |+", "          npm test"], /neither one plain line nor a \| block/],
    [["      - run: |2", "          npm test"], /neither one plain line nor a \| block/],
    [["      - run: | ", "          npm test"], /neither one plain line nor a \| block/],
    [["      - run: \"npm test\""], /neither one plain line nor a \| block/],
    [["      - run: 'npm test'"], /neither one plain line nor a \| block/],
    [["      - run:", "          npm test"], /neither one plain line nor a \| block/],
    [["      - run: echo a # npm test"], /neither one plain line nor a \| block/],
    [["      - run: echo a", "          npm test"], /a line after a run: value/],
    [["      - name: x", "          run: npm test"], /not a step's/],
    [["        - run: npm test"], /not a step's/],
    [["      - name: x", "        with:", "          run: npm test"], /not a step's/],
    [["      - name: x", "        run: |"], /not indented 10 spaces/],
  ]) {
    assert.throws(() => read(steps), why, JSON.stringify(steps));
  }
  assert.throws(() => runScripts("w.yml", ["defaults:", "  run:", "    shell: bash", ""].join("\n")), /not a step's/);
  assert.throws(() => runScripts("w.yml", ["jobs:", "  a:", "    run: npm test", ""].join("\n")), /not a step's/);
  assert.throws(() => runScripts("w.yml", ["jobs:", "  a:", "        run: npm test", ""].join("\n")), /outside a step/);
});

test("each step of every workflow that runs tests turns core dumps off first, a limit every process it starts inherits", () => {
  const dir = new URL("../../.github/workflows/", import.meta.url);
  const read = (name) => fs.readFileSync(new URL(name, dir), "utf8");
  // Every workflow GitHub reads, so that a new one is held without being named here.
  const workflows = fs.readdirSync(dir).filter((name) => /\.ya?ml$/.test(name)).sort();
  assert.ok(workflows.includes("mutation.yml") && workflows.includes("verify.yml"), `the workflows are found: ${JSON.stringify(workflows)}`);
  // A line that runs tests: Stryker, run-tests other than for its limits, or the repository's checks.
  const runsTests = /npx stryker run|scripts\/mutation\/run-tests\.mjs(?! --limits)|npm run verify|npm test\b|node --test/;
  const found = [];
  for (const name of workflows) {
    for (const step of runScripts(name, read(name))) {
      if (!step.script.some((l) => runsTests.test(l))) continue;
      const label = `${name}: ${step.name ?? step.script.find((l) => runsTests.test(l))}`;
      found.push(label);
      assert.equal(step.script[0], "ulimit -c 0", `${label} turns core dumps off before anything else`);
    }
  }
  for (const step of [
    "mutation.yml: Run the tests without a mutant, and time them as a shard runs them",
    "mutation.yml: Start Stryker once, running no mutant",
    "mutation.yml: Mutate this shard's share",
    "mutation.yml: Rerun the kills that rest on elapsed time alone",
    "verify.yml: npm run verify, or only its documentation checks",
    "fuzz.yml: Run the fuzzing suites",
  ]) {
    assert.ok(found.includes(step), `${step} is found among the steps that run tests: ${JSON.stringify(found)}`);
  }
});
