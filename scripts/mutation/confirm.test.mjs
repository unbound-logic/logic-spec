// Tests of the selection of a shard's rerun (scripts/mutation/lib.mjs, "confirmation", and
// scripts/mutation/confirm.mjs): which first-pass results a rerun confirms, named mutants first in
// whole groups by location up to the limit, the extras the rerun also places, and the share, with
// which the shard ignorer places exactly the selected mutants and the extras.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { CONFIRM_FACTOR, MAX_BOUND_SCALE, MAX_FIRST_SCALE, SHARD_IGNORE_REASON, confirmScale, confirmationShare, formatDryRun, formatStopVerdict, formatVerdictRecord, mutantKey, parseFirstScale, rerunRoomProblem, rerunStop, shardIgnorer, stopOf } from "./lib.mjs";

const CONFIRM = fileURLToPath(new URL("./confirm.mjs", import.meta.url));

/** The output of a test command that stopped with a verdict of `kind`. */
const output = (kind) => `✖ x\n${formatStopVerdict({ kind, file: "test/a.test.ts", test: null })}\n`;
/** A planned mutant of src/a.ts at the location given, dealt to `shard`. */
const at = (sl, sc, el, ec, { mutator = "BooleanLiteral", replacement = "false", shard = 0 } = {}) => ({ file: "src/a.ts", sl, sc, el, ec, mutator, replacement, shard });
/** A first-pass result of `status` whose output is `reason`, its stop read as confirm.mjs reads it, with no record line. */
const result = (status, reason) => ({ status, stop: status === "Killed" ? stopOf({ reason }, new Map()) : null });
/** The first-pass results of `pairs`, [mutant, status, verdict kind or undefined], by key. */
const results = (pairs) => new Map(pairs.map(([m, status, kind]) => [mutantKey(m), result(status, kind === undefined ? undefined : output(kind))]));

test("a rerun confirms a Killed mutant whose verdict rests on time or on no evidence, and nothing else", () => {
  for (const kind of ["test-time", "file-time", "unclassified"]) assert.equal(rerunStop(result("Killed", output(kind)))?.kind, kind);
  assert.equal(rerunStop(result("Killed", output("assertion"))), null);
  assert.equal(rerunStop(result("Killed", output("heap"))), null, "a heap stop needs no rerun");
  assert.equal(rerunStop(result("Killed", "no verdict here")), null, "a kill without a verdict is a problem of its own");
  assert.equal(rerunStop(result("Killed", `${output("file-time")}${output("file-time")}`)), null, "nor one with two");
  for (const status of ["Survived", "Timeout", "NoCoverage", "RuntimeError", "Ignored"]) assert.equal(rerunStop({ status, stop: result("Killed", output("file-time")).stop }), null, status);
  assert.equal(rerunStop({ status: "Killed" }), null, "a Killed result without a stop read");
  assert.equal(rerunStop(undefined), null);
});

test("the rerun's scale is four times the first pass's, and never below four", () => {
  assert.equal(CONFIRM_FACTOR, 4);
  assert.equal(confirmScale(1), 4);
  assert.equal(confirmScale(0.1), 4);
  assert.equal(confirmScale(2.5), 10);
  assert.equal(MAX_FIRST_SCALE, 25);
  assert.equal(confirmScale(MAX_FIRST_SCALE), MAX_BOUND_SCALE);
});

test("a test dispatch's first-pass scale is 1 when empty, and refused past 25, where the rerun's would pass 100", () => {
  assert.equal(parseFirstScale(""), 1);
  assert.equal(parseFirstScale(undefined), 1);
  assert.equal(parseFirstScale("0.1"), 0.1);
  assert.equal(parseFirstScale("25"), 25);
  for (const bad of ["25.5", "26", "100", "0", "-1", "abc", "1e3"]) assert.equal(parseFirstScale(bad), undefined, bad);
});

test("the selection takes the shard's time-stopped kills by location, named first, and the extras its share places", () => {
  // Line 10: an outer node, holding the nested nodes of columns 4-20 and 8-12 and the leaf 14-16.
  const outer = at(10, 0, 10, 30);
  const outerOther = at(10, 0, 10, 30, { mutator: "ConditionalExpression", replacement: "true" });
  const middle = at(10, 4, 10, 20, { shard: 1 });
  const inner = at(10, 8, 10, 12);
  const leaf = at(10, 14, 10, 16);
  const named = at(20, 2, 20, 9);
  const elsewhere = at(30, 2, 30, 9, { shard: 1 });
  const assertion = at(40, 2, 40, 9);
  const plan = {
    mutants: [outer, outerOther, middle, inner, leaf, named, elsewhere, assertion],
    equivalent: [{ ...named, reason: "r", comment: "src/a.ts:19" }],
  };
  const first = results([
    [outer, "Killed", "file-time"],
    [outerOther, "Killed", "assertion"],
    [middle, "Killed", "assertion"],
    [inner, "Killed", "test-time"],
    [leaf, "Killed", "assertion"],
    [named, "Killed", "file-time"],
    [elsewhere, "Killed", "file-time"],
    [assertion, "Killed", "assertion"],
  ]);
  const { selected, over, extras, share } = confirmationShare(plan, 0, first);
  assert.deepEqual(selected, [named, outer, inner], "the named one first, then in source order; shard 1's own are its own");
  assert.deepEqual(over, []);
  // The other mutator at the outer location, and the node between the outer and the inner one,
  // dealt to another shard; not the leaf, which holds no selected location.
  assert.deepEqual(extras, [outerOther, middle]);
  assert.deepEqual(share, { shard: 0, mutate: ["src/a.ts:10:0-10:30", "src/a.ts:10:8-10:12", "src/a.ts:20:2-20:9"], keep: ["src/a.ts:10:0-10:30", "src/a.ts:10:8-10:12", "src/a.ts:20:2-20:9"], units: [] });

  // The shard ignorer, given the share, keeps each node that holds a selected location and drops
  // the rest within the ranges, the leaf among them.
  const root = path.resolve("fixture-root");
  const ignorer = shardIgnorer(root, share);
  const node = (m) => ({ node: { loc: { start: { line: m.sl, column: m.sc }, end: { line: m.el, column: m.ec } } }, hub: { file: { opts: { filename: path.join(root, m.file) } } } });
  for (const m of [outer, middle, inner, named]) assert.equal(ignorer.shouldIgnore(node(m)), undefined, mutantKey(m));
  assert.equal(ignorer.shouldIgnore(node(leaf)), SHARD_IGNORE_REASON);
});

test("past the limit, whole groups stay unconfirmed from the first that does not fit, named groups placed first", () => {
  const a1 = at(1, 0, 1, 5);
  const a2 = at(1, 0, 1, 5, { mutator: "ConditionalExpression", replacement: "true" });
  const b1 = at(2, 0, 2, 5);
  const b2 = at(2, 0, 2, 5, { mutator: "ConditionalExpression", replacement: "true" });
  const c = at(3, 0, 3, 5);
  const plan = { mutants: [a1, a2, b1, b2, c], equivalent: [{ ...b2, reason: "r", comment: "src/a.ts:1" }] };
  const first = results([a1, a2, b1, b2, c].map((m) => [m, "Killed", "file-time"]));
  const limited = confirmationShare(plan, 0, first, 3);
  assert.deepEqual(limited.selected, [b1, b2], "the named group first, whole, its mutants in order of mutator");
  assert.deepEqual(limited.over, [a1, a2, c], "the next group does not fit, so it and every later one stay");
  assert.deepEqual(limited.share.mutate, ["src/a.ts:2:0-2:5"]);
  assert.deepEqual(confirmationShare(plan, 0, first).over, []);
  assert.deepEqual(confirmationShare(plan, 0, results([])).selected, [], "no result, no rerun");
});

test("confirm.mjs writes the rerun's share, ranges and selection, and prints how many it reruns", () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-confirm-"));
  const killed = at(5, 4, 5, 9);
  const kept = at(7, 4, 7, 9);
  fs.mkdirSync(path.join(root, "plan"));
  fs.writeFileSync(path.join(root, "plan", "plan.json"), JSON.stringify({ shards: 1, mutants: [killed, kept], equivalent: [] }));
  const raw = (m, status, reason, id) => ({ id: String(id), mutatorName: m.mutator, replacement: m.replacement, location: { start: { line: m.sl, column: m.sc + 1 }, end: { line: m.el, column: m.ec + 1 } }, status, statusReason: reason });
  const dealt = { ...at(9, 4, 9, 9), shard: 1 };
  // The record decides over the output: mutant 1's output lost its verdict, and mutant 2's record
  // says assertion whatever its output says; a torn line is left to the report.
  const report = { files: { "src/a.ts": { mutants: [raw(killed, "Killed", "✖ x\n", 1), raw(kept, "Killed", output("file-time"), 2), raw(dealt, "Ignored", SHARD_IGNORE_REASON, 3)] } } };
  fs.writeFileSync(path.join(root, "mutation.json"), JSON.stringify(report));
  const verdict = (kind) => formatStopVerdict({ kind, file: "test/a.test.ts", test: null });
  fs.writeFileSync(path.join(root, "verdicts.jsonl"), `${formatVerdictRecord("1", verdict("file-time"))}${formatVerdictRecord("2", verdict("assertion"))}{"mutant":"3","ver\n`);
  const out = path.join(root, "out");
  const args = (shard, report, verdicts = path.join(root, "verdicts.jsonl")) => [CONFIRM, "--plan", path.join(root, "plan"), "--shard", shard, "--report", report, "--verdicts", verdicts, "--out", out];
  const r = spawnSync(process.execPath, args("0", path.join(root, "mutation.json")), { encoding: "utf8" });
  try {
    assert.equal(r.status, 0, r.stderr);
    assert.equal(r.stdout, "count=1\n");
    assert.match(r.stderr, /Shard 0 reruns 1 kill\(s\) that rest on elapsed time alone, at 1 location\(s\), with 0 other mutant\(s\) placed there\./);
    assert.deepEqual(JSON.parse(fs.readFileSync(path.join(out, "confirm.json"), "utf8")), { shard: 0, mutate: ["src/a.ts:5:4-5:9"], keep: ["src/a.ts:5:4-5:9"], units: [] });
    assert.equal(fs.readFileSync(path.join(out, "confirm.mutate"), "utf8"), "src/a.ts:5:4-5:9");
    assert.deepEqual(JSON.parse(fs.readFileSync(path.join(out, "selection.json"), "utf8")).selected, [mutantKey(killed)]);
    const bad = spawnSync(process.execPath, args("x", path.join(root, "mutation.json")), { encoding: "utf8" });
    assert.equal(bad.status, 1);
    assert.match(bad.stderr, /the shard is no whole number: 'x'/);
    const missing = spawnSync(process.execPath, args("0", path.join(root, "none.json")), { encoding: "utf8" });
    assert.notEqual(missing.status, 0, "a report it cannot read fails it");
    const noRecord = spawnSync(process.execPath, args("0", path.join(root, "mutation.json"), path.join(root, "none.jsonl")), { encoding: "utf8" });
    assert.notEqual(noRecord.status, 0, "a verdict record it cannot read fails it");
    const unnamed = spawnSync(process.execPath, [CONFIRM, "--plan", path.join(root, "plan"), "--shard", "0", "--report", path.join(root, "mutation.json"), "--out", out], { encoding: "utf8" });
    assert.equal(unnamed.status, 1);
    assert.match(unnamed.stderr, /confirm\.mjs needs --plan, --report, --verdicts and --out/);
  } finally {
    fs.rmSync(root, { recursive: true, force: true, maxRetries: 5 });
  }
});

test("a rerun shows its room only by a dry-run record that names the plan's rerun scale and the configured factor", () => {
  const record = (fields) => formatDryRun(new Map([["test/a.test.ts", 200]]), 200, fields);
  const room = { scale: 4, factor: 10 };
  assert.equal(rerunRoomProblem(record({ factor: 10, scale: 4 }), room), null);
  assert.equal(rerunRoomProblem(undefined, room), "left no dry-run record");
  assert.equal(rerunRoomProblem("{", room), "left a dry-run record that cannot be read");
  assert.equal(rerunRoomProblem("null", room), "left a dry-run record that cannot be read");
  assert.equal(rerunRoomProblem(record({ factor: 10, scale: 1 }), room), "ran at scale 1, not the plan's rerun scale 4");
  assert.equal(rerunRoomProblem(record({ factor: 10 }), room), "ran at scale null, not the plan's rerun scale 4");
  assert.equal(rerunRoomProblem(record({ factor: 1.5, scale: 4 }), room), "ran with factor 1.5, not the configured factor 10");
  assert.equal(rerunRoomProblem(record({ scale: 4 }), room), "ran with factor null, not the configured factor 10");
  // A factor the report could not read leaves no record good enough.
  assert.equal(rerunRoomProblem(record({ factor: 10, scale: 4 }), { scale: 4, factor: null }), "ran with factor 10, not the configured factor null");
});
