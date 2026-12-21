/**
 * Three-way check of the evaluation of Π(Σ) (spec/core.md §5 item 14) with the Lean evaluator.
 *
 * For every seeded state of the differential suites (test/differential-states.ts: SUITES,
 * UNDETERMINED_SUITE, whose negation cycles make most models three-valued, and ALPHA_SUITE, whose
 * states spell items with different bound variables), the oracle's
 * ground program (PiModel.groundProgram, test/oracle/pi-sigma.ts) goes to the Lean `wfs`
 * executable (formal/Main.lean), which computes its model with `ULFormal.wfs`, the function
 * formal/ULFormal/MT1.lean proves to be the program's well-founded model. Then
 *
 * - the Lean model must equal the oracle's atom by atom: every rec, live, coll, obs and auxiliary
 *   atom true, false or undefined alike;
 * - the local status, the authority of each polarity, obstruction, the kind of each conflict and
 *   the revision obligations read from the Lean model must equal the kernel's (src/engine.ts) for
 *   every slot of 𝔅(Σ) × U(Σ, Q).
 *
 * Slot closures, `CloseSlot(D, u)` (spec/core.md §2 item 7), reach the oracle as `closedSlots`,
 * the random state's as the kernel holds them, so the program carries the enumerative universals
 * they gate. The script fails unless some compared state of SUITES closes a slot.
 *
 * This checks the oracle's evaluation engine, not its translation: the program is the oracle's.
 * A state whose program needs an ambiguous meet is an error in both the kernel and the oracle and
 * has no program; it is counted and skipped (test/differential.test.ts checks those states).
 *
 * Usage: node test/formal/lean-wfs.ts <wfs executable>
 * (formal/.lake/build/bin/wfs after `lake build` in formal/). UL_FUZZ_MULTIPLIER and UL_FUZZ_SEED
 * act as in test/differential.test.ts. Exits with 1 at the first disagreement.
 */

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import type { Authority, Conflict, LocalStatus } from "../../src/engine.ts";
import { itemKey } from "../../src/syntax.ts";
import {
  ALPHA_SUITE,
  randomState,
  Rng,
  SUITES,
  suiteSeeds,
  UNDETERMINED_SUITE,
  type RandomState,
} from "../differential-states.ts";
import { evaluatePi, type PiGroundProgram, type PiModel, type Truth } from "../oracle/pi-sigma.ts";

type LeanModel = { readonly true: string[]; readonly false: string[]; readonly undefined: string[] };

type Tally = {
  states: number;
  ambiguous: number;
  atoms: number;
  rules: number;
  slots: number;
  values: Record<Truth, number>;
  /** States with some undefined atom. */
  threeValued: number;
  /** Compared states with a slot closure, `CloseSlot(D, u)` (spec/core.md §2 item 7). */
  slotClosures: number;
};

/** Run `wfs` on the program, its atoms written as their numbers; the value of every atom. */
function leanValues(exe: string, program: PiGroundProgram, ctx: string): Truth[] {
  const input = JSON.stringify({
    rules: program.rules.map((r) => ({
      head: String(r.head),
      pos: r.pos.map(String),
      neg: r.neg.map(String),
    })),
  });
  const run = spawnSync(exe, [], { input, encoding: "utf8", maxBuffer: 1 << 28 });
  if (run.error !== undefined) {
    throw run.error;
  }
  assert.equal(run.status, 0, `${ctx} wfs exits with 0 (stderr: ${run.stderr.trim()})`);
  const model = JSON.parse(run.stdout) as LeanModel;
  // An atom that occurs in no rule is false; every listed atom must be one of the program's.
  const values: (Truth | undefined)[] = program.atoms.map(() => undefined);
  for (const value of ["true", "false", "undefined"] as const) {
    for (const name of model[value]) {
      const x = Number(name);
      assert.ok(
        Number.isInteger(x) && x >= 0 && x < values.length && String(x) === name,
        `${ctx} wfs reports an atom of the program, not ${JSON.stringify(name)}`,
      );
      assert.equal(values[x], undefined, `${ctx} wfs reports ${program.atoms[x]} once`);
      values[x] = value;
    }
  }
  return values.map((v) => v ?? "false");
}

/** The local status and authorities of a slot, read from atom values as item 14 reads them (G4b). */
function readSlot(
  value: (x: number) => Truth,
  slot: PiGroundProgram["slots"][number],
): {
  readonly localStatus: LocalStatus;
  readonly authority: { readonly "+": Authority | null; readonly "-": Authority | null };
  readonly obstructed: boolean;
  readonly conflict: Conflict | null;
  readonly revision: boolean;
} {
  const coll = value(slot.coll);
  const present = { "+": value(slot.rec["+"]) === "true", "-": value(slot.rec["-"]) === "true" };
  const authority = (p: "+" | "-"): Authority | null => {
    if (!present[p]) {
      return null;
    }
    const live = value(slot.live[p]);
    return live === "true" ? "Live" : live === "undefined" ? "Undetermined" : "Quarantined";
  };
  return {
    localStatus:
      coll !== "false" ? "Collision" : present["+"] ? "Grounded" : present["-"] ? "Excluded" : "Open",
    authority: { "+": authority("+"), "-": authority("-") },
    obstructed: value(slot.obs) !== "false",
    conflict: coll === "true" ? "settled" : coll === "undefined" ? "possible" : null,
    revision: coll !== "false",
  };
}

function checkState(exe: string, state: RandomState, ctx: string, tally: Tally): void {
  const attempt = <T>(run: () => T): { readonly value?: T; readonly error?: string } => {
    try {
      return { value: run() };
    } catch (error) {
      return { error: error instanceof Error ? error.message : String(error) };
    }
  };
  const kernel = attempt(() => state.engine.evaluate(state.queries));
  const oracle = attempt(() =>
    evaluatePi({
      boundaries: state.boundaries,
      observations: state.observations,
      incompatibilities: state.incompatibilities,
      collapses: state.collapses,
      closedDomains: state.closedDomains,
      closedSlots: state.closedSlots,
      queries: state.queries,
      historyItems: state.historyItems,
    }),
  );
  if (kernel.error !== undefined || oracle.error !== undefined) {
    assert.ok(
      kernel.error !== undefined && oracle.error !== undefined,
      `${ctx} kernel and oracle both report an error or neither does (kernel: ${kernel.error ?? "none"}; oracle: ${oracle.error ?? "none"})`,
    );
    assert.match(oracle.error, /ambiguous/i, `${ctx} oracle error is an ambiguous meet`);
    tally.ambiguous += 1;
    return;
  }
  const snap = kernel.value as ReturnType<RandomState["engine"]["evaluate"]>;
  const model = oracle.value as PiModel;
  const program = model.groundProgram();

  const lean = leanValues(exe, program, ctx);
  program.atoms.forEach((name, x) => {
    assert.equal(lean[x], program.truth[x], `${ctx} ${name}: Lean wfs and the oracle`);
  });

  const value = (x: number): Truth => lean[x] ?? "false";
  const leanRevision: string[] = [];
  for (const slot of program.slots) {
    const label = `${ctx} (${slot.boundary}, ${itemKey(slot.item)})`;
    const read = readSlot(value, slot);
    assert.equal(snap.localStatus(slot.boundary, slot.item), read.localStatus, `${label} local status: kernel and Lean wfs`);
    for (const p of ["+", "-"] as const) {
      assert.equal(
        snap.authorityOf(slot.boundary, p, slot.item),
        read.authority[p],
        `${label} authority ${p}: kernel and Lean wfs`,
      );
    }
    assert.equal(snap.isObstructed(slot.boundary, slot.item), read.obstructed, `${label} obstruction: kernel and Lean wfs`);
    assert.equal(snap.conflictOf(slot.boundary, slot.item), read.conflict, `${label} conflict: kernel and Lean wfs`);
    if (read.revision) {
      leanRevision.push(`${slot.boundary} ${itemKey(slot.item)}`);
    }
  }
  const kernelRevision = snap
    .revisionObligations()
    .map((r) => `${r.boundary} ${r.itemKey}`)
    .sort();
  assert.deepEqual(kernelRevision, leanRevision.sort(), `${ctx} revision obligations: kernel and Lean wfs`);

  tally.states += 1;
  tally.atoms += program.atoms.length;
  tally.rules += program.rules.length;
  tally.slots += program.slots.length;
  for (const v of lean) {
    tally.values[v] += 1;
  }
  if (lean.includes("undefined")) {
    tally.threeValued += 1;
  }
  if (state.closedSlots.length > 0) {
    tally.slotClosures += 1;
  }
}

function main(): void {
  const exe = process.argv[2];
  if (exe === undefined) {
    console.error("usage: node test/formal/lean-wfs.ts <wfs executable>");
    process.exit(2);
  }
  const fresh = (): Tally => ({
    states: 0,
    ambiguous: 0,
    atoms: 0,
    rules: 0,
    slots: 0,
    values: { true: 0, false: 0, undefined: 0 },
    threeValued: 0,
    slotClosures: 0,
  });
  // SUITES, the undetermined suite and the alpha-variant suite are tallied apart.
  const tally = fresh();
  const cycles = fresh();
  const alpha = fresh();
  let replay = false;
  for (const suite of [...Object.values(SUITES), UNDETERMINED_SUITE, ALPHA_SUITE]) {
    const part = suite === UNDETERMINED_SUITE ? cycles : suite === ALPHA_SUITE ? alpha : tally;
    const seeds = suiteSeeds(suite.id, suite.count);
    replay ||= seeds.replay;
    for (const seed of seeds.seeds) {
      checkState(exe, randomState(new Rng(seed), suite.profile), `[suite=${suite.name} seed=${seed}]`, part);
    }
  }
  // The comparison is not vacuous: the programs have undefined atoms (a three-valued model), most
  // of the undetermined suite's do, some states need an ambiguous meet, and some close a slot.
  if (!replay) {
    assert.ok(tally.values.undefined > 0, "some atom is undefined in some state of SUITES");
    assert.ok(
      2 * cycles.threeValued >= cycles.states,
      `at least half of the undetermined suite's states have an undefined atom (${cycles.threeValued} of ${cycles.states})`,
    );
    assert.ok(tally.ambiguous + cycles.ambiguous > 0, "some state needs an ambiguous meet");
    assert.ok(alpha.states > 0, "some state of the alpha-variant suite is compared");
    assert.ok(tally.slotClosures > 0, "some compared state of SUITES closes a slot");
  }
  const line = (t: Tally): string =>
    `${t.states} states agree (${t.ambiguous} skipped: ambiguous meet); ` +
    `${t.rules} rules, ${t.atoms} atoms (${t.values.true} true, ${t.values.false} false, ` +
    `${t.values.undefined} undefined), ${t.slots} slots; ` +
    `${t.threeValued} states have an undefined atom; ${t.slotClosures} close a slot`;
  console.log(`lean-wfs: SUITES: ${line(tally)}`);
  console.log(`lean-wfs: ${UNDETERMINED_SUITE.name}: ${line(cycles)}`);
  console.log(`lean-wfs: ${ALPHA_SUITE.name}: ${line(alpha)}`);
}

main();
