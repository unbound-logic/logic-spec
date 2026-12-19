/**
 * Generator coverage: every shared generator of transition sequences runs once, at the smallest
 * seed count a test runs it at, and the kernel's transition log of each run (`transitionEntries`,
 * src/transitions.ts) is read. The union of the kinds and modes the logs hold must be the whole
 * alphabet (`TRANSITION_ALPHABET`), so that no kind of transition goes untested because no
 * generator draws it.
 *
 * The seeds are the default seeds of each suite (`defaultSeeds`), not `UL_FUZZ_SEED` or
 * `UL_FUZZ_MULTIPLIER`: one replayed seed is not expected to cover the alphabet.
 *
 * The generators local to one test file (those of `mt6-retraction`, `mt9b-valuations` and
 * `property-fuzz`) are not run here: no other test draws from them, and what they draw (Observe,
 * Retract, Constrain, Withdraw, CloseDomain) is among what the shared ones draw.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { MODE_RESTRICTIONS, TRANSITION_ALPHABET, TRANSITION_KINDS, type Mode, type TransitionKind, type TransitionLogEntry } from "../src/transitions.ts";
import { ALPHA_SUITE, DECLARING_SUITE, defaultSeeds, randomState, Rng, SUITES, UNDETERMINED_SUITE } from "./differential-states.ts";
import { Run } from "./order-agreement.ts";
import { orderSeeds } from "./order-seeds.ts";
import { everyKindTheoremStates, randomTheoremState } from "./random-derivations.ts";
import { namedRefineCases, randomRefineCase, type RefineCase, type RefineStep } from "./random-refinements.ts";

/** A generator: its name, and the transition logs of one run of it. */
type Generator = { readonly name: string; readonly logs: () => Iterable<readonly TransitionLogEntry[]> };

/** The log of a refinement case's steps, refused ones leaving no entry (`Run`). */
function refineLog(c: RefineCase, steps: readonly RefineStep[]): readonly TransitionLogEntry[] {
  const run = new Run(c);
  for (const s of steps) {
    run.step(s);
  }
  return run.world.engine.transitionEntries;
}

const caseLog = (c: RefineCase): readonly TransitionLogEntry[] => refineLog(c, c.steps);

function* randomStates(id: number, count: number, profile: Parameters<typeof randomState>[1]): Iterable<readonly TransitionLogEntry[]> {
  for (const seed of defaultSeeds(id, count)) {
    yield randomState(new Rng(seed), profile).engine.transitionEntries;
  }
}

/**
 * Every shared generator, at the smallest count a test runs it at: the differential suites at the
 * 10 seeds of the undeclared-boundary queries (`differential.test.ts`), the declaring suite at its
 * own count, the plain refinement cases at the 25 of MT-7 (suite 47), the cases with later
 * transitions at the 12 of the order-agreement property (suite 50), the random theorem states at
 * the 1 of `theorem-chained` (suite 43), and the named cases, the planted theorem states and the
 * order seeds whole, each seed's alphabet steps played one at a time on its pre-state. The theorem
 * states run without their `monotone` option, which adds no kind: the order seeds reach the mode.
 */
const GENERATORS: readonly Generator[] = [
  ...[...Object.values(SUITES), ALPHA_SUITE, UNDETERMINED_SUITE].map((suite) => ({ name: `randomState ${suite.name}`, logs: () => randomStates(suite.id, 10, suite.profile) })),
  { name: `randomState ${DECLARING_SUITE.name}`, logs: () => randomStates(DECLARING_SUITE.id, DECLARING_SUITE.count, DECLARING_SUITE.profile) },
  { name: "namedRefineCases", logs: () => namedRefineCases().map(caseLog) },
  { name: "randomRefineCase", logs: () => defaultSeeds(47, 25).map((seed) => caseLog(randomRefineCase(new Rng(seed), `seed ${seed}`))) },
  { name: "randomRefineCase later", logs: () => defaultSeeds(50, 12).map((seed) => caseLog(randomRefineCase(new Rng(seed), `seed ${seed}`, { later: true }))) },
  { name: "orderSeeds", logs: () => orderSeeds().flatMap((seed) => seed.alphabet.map((a) => refineLog(seed, [...seed.steps, a]))) },
  { name: "randomTheoremState", logs: () => defaultSeeds(43, 1).map((seed) => randomTheoremState(new Rng(seed), { reflections: true }).engine.transitionEntries) },
  { name: "everyKindTheoremStates", logs: () => everyKindTheoremStates().map(({ state }) => state.engine.transitionEntries) },
];

type Coverage = { readonly kinds: Set<TransitionKind>; readonly modes: Set<Mode>; theoremAfterRefinement: boolean; logs: number };

function cover(logs: Iterable<readonly TransitionLogEntry[]>): Coverage {
  const out: Coverage = { kinds: new Set(), modes: new Set(), theoremAfterRefinement: false, logs: 0 };
  for (const log of logs) {
    out.logs += 1;
    let refined = false;
    for (const entry of log) {
      for (const kind of entry.kinds) {
        out.kinds.add(kind);
        if (kind === "record-theorem" && refined) {
          out.theoremAfterRefinement = true;
        }
        if (kind === "refine-boundary") {
          refined = true;
        }
      }
      for (const mode of entry.modes) {
        out.modes.add(mode);
      }
    }
  }
  return out;
}

function test_the_generators_together_emit_every_kind_and_mode_of_the_alphabet(): void {
  const all: Coverage = { kinds: new Set(), modes: new Set(), theoremAfterRefinement: false, logs: 0 };
  const rows: string[] = [];
  for (const g of GENERATORS) {
    const c = cover(g.logs());
    rows.push(`${g.name} (${c.logs} logs): ${[...c.kinds].sort().join(" ")}${c.modes.size > 0 ? ` | modes ${[...c.modes].join(" ")}` : ""}`);
    c.kinds.forEach((k) => all.kinds.add(k));
    c.modes.forEach((m) => all.modes.add(m));
    all.theoremAfterRefinement ||= c.theoremAfterRefinement;
    all.logs += c.logs;
  }
  console.log(`generator coverage:\n  ${rows.join("\n  ")}`);
  // UL-Classical forbids every kind (C1 freezes Σ), so no generator can log a transition under it;
  // it is the one entry of the alphabet no run can emit, and only for that reason.
  assert.deepEqual([...MODE_RESTRICTIONS.classical], [...TRANSITION_KINDS], "UL-Classical forbids every kind");
  const missing = TRANSITION_ALPHABET.filter((x) => ("kind" in x ? !all.kinds.has(x.kind) : x.mode !== "classical" && !all.modes.has(x.mode)));
  assert.deepEqual(missing, [], "every entry of the transition alphabet is emitted by some generator");
  assert.ok(all.theoremAfterRefinement, "some generator records a theorem after a refinement");
}

test("the shared generators together emit every kind and mode of the transition alphabet", test_the_generators_together_emit_every_kind_and_mode_of_the_alphabet);
