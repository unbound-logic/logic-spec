/**
 * The governed facade of an inquiry (transition rights, docs/records/2026-12-19-transition-rights.md):
 * it builds the boundary system and the engine from Σ₀ as data, keeps both private, and gives each
 * actor of a fixed rights policy a capability handle that carries only the methods of its roles.
 *
 * - Every argument crosses in through plainArguments (src/plain-data.ts), before the gate and before
 *   any check: it reads own property descriptors only, so no getter or setter of an argument runs, and
 *   no trap of a Proxy that is an argument or is nested in one (an object whose own properties its
 *   host computes, such as a vm global made from a Proxy, still can; CORE-21 item 4 excludes it). It
 *   refuses anything but plain data (G66, one fixed message) and passes on a frozen copy, so a later
 *   change to the caller's object reaches nothing. The kernel then keeps its own frozen copies
 *   (snapshotItem and its kin).
 * - Every value crosses out as a copy the facade makes, and a refusal crosses as a fresh error or a
 *   re-tagged copy with the same guard. No engine, registry, snapshot or stored object is returned.
 * - Every handle filter the facade passes is built here from handle ids, so no party function runs
 *   inside it.
 * - The gate reads the actor and its kinds from the handle's closure, never from `this` or from a
 *   property of the handle, and refuses unless the roles hold every kind the call makes (G64).
 * - A Declare runs first on a clone of the registry, the kinds it would log are gated, and only then
 *   it runs on the live registry; a sync the engine refuses is rolled back with restore.
 * - The actor of every stage is kept beside the engine's transition log.
 */

import { BoundarySystem, type BoundaryConfig, type HandleSpec } from "./boundary.ts";
import { admitVerifiedDerivation } from "./deduction.ts";
import {
  InquiryEngine,
  type EngineOptions,
  type LocalStatus,
  type NarrowingProvenanceEntry,
  type StandingRefinementObligation,
} from "./engine.ts";
import { GuardError, guardError, relayed, relayedError } from "./guards.ts";
import { MAX_SIZE, plainArguments } from "./plain-data.ts";
import {
  METHOD_KINDS,
  holdsAll,
  kindRecordOf,
  methodsOf,
  policyProblem,
  withdrawKindsOf,
  type DataBoundaryConfig,
  type HandleMethods,
  type KindRecord,
  type Role,
  type RightsPolicy,
  type RoleHandle,
} from "./rights.ts";
import type { Item } from "./syntax.ts";
import type { Mode, TransitionKind } from "./transitions.ts";

/** Σ₀ as data: the rights policy, the boundaries in order with their configs, and the engine options. */
export type GovernedSpec<P extends RightsPolicy = RightsPolicy> = {
  readonly policy: P;
  readonly boundaries?: readonly { readonly id: string; readonly config?: DataBoundaryConfig }[];
  readonly options?: EngineOptions;
};

/** One entry of the actor log: a stage of the transition log with the actor whose call made it. */
export type ActorLogEntry = {
  readonly stage: number;
  readonly actor: string;
  readonly text: string;
  readonly kinds: readonly [TransitionKind, ...TransitionKind[]];
  readonly modes: readonly Mode[];
};

// The built-ins the facade's entry, exit and gate call, bound when the module loads, so a later
// rewrite of a global does not change them (the kernel's own calls rest on CORE-21's realm
// assumption).
const CLONE: <T>(value: T) => T = structuredClone;
const FREEZE = Object.freeze;
const CREATE = Object.create;
const IS_ARRAY = Array.isArray;
const ENTRIES = Object.entries;

/** DATA_GUARD's one message: it holds nothing of the argument. */
const ENTRY_REFUSAL =
  "Only plain data crosses the governed facade: an argument holds something other than undefined, null, a boolean, a number, a string, or a plain object or dense array of these, or nests them more than 1024 deep, or the arguments together hold more than " +
  MAX_SIZE +
  " objects, keys and characters, counting a shared object again at each place it occurs.";

/** The facade's own frozen copy of a call's arguments: plain data only, read by own descriptors (CORE-21 item 2). */
function entry<const A extends readonly unknown[]>(args: A): A {
  try {
    return plainArguments(args) as unknown as A;
  } catch {
    throw guardError("G66", ENTRY_REFUSAL);
  }
}

/** The error that crosses out for one the kernel threw: a fresh one, with the guard it carried. */
function crossing(error: unknown): Error {
  return error instanceof GuardError ? relayedError(error, error.message) : new Error((error as Error).message);
}

/** Run a kernel call so that whatever it throws crosses out as a fresh error. */
function crossed<T>(run: () => T): T {
  try {
    return run();
  } catch (error) {
    throw crossing(error);
  }
}

/** The ids of a list, as a record with no prototype. */
function idsOf(ids: readonly string[]): { readonly [id: string]: true | undefined } {
  const record: { [id: string]: true } = CREATE(null);
  for (const id of ids) {
    record[id] = true;
  }
  return record;
}

/**
 * The BoundaryConfig of a data config: its parents, native relations and handles, and a handle
 * filter built here from `excluded` or `kept`, so the inherited handles it reads are only compared
 * by id. A config that names more than one of `excluded`, `kept` and `handles` is refused (G66), and so
 * is one that marks a refinement target, which only declareRefinementTarget does.
 */
function configOf(config: DataBoundaryConfig = {}): BoundaryConfig {
  const { excluded, kept, ...declared }: DataBoundaryConfig & Pick<BoundaryConfig, "refinementTarget"> = config;
  if (declared.refinementTarget !== undefined) {
    throw guardError("G66", "A boundary config does not mark a refinement target; declareRefinementTarget declares one.");
  }
  if (Number(excluded !== undefined) + Number(kept !== undefined) + Number(declared.handles !== undefined) > 1) {
    throw guardError("G66", "A boundary config names at most one of excluded, kept and handles.");
  }
  const out = idsOf(excluded ?? []);
  // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: for a config of the declared types, keep is read only when kept is a list, where kept ?? [] is kept, so the fallback is never read.
  const keep = idsOf(kept ?? []);
  return { ...declared, handleFilter: (handle: HandleSpec) => (kept === undefined ? out[handle.id] !== true : keep[handle.id] === true) };
}

/** An inquiry whose transitions only the handles of a fixed rights policy make. */
export class GovernedInquiry<const P extends RightsPolicy = RightsPolicy> {
  readonly #boundaries = new BoundarySystem();
  readonly #engine: InquiryEngine;
  /** The handle of each actor of the policy. */
  readonly #handles: { [actor: string]: object } = CREATE(null);
  /** The actor whose call made each stage: #actors[i] made stage i + 1. */
  readonly #actors: string[] = [];

  constructor(spec: GovernedSpec<P>) {
    const [data]: readonly [unknown] = entry([spec] as const);
    if (typeof data !== "object" || data === null) {
      throw guardError("G66", "The governed facade is built from a record of Σ₀.");
    }
    const { policy, boundaries = [], options } = data as GovernedSpec;
    const problem = policyProblem(policy);
    if (problem !== undefined) {
      throw guardError("G64", `The rights policy is refused: ${problem}.`);
    }
    if (!IS_ARRAY(boundaries)) {
      throw guardError("G66", "The boundaries of Σ₀ are a list.");
    }
    for (const declared of boundaries) {
      const config = configOf(declared.config);
      crossed(() => this.#boundaries.defineBoundary(declared.id, config));
    }
    this.#engine = new InquiryEngine(this.#boundaries, options);
    for (const [actor, roles] of ENTRIES(policy)) {
      this.#handles[actor] = this.#handleOf(actor, kindRecordOf(roles));
    }
  }

  /** The handle of an actor the policy names (G64 for any other). */
  handleFor<const A extends keyof P & string>(actor: A): RoleHandle<Extract<P[A][number], Role>> {
    const [named] = entry([actor] as const);
    const handle = typeof named === "string" ? this.#handles[named] : undefined;
    if (handle === undefined) {
      throw guardError("G64", typeof named === "string" ? `The rights policy names no actor ${JSON.stringify(named)}.` : "The rights policy names no such actor.");
    }
    return handle as RoleHandle<Extract<P[A][number], Role>>;
  }

  /** The transition log, each stage with the actor whose call made it. */
  log(): readonly ActorLogEntry[] {
    const entries = this.#engine.transitionEntries;
    return CLONE(
      entries.map((logged, i) => ({ stage: i + 1, actor: this.#actors[i]!, text: logged.text, kinds: logged.kinds, modes: logged.modes })),
    );
  }

  /** The local status of an item on a boundary at the current stage. */
  status(boundary: string, item: Item): LocalStatus {
    const [b, it] = entry([boundary, item] as const);
    return crossed(() => this.#engine.evaluate([it]).localStatus(b, it));
  }

  /** The standing refinement obligations at the current stage. */
  standingObligations(): readonly StandingRefinementObligation[] {
    return CLONE(crossed(() => this.#engine.evaluate().standingObligations()));
  }

  /** The narrowing provenance of an item on a boundary at the current stage. */
  narrowingProvenance(boundary: string, item: Item): readonly NarrowingProvenanceEntry[] {
    const [b, it] = entry([boundary, item] as const);
    return CLONE(crossed(() => this.#engine.evaluate([it]).narrowingProvenanceOf(b, it)));
  }

  /**
   * The handle of one actor: a frozen object with no prototype that carries only the methods whose
   * kinds its roles hold, each an arrow that closes over the actor and its kinds.
   */
  #handleOf(actor: string, held: KindRecord): object {
    const methods: HandleMethods = {
      observePositive: (boundary, item, baseId, handleAuth) => {
        const [b, it, id, auth] = entry([boundary, item, baseId, handleAuth] as const);
        this.#perform(actor, held, METHOD_KINDS.observePositive, () => this.#engine.observePositive(b, it, id, auth));
      },
      observeNegative: (boundary, item, baseId, handleAuth) => {
        const [b, it, id, auth] = entry([boundary, item, baseId, handleAuth] as const);
        this.#perform(actor, held, METHOD_KINDS.observeNegative, () => this.#engine.observeNegative(b, it, id, auth));
      },
      retract: (baseId) => {
        const [id] = entry([baseId] as const);
        return this.#perform(actor, held, METHOD_KINDS.retract, () => this.#engine.retract(id));
      },
      refineBoundary: (request) => {
        const [req] = entry([request] as const);
        const result = this.#perform(actor, held, METHOD_KINDS.refineBoundary, () => this.#engine.refineBoundary(req));
        // mutation-equivalent next-line ConditionalExpression `!result.ok` -> `true`: relayed returns the copy it is given, and tags it only with a guard its source carries; the engine builds an admitted refinement's result as a new object that refused() never tags, so both branches return an untagged copy of it.
        if (!result.ok) {
          return relayed(result, CLONE(result));
        }
        return CLONE(result);
      },
      recordTheorem: (proof, theoremId, mode) => {
        const [p, id, m] = entry([proof, theoremId, mode] as const);
        const result = this.#perform(actor, held, METHOD_KINDS.recordTheorem, () => admitVerifiedDerivation(this.#engine, p, id, m));
        return result.ok ? CLONE(result) : relayed(result, CLONE(result));
      },
      addIncompatibility: (boundary, leftItem, rightItem, constraintId) => {
        const [b, l, r, id] = entry([boundary, leftItem, rightItem, constraintId] as const);
        return this.#perform(actor, held, METHOD_KINDS.addIncompatibility, () => this.#engine.addIncompatibility(b, l, r, id));
      },
      addStructuralCollapse: (boundary, collapsed, constraintId) => {
        const [b, c, id] = entry([boundary, collapsed, constraintId] as const);
        return this.#perform(actor, held, METHOD_KINDS.addStructuralCollapse, () => this.#engine.addStructuralCollapse(b, c, id));
      },
      witnessCover: (target, cells, constraintId) => {
        const [t, cs, id] = entry([target, cells, constraintId] as const);
        return this.#perform(actor, held, METHOD_KINDS.witnessCover, () => this.#engine.witnessCover(t, cs, id));
      },
      closeDomain: (domain, constraintId) => {
        const [d, id] = entry([domain, constraintId] as const);
        return this.#perform(actor, held, METHOD_KINDS.closeDomain, () => {
          if (this.#boundaries.isRefinementTarget(d)) {
            throw guardError("G65", `CloseDomain of the refinement target "${d}" is refused; close it slot by slot with closeSlot.`);
          }
          return this.#engine.closeDomain(d, id);
        });
      },
      closeSlot: (domain, universal, constraintId) => {
        const [d, u, id] = entry([domain, universal, constraintId] as const);
        return this.#perform(actor, held, METHOD_KINDS.closeSlot, () => {
          // Default-deny: only a refinement target is closed slot by slot.
          if (!this.#boundaries.isRefinementTarget(d)) {
            throw guardError("G70", `CloseSlot of "${d}" is refused: it is not a refinement target; close it whole with closeDomain.`);
          }
          // One shape only, checked on the input before any evaluation: ∀(x : T) R(t̄), with no domain
          // constraint and one atom as its body, so the slot closed holds one literal, and M1 (i) judged it.
          if (u.kind !== "forall" || u.domain !== d || u.domainConstraint !== undefined || u.body.kind !== "atom") {
            throw guardError("G70", `CloseSlot(${d}, u) is refused: u must be ∀(x : ${d}) R(t̄), with no domain constraint and one atom as its body.`);
          }
          const relation = u.body.relation;
          // declareRefinementTarget gives a target one parent, which the registry keeps.
          const [parent] = this.#boundaries.declaredParents(d);
          // One admitted refinement into the target whose provenance slot is (d, u), asked from the
          // declared parent, with the body's relation as its target relation. It reads each entry's
          // request, never its standing, so the verdict is the same whatever the standing is now.
          // mutation-equivalent next-line ArrayDeclaration `[u]` -> `[]`: narrowingProvenanceOf reads the record of refinements, not the query, and evaluate refuses a query only for a boundary 𝔅(Σ) does not declare, while u names only d, which declareRefinementTarget marks only once the registry declares it, and no facade call removes a boundary.
          const answered = crossed(() => this.#engine.evaluate([u]).narrowingProvenanceOf(d, u)).some(
            // mutation-equivalent next-line ConditionalExpression `e.request.targetRelation === relation` -> `true`: an entry of the slot (d, u) has as universal u up to bound names and the domain, whose only relation is the body's, and refineBoundary admits only a request whose target relation occurs in its universal by nameKey, which is injective (G09, M1-target-absent), so the target relation of every entry is relation.
            (e) => e.request.fromBoundary === parent && e.request.targetRelation === relation,
          );
          if (!answered) {
            throw guardError("G70", `CloseSlot(${d}, u) is refused: no refinement admitted into "${d}" from its parent "${parent}" has the provenance slot u with the target relation "${relation}".`);
          }
          return this.#engine.closeSlot(d, u, id);
        });
      },
      withdraw: (constraintId) => {
        const [id] = entry([constraintId] as const);
        // mutation-equivalent next-line ArrowFunction `() => this.#engine.constraintKind(id)` -> `() => undefined`: RIGHTS gives every withdraw kind to the registrar alone, so a handle that carries withdraw holds all four and passes the gate for all four as for one; and the registry is synced between calls, so constraintKind's sync never throws and withdraw runs it again.
        const kind = crossed(() => this.#engine.constraintKind(id));
        return this.#perform(actor, held, withdrawKindsOf(kind), () => this.#engine.withdraw(id));
      },
      declareBoundary: (id, config) => {
        const [i, c] = entry([id, config] as const);
        const declared = configOf(c);
        this.#declare(actor, held, (bounds) => bounds.defineBoundary(i, declared));
      },
      declareRefinementTarget: (id, parent, excluded) => {
        const [i, p, ex] = entry([id, parent, excluded] as const);
        const declared = { ...configOf({ parents: [p], excluded: ex }), refinementTarget: true };
        this.#declare(actor, held, (bounds) => bounds.defineBoundary(i, declared));
      },
      declareDisjoint: (a, b) => {
        const [x, y] = entry([a, b] as const);
        this.#declare(actor, held, (bounds) => bounds.declareDisjoint(x, y));
      },
      defineMeet: (a, b, meetId) => {
        const [x, y, m] = entry([a, b, meetId] as const);
        this.#declare(actor, held, (bounds) => bounds.defineMeet(x, y, m));
      },
      registerCover: (target, cells, id) => {
        const [t, cs, i] = entry([target, cells, id] as const);
        return this.#declare(actor, held, (bounds) => bounds.registerCover(t, cs, i));
      },
    };
    const handle: { [method: string]: unknown } = CREATE(null);
    for (const method of methodsOf(held)) {
      handle[method] = methods[method];
    }
    return FREEZE(handle);
  }

  /** The gate: the actor's roles hold every kind of the list (G64). */
  // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: this gate never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log, and the gate of #perform never refuses either. It stays for a kind a later change adds.
  #gate(actor: string, held: KindRecord, kinds: readonly TransitionKind[]): void {
    // mutation-equivalent next-line ConditionalExpression `!holdsAll(held, kinds)` -> `false`: this gate never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log, and the gate of #perform never refuses either. It stays for a kind a later change adds.
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: this gate never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log, and the gate of #perform never refuses either. It stays for a kind a later change adds.
    if (!holdsAll(held, kinds)) {
      // mutation-equivalent next-line StringLiteral `"G64"` -> `""`: this gate never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log, and the gate of #perform never refuses either. It stays for a kind a later change adds.
      // mutation-equivalent next-line StringLiteral `` `The roles of the actor ${JSON.stringify(actor)} do not hold every kind of ${kinds.join(", ")}.` `` -> ``` `` ```: this gate never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log, and the gate of #perform never refuses either. It stays for a kind a later change adds.
      // mutation-equivalent next-line StringLiteral `", "` -> `""`: this gate never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log, and the gate of #perform never refuses either. It stays for a kind a later change adds.
      throw guardError("G64", `The roles of the actor ${JSON.stringify(actor)} do not hold every kind of ${kinds.join(", ")}.`);
    }
  }

  /** Every stage made since the last call is the actor's. */
  #attribute(actor: string): void {
    const stage = this.#engine.stage;
    while (this.#actors.length < stage) {
      this.#actors.push(actor);
    }
  }

  /** One kernel transition: gated, run so that its errors cross as fresh ones, and attributed. */
  #perform<T>(actor: string, held: KindRecord, kinds: readonly TransitionKind[], run: () => T): T {
    // mutation-equivalent next-line CallExpression `this.#gate(actor, held, kinds);` -> `;`: a handle carries a method only when its roles hold one of the method's kinds, every method run here makes one kind but withdraw, and RIGHTS gives every withdraw kind to the registrar alone, so this gate never refuses.
    this.#gate(actor, held, kinds);
    try {
      return crossed(run);
    } finally {
      this.#attribute(actor);
    }
  }

  /**
   * One Declare: the edit runs on a clone of the registry, the kinds it logged there are gated, and
   * only then it runs on the live registry, which the engine syncs at once. The registry is synced
   * between calls, so a clone of it is the registry as the engine reads it; a sync the engine refuses
   * (G30, G03) restores that clone in place, and the refusal crosses out.
   */
  #declare<T>(actor: string, held: KindRecord, edit: (bounds: BoundarySystem) => T): T {
    const snapshot = this.#boundaries.clone();
    const trial = this.#boundaries.clone();
    // mutation-equivalent next-line ArrowFunction `() => edit(trial)` -> `() => undefined`: the gate below then reads no kind, and it never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log; and an edit the registry refuses is refused on the live registry below with the same error, where restore puts back the state it is in.
    crossed(() => edit(trial));
    // mutation-equivalent next-line CallExpression `this.#gate(actor, held, trial.editsSince(snapshot.state));` -> `;`: this gate never refuses: RIGHTS gives every kind of Declare to the registrar alone, so a handle that carries the method of a Declare holds every kind its edit can log; and editsSince only reads, and answers, since the trial was made from the state of the snapshot.
    this.#gate(actor, held, trial.editsSince(snapshot.state));
    try {
      const result = edit(this.#boundaries);
      this.#attribute(actor);
      return result;
    } catch (error) {
      this.#boundaries.restore(snapshot);
      throw crossing(error);
    }
  }
}
