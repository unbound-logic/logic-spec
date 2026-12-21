/**
 * Transition rights (docs/records/2026-12-19-transition-rights.md): the roles of an inquiry, the
 * roles that may make each transition kind, which kinds are gating, the methods of a capability
 * handle with the kinds each makes, and the check of a rights policy. Data and pure checks only:
 * the facade of governed.ts holds the refusal sites. Each record below is total over its union, so
 * the typecheck refuses a kind or a method that is left out, and an extra one.
 */

import type { BoundaryConfig } from "./boundary.ts";
import type { DeductionMode, DerivationResult, ProofNode } from "./deduction.ts";
import { WITHDRAW_KIND, type ConstraintKind, type HandleAuth, type M1RefinementRequest, type M1Result } from "./engine.ts";
import type { GuardId } from "./guards.ts";
import type { Item } from "./syntax.ts";
import type { TransitionKind } from "./transitions.ts";

/** The roles, a closed list: a policy that names anything else is refused. */
export const ROLES = ["claimant", "observer", "registrar", "arbiter"] as const;

export type Role = (typeof ROLES)[number];

/**
 * The roles that may make each kind. A kind with no role is made by nobody. The claimant holds only
 * the refinement and the recording of a checked theorem; the observer Observe in both polarities;
 * the arbiter Retract; the registrar every Declare, Constrain, WitnessCover, CloseDomain, CloseSlot
 * and Withdraw. A meet replacement has no holder until kernel-meet-replacement is decided.
 */
export const RIGHTS = {
  "observe-positive": ["observer"],
  "observe-negative": ["observer"],
  retract: ["arbiter"],
  "refine-boundary": ["claimant"],
  "constrain-incompatibility": ["registrar"],
  "constrain-collapse": ["registrar"],
  "witness-cover": ["registrar"],
  "close-domain": ["registrar"],
  "close-slot": ["registrar"],
  "withdraw-incompatibility": ["registrar"],
  "withdraw-collapse": ["registrar"],
  "withdraw-cover": ["registrar"],
  "withdraw-closure": ["registrar"],
  "declare-boundary": ["registrar"],
  "declare-disjointness": ["registrar"],
  "declare-meet": ["registrar"],
  "declare-cover": ["registrar"],
  "declare-meet-replacement": [],
  "record-theorem": ["claimant", "observer", "registrar", "arbiter"],
} as const satisfies Record<TransitionKind, readonly Role[]>;

/**
 * Whether a kind is gating: its Lean counterpart is Retract, Withdraw, Constrain, CloseDomain,
 * CloseSlot or Declare, which MT-11 (a) and (b) exclude from the claimant's moves, or Observe, which
 * (c) excludes.
 * The meet replacement has no counterpart and is gating.
 */
export const GATING = {
  "observe-positive": true,
  "observe-negative": true,
  retract: true,
  "refine-boundary": false,
  "constrain-incompatibility": true,
  "constrain-collapse": true,
  "witness-cover": true,
  "close-domain": true,
  "close-slot": true,
  "withdraw-incompatibility": true,
  "withdraw-collapse": true,
  "withdraw-cover": true,
  "withdraw-closure": true,
  "declare-boundary": true,
  "declare-disjointness": true,
  "declare-meet": true,
  "declare-cover": true,
  "declare-meet-replacement": true,
  "record-theorem": false,
} as const satisfies Record<TransitionKind, boolean>;

/** The guard of a refused right, a refused policy and an actor the policy does not name. */
export const RIGHTS_GUARD = "G64" as const satisfies GuardId;
/** The guard that refuses CloseDomain of a refinement target. */
export const TARGET_GUARD = "G65" as const satisfies GuardId;
/**
 * The guard of the facade's policy for CloseSlot: a refinement target, a slot of a refinement
 * admitted into it, asked from its declared parent, whose body is one atom of its target relation.
 */
export const SLOT_GUARD = "G70" as const satisfies GuardId;
/** The guard of an argument that is not plain data, and of a boundary config that names two handle lists. */
export const DATA_GUARD = "G66" as const satisfies GuardId;

/**
 * A boundary declaration as data: a BoundaryConfig without its handle filter, and at most one of
 * `excluded` or `kept`, the ids of the inherited handles to leave out or to keep. The facade builds
 * the filter from the ids itself, so no function of a party runs inside it.
 */
export type DataBoundaryConfig = Omit<BoundaryConfig, "handleFilter"> & {
  readonly excluded?: readonly string[];
  readonly kept?: readonly string[];
};

/** The methods a handle may carry, each with the transition it makes (spec/core.md §2 item 7). */
export type HandleMethods = {
  readonly observePositive: (boundary: string, item: Item, baseId: string, handleAuth?: HandleAuth) => void;
  readonly observeNegative: (boundary: string, item: Item, baseId: string, handleAuth?: HandleAuth) => void;
  readonly retract: (baseId: string) => boolean;
  readonly refineBoundary: (request: M1RefinementRequest) => M1Result;
  readonly recordTheorem: (proof: ProofNode, theoremId: string, mode?: DeductionMode) => DerivationResult;
  readonly addIncompatibility: (boundary: string, leftItem: Item, rightItem: Item, constraintId?: string) => string;
  readonly addStructuralCollapse: (boundary: string, collapsed: Item, constraintId?: string) => string;
  readonly witnessCover: (target: string, cells: readonly string[], constraintId?: string) => string;
  readonly closeDomain: (domain: string, constraintId?: string) => string;
  readonly closeSlot: (domain: string, universal: Item, constraintId?: string) => string;
  readonly withdraw: (constraintId: string) => boolean;
  readonly declareBoundary: (id: string, config?: DataBoundaryConfig) => void;
  readonly declareRefinementTarget: (id: string, parent: string, excluded: readonly string[]) => void;
  readonly declareDisjoint: (a: string, b: string) => void;
  readonly defineMeet: (a: string, b: string, meetId: string) => void;
  readonly registerCover: (target: string, cells: readonly string[], id?: string) => string;
};

export type HandleMethod = keyof HandleMethods;

/**
 * The kinds each method can make. A handle carries a method when its roles hold at least one of
 * them; the facade checks at run time that they hold every kind the call makes.
 */
export const METHOD_KINDS = {
  observePositive: ["observe-positive"],
  observeNegative: ["observe-negative"],
  retract: ["retract"],
  refineBoundary: ["refine-boundary"],
  recordTheorem: ["record-theorem"],
  addIncompatibility: ["constrain-incompatibility"],
  addStructuralCollapse: ["constrain-collapse"],
  witnessCover: ["witness-cover"],
  closeDomain: ["close-domain"],
  closeSlot: ["close-slot"],
  withdraw: ["withdraw-incompatibility", "withdraw-collapse", "withdraw-cover", "withdraw-closure"],
  declareBoundary: ["declare-boundary"],
  declareRefinementTarget: ["declare-boundary"],
  declareDisjoint: ["declare-disjointness"],
  defineMeet: ["declare-meet", "declare-meet-replacement"],
  registerCover: ["declare-cover"],
} as const satisfies Record<HandleMethod, readonly [TransitionKind, ...TransitionKind[]]>;

/** The methods in a fixed order. */
export const HANDLE_METHODS = Object.keys(METHOD_KINDS) as readonly HandleMethod[];

/** The kinds a union of roles holds. */
export type KindsOf<R extends Role> = { [K in TransitionKind]: R extends (typeof RIGHTS)[K][number] ? K : never }[TransitionKind];

/** The methods of a handle for a union of roles: those with a kind the roles hold. */
export type MethodsOf<R extends Role> = {
  [M in HandleMethod]: [Extract<(typeof METHOD_KINDS)[M][number], KindsOf<R>>] extends [never] ? never : M;
}[HandleMethod];

/** The handle of an actor with the roles R: its methods and no other property. */
export type RoleHandle<R extends Role> = { readonly [M in MethodsOf<R>]: HandleMethods[M] };

type GatingKind = { [K in TransitionKind]: (typeof GATING)[K] extends true ? K : never }[TransitionKind];
type Holds<T extends true> = T;

/** Checked by tsc: the claimant row holds no gating kind (MT-11's hypothesis). */
export type ClaimantHoldsNoGatingKind = Holds<[Extract<KindsOf<"claimant">, GatingKind>] extends [never] ? true : false>;
/** Checked by tsc: every kind is made by some method. */
export type EveryKindHasAMethod = Holds<[Exclude<TransitionKind, (typeof METHOD_KINDS)[HandleMethod][number]>] extends [never] ? true : false>;

/** A rights policy: each actor id with its roles. It is fixed with Σ₀; no transition changes it. */
export type RightsPolicy = Readonly<Record<string, readonly Role[]>>;

/** The kinds a set of roles holds, as a frozen record with no prototype: a kind it holds maps to true. */
export type KindRecord = { readonly [K in TransitionKind]?: true };

const FREEZE = Object.freeze;
const CREATE = Object.create;
const KEYS = Object.keys;
const IS_ARRAY = Array.isArray;
const KINDS = KEYS(RIGHTS) as readonly TransitionKind[];

/** Whether a value is one of the roles. */
export function isRole(value: unknown): value is Role {
  return (ROLES as readonly unknown[]).includes(value);
}

/** The kinds the roles hold together. */
export function kindRecordOf(roles: readonly Role[]): KindRecord {
  const record: { [K in TransitionKind]?: true } = CREATE(null);
  for (const kind of KINDS) {
    const holders: readonly Role[] = RIGHTS[kind];
    if (roles.some((role) => holders.includes(role))) {
      record[kind] = true;
    }
  }
  return FREEZE(record);
}

/**
 * Whether the record holds every kind of the list; the empty list is held. The gate of the facade:
 * it reads the record and the list by index and calls no built-in.
 */
export function holdsAll(held: KindRecord, kinds: readonly TransitionKind[]): boolean {
  for (let i = 0; i < kinds.length; i += 1) {
    if (held[kinds[i]!] !== true) {
      return false;
    }
  }
  return true;
}

/** The methods whose kinds the record holds at least one of, in the order of HANDLE_METHODS. */
export function methodsOf(held: KindRecord): readonly HandleMethod[] {
  return HANDLE_METHODS.filter((method) => METHOD_KINDS[method].some((kind) => held[kind] === true));
}

/** The first gating kind the record holds, if it holds one. */
export function gatingKindOf(held: KindRecord): TransitionKind | undefined {
  return KINDS.find((kind) => held[kind] === true && GATING[kind]);
}

/**
 * The kinds a Withdraw of a constraint of the given kind makes: the one WITHDRAW_KIND names, or all
 * four for an identifier that names no constraint in force, since the call does not say which kind
 * it withdraws.
 */
export function withdrawKindsOf(kind: ConstraintKind | undefined): readonly TransitionKind[] {
  return kind === undefined ? METHOD_KINDS.withdraw : [WITHDRAW_KIND[kind]];
}

/**
 * Why a policy is refused, or undefined when it is accepted. Read from data only: every actor holds
 * a non-empty list of roles of ROLES, and an actor that holds the claimant's role holds no gating
 * kind through its roles together (separation of duties, MT-11's hypothesis).
 */
export function policyProblem(policy: RightsPolicy): string | undefined {
  if (typeof policy !== "object" || policy === null) {
    return "the policy is no record of actors";
  }
  for (const actor of KEYS(policy)) {
    const roles: unknown = policy[actor];
    if (!IS_ARRAY(roles) || roles.length === 0) {
      return `the actor ${JSON.stringify(actor)} holds no list of roles`;
    }
    if (!roles.every(isRole)) {
      return `the actor ${JSON.stringify(actor)} names a role outside ${ROLES.join(", ")}`;
    }
    const gating = gatingKindOf(kindRecordOf(roles));
    if (roles.includes("claimant") && gating !== undefined) {
      return `the actor ${JSON.stringify(actor)} holds the claimant's role and the gating kind ${gating}`;
    }
  }
  return undefined;
}
