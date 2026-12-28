/**
 * Guard identifiers of the kernel's refusal sites (design K8).
 *
 * Every refusal site of `src/` (a `throw`, a returned `{ ok: false … }`, a returned violation, or a
 * call to a refusal helper) names exactly one guard of this list by a string literal. Several sites
 * may share an ID when they are code paths of one guard; one site never names two IDs.
 *
 * G01–G47 are the guards of the phase-0 audit of the specification. An audited guard with no refusal
 * site of its own is left out and its number stays reserved: G11 and G12 are properties the kernel
 * does not refuse on; G15 shares its one site with G14, G31 the sites of G20 and G21, and G17a, the
 * condition under which M1(iii) applies, the sites of G17b and G17c; G23, G24, G39 and G40 have no
 * refusal site in the kernel. G48 onwards name kernel-only guards and internal throws; each carries a
 * one-line comment naming its sentence of the specification, or `kernel-only`.
 */
export const GUARD_IDS = [
  "G01", // an item, query or derivation names only boundaries of 𝔅(Σ) (core:134).
  "G02", // a cover a theorem requires names only boundaries of 𝔅(Σ) (core:134).
  "G03", // an identifier already used is not spent again: boundaries, covers, constraints, observations, theorems (core:134, core:254).
  "G04", // a base observation is not recorded on ⊥_B (core:135).
  "G05", // the handles of an observed item lie in Dom(B), many-sorted (core:135, core:113, core:117).
  "G06", // handle authentication I_B: a handle keeps its criterion, Anti-Equivocation (core:117, core:113).
  "G07", // ⊥ has no positive witness: ⊥ ∉ G⁺ (core:229).
  "G08", // universal and δ of RefineBoundary name only handles of Dom(⊤_B) (core:137).
  "G09", // the target relation of RefineBoundary occurs in the universal (core:137).
  "G10", // RefineBoundary excises at least one handle of Dom(B) (core:137).
  "G13", // M1(i): δ does not reference the target relation directly (core:139).
  "G14", // M1(i): no literal of δ reaches a literal of the universal on B' along the links of CORE-22 (core:139); G15 shares this site.
  "G16", // M1(ii): the handles δ names lie in Dom(B) (core:139).
  "G16k", // M1(ii): the handles δ excises are not contingent in B (core:139, core:113).
  "G17b", // M1(iii): δ has a certain Live positive witness +δ(u) on a surviving u that nothing possible refutes (core:139, CORE-23).
  "G17c", // M1(iii): no surviving v has a possible Live −δ(v) (core:139, CORE-23).
  "G18", // M1(iv): Dom(B′) keeps no handle with a possible Live −δ(h) and leaves out only those with a certain one (core:139, CORE-23).
  "G19", // incompatibility and collapse items name only Dom(⊤_B) handles (core:140).
  "G20", // a cover is refused while a cell does not refine its target, Axiom 1 (core:101).
  "G21", // cover validity, judged against the current boundary system (core:101).
  "G22", // CloseDomain names a declared D ≠ ⊥_B (core:141, core:134).
  "G25", // domain monotonicity of a sub-boundary under each parent (core:113, core:80).
  "G26", // contingent status is inherited; a sub-boundary cannot redeclare it structural (core:113).
  "G27", // no non-empty boundary lies below two disjoint ones (core:80).
  "G28", // a meet and a disjointness of one pair refuse each other (core:80, core:101).
  "G29", // a meet refines both members, and its inferred refinements keep the boundary system well formed (core:80).
  "G30", // monotoneOnly: a Declare that withdraws a cover, unwitnesses one or invalidates a closure is refused (core:143).
  "G32", // no eigenvariable, witness variable or handle outside Dom(⊤_B) enters Σ through a theorem, nor what no derivation introduces (core:254).
  "G33", // no B ⊩⁺ ⊥ is recorded on a non-empty boundary (core:254).
  "G34", // only derivations within UL-Core's rules are admitted; ex falso is verified but not admitted (core:343, core:287).
  "G35", // derivation items name only boundaries of 𝔅(Σ), ⊥_B excluded (core:255).
  "G36", // a named base observation is in G± (core:343).
  "G37", // a cited ground is Live (core:343).
  "G38", // cover steps (cover ∨I, ∨E, Cover-Gluing) need witnessed covers (core:343, core:101).
  "G41", // Weaken-Boundary and assumption chaining need B ⊑ D (mt:135, MT-4).
  "G42", // ∀I eigenvariables and ∃E witness variables are fresh w.r.t. Σ and do not escape (core:250, core:252).
  "G43", // an overlap is used only when the registered meets settle it (core item 14, Scoped Cut).
  "G44a", // refl-intro and reflection evaluation read a frozen Σ_t, t < current stage (core:52).
  "G44b", // reflection stratification: a definition reflects only below its own level (core, Refl_n).
  "G44c", // strict positivity of a recursive definition system (core, formation).
  "G44d", // UL-Minimal and UL-Intuitionistic derivations need a monotoneOnly, glut-free Σ at admission (core:287).
  "G44e", // UL-Classical closure conditions (C1)–(C7), on a frozen Σ (core, UL-Classical).
  "G45", // M2: RefineBoundary needs the original claim certainly refuted on B, its own word left out (core:137, CORE-23).
  "G46", // RefineBoundary's target B′ is a declared non-empty sub-boundary of B (core:137).
  "G47", // equiv-subst rewrites only relations native to the congruence boundary (core item 14).
  "G48", // UL-Minimal closure conditions: monotoneOnly and No-Gluts (core, UL-Minimal).
  "G49", // UL-Intuitionistic: no non-empty boundary witnesses ⊥, so ⊥ → C stays sound (core, UL-Intuitionistic).
  "G50", // a non-empty boundary is never declared below ⊥_B (core:80, ⊥_B refines only itself).
  "G51", // cover Non-Vacuity: an empty cover covers no non-empty boundary (core:101).
  "G52", // kernel-only: a cover query names a registered cover.
  "G53", // kernel-only resource limits: cover-closure cells, Π(Σ) rounds and provenance entries are refused, never truncated.
  "G54", // kernel-only: an internal invariant failed; a kernel fault, never a refusal of a request.
  "G55", // kernel-only: a proof node has the form its rule requires (rule shapes, assumption scoping), read from the request alone.
  "G56", // a term of a proof node is a scoped variable or a handle admissible in its boundary (core:113, core:250).
  "G57", // admission refuses a verified derivation that recording would refuse (core:254, through recordTheorem).
  "G58", // monotoneOnly (T10a) forbids Retract and Withdraw (core:287).
  "G59", // a constraint (incompatibility or collapse) is not registered on ⊥_B (core:140).
  "G60", // kernel-only: evaluateAtStage names an archived stage 0 ≤ t ≤ current stage.
  "G61", // M2 sort check: the universal of RefineBoundary ranges over B (kernel K10, core:137).
  "G62", // kernel-only: andAll and orAll need at least one item.
  "G63", // RefineBoundary names only boundaries of 𝔅(Σ): G01 on the refine chain, replayed with it (core:134, core:137).
  "G64", // the governed facade: the actor's roles hold every kind the call makes, the policy is well formed and names the actor (transition rights, docs/records/2026-12-19-transition-rights.md).
  "G65", // the governed facade: CloseDomain of a refinement target is refused; it is closed slot by slot (slot closure).
  "G66", // the governed facade: only plain data crosses it, and a boundary config names at most one handle list (transition rights).
  "G67", // CloseSlot names a declared D ≠ ⊥_B (core:155, core:134).
  "G68", // CloseSlot's u is a ∀ whose domain is D by name (core:155).
  "G69", // CloseSlot's u names only boundaries of 𝔅(Σ) (core:134).
  "G70", // the governed facade: CloseSlot only of a refinement target's slot, admitted, asked from its declared parent, with an atomic body of its target relation (core:196, CORE-21 items 3 and 5).
  "G71", // a registered meet is not replaced by a different one (core:80).
  "G72", // a boundary system put back behind the state a stage read is refused until it is at that state or at one made from it (core:157).
  "G73", // kernel-only: defineBoundary's handle filter changed the boundary system during the declaration.
  "G74", // an item is of a kind the grammar has (core:28, core:53).
  "G75", // a refinement target has one parent (core §2 item 7, CORE-23).
] as const;

export type GuardId = (typeof GUARD_IDS)[number];

// A guard is checked against GUARD_IDS whenever a refusal is built with it, not only by tsc: a guard
// outside the list is a kernel fault, never a refusal of a request. Stryker's StringLiteral mutator
// turns a guard's literal into "", never into another guard, so this check makes every such mutant
// of a site that a test executes fail loudly rather than mislabel the refusal (mutation-runs.md).
const KNOWN_GUARDS: ReadonlySet<string> = new Set(GUARD_IDS);

/** A kernel fault: a refusal named a guard outside GUARD_IDS. Not a GuardError, so no site takes it for a refusal. */
export class GuardFault extends Error {}

/** The guard itself, once it is shown to be one of GUARD_IDS; a GuardFault otherwise. */
function known(guard: GuardId): GuardId {
  if (!KNOWN_GUARDS.has(guard)) {
    throw new GuardFault(`kernel fault: a refusal names ${JSON.stringify(guard)}, which is no guard of GUARD_IDS`);
  }
  return guard;
}

// Only this module constructs a GuardError or a refusal value, so that tsc rejects a refusal that
// no guard built: the constructor of GuardError asks for a token no other module can name, and a
// refusal value carries a brand that only refused and relayed add.
const CONSTRUCT: unique symbol = Symbol("GuardError");

/** An error thrown by a refusal site, carrying the guard that refused. Built only by guardError and relayedError. */
export class GuardError extends Error {
  readonly guard: GuardId;

  constructor(_token: typeof CONSTRUCT, guard: GuardId, message: string) {
    super(message);
    this.guard = known(guard);
  }
}

/** Build the error a throwing refusal site throws. */
export function guardError(guard: GuardId, message: string): GuardError {
  return new GuardError(CONSTRUCT, guard, message);
}

// The brand is a class with an ECMAScript private field: no other declaration has that field, and a
// spread or a rebuilt object drops it, so the only way to the brand outside a cast is refused or
// relayed. It exists in types only; at run time a refusal is the plain object its site built.
declare class RefusalBrand {
  #refused: true;
}

/** A refusal value: the refused branch of a result type, built only by refused or relayed. */
export type Refused<T> = T & RefusalBrand;

/** What a relay site relays: a refusal value or a GuardError, so that it always carries a guard. */
export type GuardCarrier = Refused<object> | GuardError;

// The guard of a returned refusal is kept beside the refusal, not in it, so that the result
// types and the values the callers compare stay as they were.
const REFUSAL_GUARDS = new WeakMap<object, GuardId>();

/** Tag a returned refusal with the guard that refused. */
export function refused<const T extends object>(guard: GuardId, refusal: T): Refused<T> {
  REFUSAL_GUARDS.set(refusal, known(guard));
  return refusal as Refused<T>;
}

/**
 * Carry the guard of an earlier refusal (a thrown error or a returned refusal) over to a refusal
 * built from it. A relay site names no guard of its own: the guard travels with the refusal.
 */
export function relayed<const T extends object>(source: GuardCarrier, refusal: T): Refused<T> {
  const guard = guardOf(source);
  if (guard !== undefined) {
    REFUSAL_GUARDS.set(refusal, guard);
  }
  return refusal as Refused<T>;
}

/** Build the error that rethrows an earlier refusal as an error, keeping its guard. */
export function relayedError(source: GuardCarrier, message: string): Error {
  const guard = guardOf(source);
  return guard === undefined ? new Error(message) : new GuardError(CONSTRUCT, guard, message);
}

/** The guard a refusal carries, if any. */
export function guardOf(value: unknown): GuardId | undefined {
  if (value instanceof GuardError) {
    return value.guard;
  }
  // WeakMap.prototype.get returns undefined for a key it cannot hold, such as a primitive (ECMA-262),
  // so no value needs a check of its own before the lookup.
  return REFUSAL_GUARDS.get(value as object);
}
