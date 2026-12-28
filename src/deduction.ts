/**
 * Prawitz-style natural deduction proof verifier for UL-Core, UL-Minimal, and
 * UL-Intuitionistic: hypothetical sub-proof discharge (→I), open-domain schematic
 * ∀I with strict eigenvariable freshness, ∃E, standalone Cover-Gluing, boundary-scoped
 * congruence, stratified cross-stage reflection (Refl_k@Σ_t), and mode-isolated ⊥E.
 *
 * Bridges verified derivations back into InquiryEngine with full base-leaf provenance.
 */

import { BOT_BOUNDARY, isAdmissibleTerm, type BoundarySystem } from "./boundary.ts";
import { type CoverDependency, type EvaluationSnapshot, type GroundDependency, type InquiryEngine, type IntroducedGround } from "./engine.ts";
import {
  and,
  collectAllIdentifiers,
  collectHandles,
  computeItemLevel,
  equiv,
  exists,
  flip,
  forall,
  alphaKey,
  implies,
  itemKey,
  or,
  reflectionLevelsAreNatural,
  substituteHandle,
  type Item,
  type Polarity,
} from "./syntax.ts";
import { refused, type Refused } from "./guards.ts";

export type DeductionMode = "UL-Core" | "UL-Minimal" | "UL-Intuitionistic";

export type ProofViolation =
  | "invalid-boundary"
  | "mode-precondition"
  | "ground-not-live"
  | "unknown-assumption"
  | "shadowed-assumption"
  | "type-mismatch"
  | "disjoint-meet"
  | "unknown-meet"
  | "unwitnessed-cover"
  | "eigenvariable-not-fresh"
  | "eigenvariable-escape"
  | "inadmissible-term"
  | "non-native-relation"
  | "stratification-violation"
  | "ex-falso-disallowed"
  | "mode-only-rule"
  | "open-assumptions"
  | "unrecordable-theorem";

export type ProofNode =
  | {
      readonly kind: "live-ground";
      readonly boundary: string;
      readonly polarity: Polarity;
      readonly item: Item;
      /** A base observation the proof cites by name; otherwise only the slot's authority counts. */
      readonly baseId?: string;
    }
  | { readonly kind: "assume"; readonly assumptionId: string; readonly boundary: string }
  | { readonly kind: "weaken-boundary"; readonly proof: ProofNode; readonly toBoundary: string }
  | {
      readonly kind: "implies-intro";
      readonly boundary: string;
      readonly assumptionId: string;
      readonly antecedent: Item;
      readonly body: ProofNode;
    }
  | { readonly kind: "implies-elim"; readonly premise: ProofNode; readonly conditional: ProofNode }
  | { readonly kind: "and-intro"; readonly left: ProofNode; readonly right: ProofNode }
  | { readonly kind: "and-elim"; readonly pair: ProofNode; readonly side: "left" | "right" }
  | {
      readonly kind: "or-intro";
      readonly witness: ProofNode;
      readonly side: "left" | "right";
      readonly other: Item;
    }
  | {
      readonly kind: "or-cover-intro";
      readonly boundary: string;
      readonly left: Item;
      readonly right: Item;
      readonly cellProofs: readonly { readonly cell: string; readonly proof: ProofNode }[];
    }
  | {
      readonly kind: "or-elim";
      readonly disjunction: ProofNode;
      readonly leftAssumpId: string;
      readonly leftBranch: ProofNode;
      readonly rightAssumpId: string;
      readonly rightBranch: ProofNode;
    }
  | {
      readonly kind: "cover-glue";
      readonly boundary: string;
      readonly item: Item;
      readonly cellProofs: readonly { readonly cell: string; readonly proof: ProofNode }[];
    }
  | {
      readonly kind: "forall-intro";
      readonly boundary: string;
      readonly variable: string;
      readonly domain: string;
      readonly eigenvar: string;
      readonly templateBody: Item;
      readonly body: ProofNode;
      readonly domainConstraint?: Item;
      readonly constraintAssumpId?: string;
    }
  | {
      readonly kind: "forall-elim";
      readonly universal: ProofNode;
      readonly term: string;
      readonly constraintProof?: ProofNode;
    }
  | {
      readonly kind: "exists-intro";
      readonly witnessTerm: string;
      readonly variable: string;
      readonly domain: string;
      readonly templateBody: Item;
      readonly witnessProof: ProofNode;
      readonly domainConstraint?: Item;
      readonly constraintProof?: ProofNode;
    }
  | {
      readonly kind: "exists-elim";
      readonly existential: ProofNode;
      readonly witnessVar: string;
      readonly assumptionId: string;
      readonly body: ProofNode;
      readonly constraintAssumpId?: string;
    }
  | { readonly kind: "flip-intro"; readonly inner: ProofNode }
  | { readonly kind: "flip-elim"; readonly inner: ProofNode }
  | { readonly kind: "equiv-refl"; readonly boundary: string; readonly term: string }
  | {
      readonly kind: "equiv-subst";
      readonly equivProof: ProofNode;
      readonly targetProof: ProofNode;
      readonly direction: "left-to-right" | "right-to-left";
      /** The argument position rewritten; required when the handle occurs more than once. */
      readonly position?: number;
    }
  | { readonly kind: "refl-intro"; readonly boundary: string; readonly reflItem: Item }
  | { readonly kind: "ex-falso-bottom"; readonly bottomProof: ProofNode; readonly target: Item };

/**
 * The verifier's own frozen copy of a proof: each own field of each node read once, and every
 * nested node, item, array and cell proof copied the same way. The copy follows the proof's shape,
 * not its rules, since a proof is external input that may come from JSON and need not have its
 * declared types: whatever shape the caller passed, the verifier's checks see that shape, and
 * admission records what they checked, however the caller's objects answer a second read.
 */
export function snapshotProof(proof: ProofNode): ProofNode {
  return snapshotValue(proof) as ProofNode;
}

/**
 * A frozen copy of an array or object, each own enumerable field read once; any other value as it
 * is. Any object is copied, whatever its prototype, and an array is copied by Array.from, so the
 * list is iterated once and the copy is what is checked and recorded.
 */
function snapshotValue(value: unknown): unknown {
  if (Array.isArray(value)) {
    return Object.freeze(Array.from(value, snapshotValue));
  }
  if (Object(value) === value) {
    return Object.freeze(Object.fromEntries(Object.entries(value as object).map(([key, field]) => [key, snapshotValue(field)])));
  }
  return value;
}

export type DerivationResult =
  | {
      readonly ok: true;
      readonly boundary: string;
      readonly polarity: Polarity;
      readonly item: Item;
      readonly requiredBaseIds: readonly string[];
      readonly requiredGrounds: readonly GroundDependency[];
      /** The covers the derivation uses (or-cover-intro, cover-glue); set by verifyDerivation. */
      readonly requiredCovers?: readonly CoverDependency[];
      /**
       * The reflections that the derivation introduces by refl-intro, each with the value it has, and the
       * identities that it introduces by equiv-refl; set by verifyDerivation when there are any. They are
       * no grounds of the theorem in Π(Σ): only the gate of RefineBoundary reads them (core.md §2 item 7,
       * CORE-23).
       */
      readonly introducedGrounds?: readonly IntroducedGround[];
    }
  | Refused<{ readonly ok: false; readonly violation: ProofViolation; readonly reason: string }>;

type ActiveAssumption = {
  readonly boundary: string;
  readonly item: Item;
};

function mergeSorted(...lists: readonly (readonly string[])[]): readonly string[] {
  const out = new Set<string>();
  for (const list of lists) {
    for (const s of list) {
      out.add(s);
    }
  }
  return [...out].sort();
}

function mergeGroundDeps<Ground extends IntroducedGround>(
  ...lists: readonly (readonly Ground[])[]
): readonly Ground[] {
  const seen = new Set<string>();
  const out: Ground[] = [];
  for (const list of lists) {
    for (const dep of list) {
      // JSON keeps two dependencies apart whatever characters their names hold (audit-composite-key-collision).
      // Two variables of one name are told apart by their domains.
      const k = JSON.stringify([dep.boundary, dep.polarity, alphaKey(dep.item), dep.over?.domain]);
      if (!seen.has(k)) {
        seen.add(k);
        out.push(dep);
      }
    }
  }
  return out;
}

function isDefinedNonEmptyBoundary(boundaries: BoundarySystem, boundary: string): boolean {
  if (boundary === BOT_BOUNDARY) {
    return false;
  }
  try {
    return boundaries.refines(boundary, boundary);
    // mutation-equivalent next-line BlockStatement `{ return false; }` -> `{}`: an emptied catch block returns undefined, which every caller of isDefinedNonEmptyBoundary reads as false.
  } catch {
    return false;
  }
}

/**
 * The refusal of a cover step whose cell is no boundary of 𝔅(Σ), if any: a cell names a boundary
 * as the items of a derivation do (core.md §3 item 12, audit-undeclared-boundary-references), and
 * the cover check would throw on an undeclared one.
 */
function undeclaredCellRefusal(boundaries: BoundarySystem, cells: readonly string[]): DerivationResult | undefined {
  const cell = cells.find((c) => !isDefinedNonEmptyBoundary(boundaries, c));
  if (cell === undefined) {
    return undefined;
  }
  return refused("G35", { ok: false, violation: "invalid-boundary", reason: `Cover cell "${cell}" must be defined and non-empty.` });
}

/**
 * An eigenvariable or witness variable of `eigenScope` that occurs free inside a reflection
 * sub-item of `item`, if any. A reflection value is read from a frozen stage, where a variable has
 * no record, so it is no value valid for every handle the variable stands for (core.md §1 item 3,
 * §3 item 12). A name the item itself binds is no occurrence of the variable.
 */
function reflectionNamesScopedVar(item: Item, eigenScope: ReadonlyMap<string, string>): string | undefined {
  const visit = (node: Item, bound: ReadonlySet<string>): string | undefined => {
    switch (node.kind) {
      case "refl":
        return [...collectHandles(node.targetItem)].find((h) => !bound.has(h) && eigenScope.has(h));
      case "flip":
        return visit(node.inner, bound);
      case "and":
      case "or":
        return visit(node.left, bound) ?? visit(node.right, bound);
      case "implies":
        return visit(node.antecedent, bound) ?? visit(node.consequent, bound);
      case "forall":
      case "exists": {
        const inner = new Set(bound).add(node.variable);
        return (node.domainConstraint === undefined ? undefined : visit(node.domainConstraint, inner)) ?? visit(node.body, inner);
      }
    }
    // Atoms, ⊥, congruence items and named references hold no reflection.
    return undefined;
  };
  return visit(item, new Set());
}

function isHandleInAssumptions(
  handle: string,
  assumptions: ReadonlyMap<string, ActiveAssumption>,
): boolean {
  for (const assump of assumptions.values()) {
    if (collectHandles(assump.item).has(handle)) {
      return true;
    }
  }
  return false;
}

function verifyRoot(
  engine: InquiryEngine,
  snapshot: EvaluationSnapshot,
  stateHandles: ReadonlySet<string>,
  mode: DeductionMode,
  rootNode: ProofNode,
  /** Receives each reflection of a refl-intro, with its value, and each identity of an equiv-refl. */
  introduced: IntroducedGround[],
): DerivationResult {
  const boundaries = engine.boundaries;

  function verifyNode(
    node: ProofNode,
    assumptions: ReadonlyMap<string, ActiveAssumption>,
    eigenScope: ReadonlyMap<string, string>,
  ): DerivationResult {
    switch (node.kind) {
      case "live-ground": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.boundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Boundary "${node.boundary}" must be a defined non-empty boundary.`,
          });
        }
        // The snapshot values a reflection on a variable as on a handle absent from the reflected
        // stage, a value no instance need share, so no cited ground names one (core.md §1 item 3).
        const reflVar = reflectionNamesScopedVar(node.item, eigenScope);
        if (reflVar !== undefined) {
          return refused("G55", {
            ok: false,
            violation: "inadmissible-term",
            reason: `live-ground cannot cite ${itemKey(node.item)}: a reflection in it names the variable "${reflVar}" in scope.`,
          });
        }
        const live = snapshot.liveGrounds(node.boundary, node.polarity, node.item);
        const entry = live[0];
        if (entry === undefined) {
          return refused("G37", {
            ok: false,
            violation: "ground-not-live",
            reason: `Ground (${node.boundary} ⊩${node.polarity} ${itemKey(node.item)}) is absent or quarantined.`,
          });
        }
        // The slot's authority is required, not the leaves of whichever entry came first, so the
        // theorem does not depend on the order of observations (core.md §3 item 11). A base
        // observation counts only when the proof names it.
        let requiredBaseIds: readonly string[] = [];
        if (node.baseId !== undefined) {
          // mutation-equivalent next-line ConditionalExpression `e.provenance.kind === "base"` -> `true`: only a base provenance carries a baseId; the engine's other provenances have none, which never equals the string node.baseId.
          const named = live.some((e) => e.provenance.kind === "base" && e.provenance.baseId === node.baseId);
          if (!named) {
            return refused("G36", {
              ok: false,
              violation: "ground-not-live",
              reason: `Base observation "${node.baseId}" is not a Live witness of (${node.boundary} ⊩${node.polarity} ${itemKey(node.item)}).`,
            });
          }
          requiredBaseIds = [node.baseId];
        }
        return {
          ok: true,
          boundary: node.boundary,
          polarity: node.polarity,
          item: node.item,
          requiredBaseIds,
          requiredGrounds: [{ boundary: node.boundary, polarity: node.polarity, item: node.item }],
        };
      }

      case "assume": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.boundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Assumption boundary "${node.boundary}" must be defined and non-empty.`,
          });
        }
        const assumed = assumptions.get(node.assumptionId);
        if (assumed === undefined) {
          return refused("G55", {
            ok: false,
            violation: "unknown-assumption",
            reason: `Unknown assumption "${node.assumptionId}".`,
          });
        }
        if (!boundaries.refines(node.boundary, assumed.boundary)) {
          return refused("G41", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Boundary "${node.boundary}" does not refine assumption scope "${assumed.boundary}".`,
          });
        }
        return {
          ok: true,
          boundary: node.boundary,
          polarity: "+",
          item: assumed.item,
          requiredBaseIds: [],
          requiredGrounds: [],
        };
      }

      case "weaken-boundary": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.toBoundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Target boundary "${node.toBoundary}" must be defined and non-empty.`,
          });
        }
        const inner = verifyNode(node.proof, assumptions, eigenScope);
        if (!inner.ok) {
          return inner;
        }
        if (!boundaries.refines(node.toBoundary, inner.boundary)) {
          return refused("G41", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Cannot weaken: "${node.toBoundary}" does not refine "${inner.boundary}".`,
          });
        }
        return {
          ok: true,
          boundary: node.toBoundary,
          polarity: inner.polarity,
          item: inner.item,
          requiredBaseIds: inner.requiredBaseIds,
          requiredGrounds: inner.requiredGrounds,
        };
      }

      case "implies-intro": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.boundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Conditional boundary "${node.boundary}" must be defined and non-empty.`,
          });
        }
        if (assumptions.has(node.assumptionId)) {
          return refused("G55", {
            ok: false,
            violation: "shadowed-assumption",
            reason: `Assumption identifier "${node.assumptionId}" shadows an active outer assumption.`,
          });
        }
        const nextAssumptions = new Map(assumptions);
        nextAssumptions.set(node.assumptionId, {
          boundary: node.boundary,
          item: node.antecedent,
        });
        const bodyRes = verifyNode(node.body, nextAssumptions, eigenScope);
        if (!bodyRes.ok) {
          return bodyRes;
        }
        if (bodyRes.polarity !== "+" || bodyRes.boundary !== node.boundary) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: `implies-intro body must derive (${node.boundary} ⊩+ consequent); got (${bodyRes.boundary} ⊩${bodyRes.polarity}).`,
          });
        }
        return {
          ok: true,
          boundary: node.boundary,
          polarity: "+",
          item: implies(node.antecedent, bodyRes.item),
          requiredBaseIds: bodyRes.requiredBaseIds,
          requiredGrounds: bodyRes.requiredGrounds,
        };
      }

      case "implies-elim": {
        const pRes = verifyNode(node.premise, assumptions, eigenScope);
        if (!pRes.ok) {
          return pRes;
        }
        const cRes = verifyNode(node.conditional, assumptions, eigenScope);
        if (!cRes.ok) {
          return cRes;
        }
        if (pRes.polarity !== "+" || cRes.polarity !== "+" || cRes.item.kind !== "implies") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "implies-elim requires positive premise and positive conditional (A → C).",
          });
        }
        if (alphaKey(pRes.item) !== alphaKey(cRes.item.antecedent)) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: `implies-elim premise "${itemKey(pRes.item)}" does not match antecedent "${itemKey(cRes.item.antecedent)}".`,
          });
        }
        const meetStatus = boundaries.meetStatus(pRes.boundary, cRes.boundary);
        if (meetStatus.kind === "unknown") {
          return refused("G43", {
            ok: false,
            violation: "unknown-meet",
            reason: `The overlap of "${pRes.boundary}" and "${cRes.boundary}" is unknown; declare their meet or their disjointness.`,
          });
        }
        const meetB = meetStatus.kind === "overlap" ? meetStatus.meet : BOT_BOUNDARY;
        if (meetB === BOT_BOUNDARY) {
          return refused("G43", {
            ok: false,
            violation: "disjoint-meet",
            reason: `Disjoint boundaries "${pRes.boundary}" and "${cRes.boundary}" cannot apply Scoped Cut.`,
          });
        }
        return {
          ok: true,
          boundary: meetB,
          polarity: "+",
          item: cRes.item.consequent,
          requiredBaseIds: mergeSorted(pRes.requiredBaseIds, cRes.requiredBaseIds),
          requiredGrounds: mergeGroundDeps(pRes.requiredGrounds, cRes.requiredGrounds),
        };
      }

      case "and-intro": {
        const lRes = verifyNode(node.left, assumptions, eigenScope);
        if (!lRes.ok) {
          return lRes;
        }
        const rRes = verifyNode(node.right, assumptions, eigenScope);
        if (!rRes.ok) {
          return rRes;
        }
        if (lRes.polarity !== "+" || rRes.polarity !== "+") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "and-intro requires positive witnesses on both conjuncts.",
          });
        }
        const meetStatus = boundaries.meetStatus(lRes.boundary, rRes.boundary);
        if (meetStatus.kind === "unknown") {
          return refused("G43", {
            ok: false,
            violation: "unknown-meet",
            reason: `The overlap of "${lRes.boundary}" and "${rRes.boundary}" is unknown; declare their meet or their disjointness.`,
          });
        }
        const meetB = meetStatus.kind === "overlap" ? meetStatus.meet : BOT_BOUNDARY;
        if (meetB === BOT_BOUNDARY) {
          return refused("G43", {
            ok: false,
            violation: "disjoint-meet",
            reason: `Disjoint conjunct boundaries "${lRes.boundary}" and "${rRes.boundary}" have empty meet.`,
          });
        }
        return {
          ok: true,
          boundary: meetB,
          polarity: "+",
          item: and(lRes.item, rRes.item),
          requiredBaseIds: mergeSorted(lRes.requiredBaseIds, rRes.requiredBaseIds),
          requiredGrounds: mergeGroundDeps(lRes.requiredGrounds, rRes.requiredGrounds),
        };
      }

      case "and-elim": {
        const pRes = verifyNode(node.pair, assumptions, eigenScope);
        if (!pRes.ok) {
          return pRes;
        }
        if (pRes.polarity !== "+" || pRes.item.kind !== "and") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "and-elim requires a positive conjunction item (A ∧ C).",
          });
        }
        return {
          ok: true,
          boundary: pRes.boundary,
          polarity: "+",
          item: node.side === "left" ? pRes.item.left : pRes.item.right,
          requiredBaseIds: pRes.requiredBaseIds,
          requiredGrounds: pRes.requiredGrounds,
        };
      }

      case "or-intro": {
        const wRes = verifyNode(node.witness, assumptions, eigenScope);
        if (!wRes.ok) {
          return wRes;
        }
        if (wRes.polarity !== "+") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "or-intro requires a positive witness.",
          });
        }
        return {
          ok: true,
          boundary: wRes.boundary,
          polarity: "+",
          item: node.side === "left" ? or(wRes.item, node.other) : or(node.other, wRes.item),
          requiredBaseIds: wRes.requiredBaseIds,
          requiredGrounds: wRes.requiredGrounds,
        };
      }

      case "or-cover-intro": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.boundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Cover boundary "${node.boundary}" must be defined and non-empty.`,
          });
        }
        const cells = node.cellProofs.map((cp) => cp.cell);
        const cellRefusal = undeclaredCellRefusal(boundaries, cells);
        if (cellRefusal !== undefined) {
          return cellRefusal;
        }
        // mutation-equivalent next-line ConditionalExpression `cells.length === 0` -> `false`: BoundarySystem.isWitnessedCover refuses an empty cell list for every target but ⊥_B, which the boundary check above refuses.
        if (cells.length === 0 || !boundaries.isWitnessedCover(node.boundary, cells)) {
          return refused("G38", {
            ok: false,
            violation: "unwitnessed-cover",
            // mutation-equivalent next-line StringLiteral `", "` -> `""`: the separator only shapes the reason text, which no contract reads.
            reason: `Cells [${cells.join(", ")}] do not form a witnessed exhaustive cover of "${node.boundary}".`,
          });
        }
        const leftK = alphaKey(node.left);
        const rightK = alphaKey(node.right);
        const reqs: (readonly string[])[] = [];
        const groundReqs: (readonly GroundDependency[])[] = [];
        for (const cp of node.cellProofs) {
          const cRes = verifyNode(cp.proof, assumptions, eigenScope);
          if (!cRes.ok) {
            return cRes;
          }
          const ck = alphaKey(cRes.item);
          if (cRes.polarity !== "+" || cRes.boundary !== cp.cell || (ck !== leftK && ck !== rightK)) {
            return refused("G55", {
              ok: false,
              violation: "type-mismatch",
              reason: `Cover cell "${cp.cell}" must witness +(${itemKey(node.left)}) or +(${itemKey(node.right)}) on "${cp.cell}".`,
            });
          }
          reqs.push(cRes.requiredBaseIds);
          groundReqs.push(cRes.requiredGrounds);
        }
        return {
          ok: true,
          boundary: node.boundary,
          polarity: "+",
          item: or(node.left, node.right),
          requiredBaseIds: mergeSorted(...reqs),
          requiredGrounds: mergeGroundDeps(...groundReqs),
        };
      }

      case "or-elim": {
        const dRes = verifyNode(node.disjunction, assumptions, eigenScope);
        if (!dRes.ok) {
          return dRes;
        }
        if (dRes.polarity !== "+" || dRes.item.kind !== "or") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "or-elim requires a positive disjunction (A ∨ C).",
          });
        }
        if (assumptions.has(node.leftAssumpId) || assumptions.has(node.rightAssumpId)) {
          return refused("G55", {
            ok: false,
            violation: "shadowed-assumption",
            reason: "or-elim branch assumption identifier shadows an active outer assumption.",
          });
        }
        const leftAssumptions = new Map(assumptions);
        leftAssumptions.set(node.leftAssumpId, {
          boundary: dRes.boundary,
          item: dRes.item.left,
        });
        const lRes = verifyNode(node.leftBranch, leftAssumptions, eigenScope);
        if (!lRes.ok) {
          return lRes;
        }

        const rightAssumptions = new Map(assumptions);
        rightAssumptions.set(node.rightAssumpId, {
          boundary: dRes.boundary,
          item: dRes.item.right,
        });
        const rRes = verifyNode(node.rightBranch, rightAssumptions, eigenScope);
        if (!rRes.ok) {
          return rRes;
        }

        if (
          lRes.polarity !== "+" ||
          rRes.polarity !== "+" ||
          lRes.boundary !== dRes.boundary ||
          rRes.boundary !== dRes.boundary ||
          alphaKey(lRes.item) !== alphaKey(rRes.item)
        ) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: `or-elim branches must positively derive the same item on "${dRes.boundary}".`,
          });
        }
        return {
          ok: true,
          boundary: dRes.boundary,
          polarity: "+",
          item: lRes.item,
          requiredBaseIds: mergeSorted(
            dRes.requiredBaseIds,
            lRes.requiredBaseIds,
            rRes.requiredBaseIds,
          ),
          requiredGrounds: mergeGroundDeps(
            dRes.requiredGrounds,
            lRes.requiredGrounds,
            rRes.requiredGrounds,
          ),
        };
      }

      case "cover-glue": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.boundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Cover-glue boundary "${node.boundary}" must be defined and non-empty.`,
          });
        }
        const cells = node.cellProofs.map((cp) => cp.cell);
        const cellRefusal = undeclaredCellRefusal(boundaries, cells);
        if (cellRefusal !== undefined) {
          return cellRefusal;
        }
        // mutation-equivalent next-line ConditionalExpression `cells.length === 0` -> `false`: BoundarySystem.isWitnessedCover refuses an empty cell list for every target but ⊥_B, which the boundary check above refuses.
        if (cells.length === 0 || !boundaries.isWitnessedCover(node.boundary, cells)) {
          return refused("G38", {
            ok: false,
            violation: "unwitnessed-cover",
            // mutation-equivalent next-line StringLiteral `", "` -> `""`: the separator only shapes the reason text, which no contract reads.
            reason: `Cells [${cells.join(", ")}] do not form a witnessed exhaustive cover of "${node.boundary}".`,
          });
        }
        const targetK = alphaKey(node.item);
        let agreedPol: Polarity | undefined;
        const reqs: (readonly string[])[] = [];
        const groundReqs: (readonly GroundDependency[])[] = [];
        for (const cp of node.cellProofs) {
          const cRes = verifyNode(cp.proof, assumptions, eigenScope);
          if (!cRes.ok) {
            return cRes;
          }
          if (cRes.boundary !== cp.cell || alphaKey(cRes.item) !== targetK) {
            return refused("G55", {
              ok: false,
              violation: "type-mismatch",
              reason: `cover-glue cell "${cp.cell}" must match item "${itemKey(node.item)}" on "${cp.cell}".`,
            });
          }
          if (agreedPol === undefined) {
            agreedPol = cRes.polarity;
          } else if (cRes.polarity !== agreedPol) {
            return refused("G55", {
              ok: false,
              violation: "type-mismatch",
              reason: `cover-glue cells disagree on polarity for "${itemKey(node.item)}".`,
            });
          }
          reqs.push(cRes.requiredBaseIds);
          groundReqs.push(cRes.requiredGrounds);
        }
        // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: unreachable, since the empty cell list is refused above and the loop's first pass returns or sets agreedPol; the branch only narrows its type.
        // mutation-equivalent next-line ConditionalExpression `agreedPol === undefined` -> `false`: unreachable, since the empty cell list is refused above and the loop's first pass returns or sets agreedPol; the branch only narrows its type.
        if (agreedPol === undefined) {
          // mutation-equivalent next-line ObjectLiteral `{…}` -> `{}`: unreachable, since the loop above returns or sets agreedPol before this branch is tested.
          // mutation-equivalent next-line StringLiteral `"G38"` -> `""`: unreachable, since the loop above returns or sets agreedPol before this branch is tested.
          return refused("G38", {
            // mutation-equivalent next-line BooleanLiteral `false` -> `true`: unreachable, since the loop above returns or sets agreedPol before this branch is tested.
            ok: false,
            // mutation-equivalent next-line StringLiteral `"unwitnessed-cover"` -> `""`: unreachable, since the loop above returns or sets agreedPol before this branch is tested.
            violation: "unwitnessed-cover",
            // mutation-equivalent next-line StringLiteral `"cover-glue requires at least one non-empty cell proof."` -> `""`: unreachable, since the loop above returns or sets agreedPol before this branch is tested.
            reason: "cover-glue requires at least one non-empty cell proof.",
          });
        }
        return {
          ok: true,
          boundary: node.boundary,
          polarity: agreedPol,
          item: node.item,
          requiredBaseIds: mergeSorted(...reqs),
          requiredGrounds: mergeGroundDeps(...groundReqs),
        };
      }

      case "forall-intro": {
        if (
          !isDefinedNonEmptyBoundary(boundaries, node.boundary) ||
          !isDefinedNonEmptyBoundary(boundaries, node.domain)
        ) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `forall-intro requires defined non-empty boundary "${node.boundary}" and domain "${node.domain}".`,
          });
        }
        const hasCons = node.domainConstraint !== undefined;
        const hasAssump = node.constraintAssumpId !== undefined;
        if (hasCons !== hasAssump) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "forall-intro must pair domainConstraint with constraintAssumpId.",
          });
        }
        // mutation-equivalent next-line ConditionalExpression `node.constraintAssumpId !== undefined` -> `true`: assumptions are keyed by the string identifiers of proof nodes, so for a proof of the declared types assumptions.has(undefined) is false.
        if (node.constraintAssumpId !== undefined && assumptions.has(node.constraintAssumpId)) {
          return refused("G55", {
            ok: false,
            violation: "shadowed-assumption",
            reason: `Constraint assumption identifier "${node.constraintAssumpId}" shadows an active outer assumption.`,
          });
        }
        const qItem = forall(node.variable, node.domain, node.templateBody, node.domainConstraint);
        if (
          eigenScope.has(node.eigenvar) ||
          stateHandles.has(node.eigenvar) ||
          isHandleInAssumptions(node.eigenvar, assumptions) ||
          collectAllIdentifiers(qItem).has(node.eigenvar)
        ) {
          return refused("G42", {
            ok: false,
            violation: "eigenvariable-not-fresh",
            reason: `Eigenvariable "${node.eigenvar}" is not fresh with respect to Σ, assumptions, or template.`,
          });
        }
        const nextEigen = new Map(eigenScope);
        nextEigen.set(node.eigenvar, node.domain);
        const nextAssumptions = new Map(assumptions);
        if (node.constraintAssumpId !== undefined) {
          nextAssumptions.set(node.constraintAssumpId, {
            boundary: node.boundary,
            // The pairing check above gives every constraintAssumpId its domainConstraint.
            item: substituteHandle(node.domainConstraint!, node.variable, node.eigenvar),
          });
        }
        const bRes = verifyNode(node.body, nextAssumptions, nextEigen);
        if (!bRes.ok) {
          return bRes;
        }
        const expectedBody = substituteHandle(node.templateBody, node.variable, node.eigenvar);
        if (
          bRes.polarity !== "+" ||
          bRes.boundary !== node.boundary ||
          alphaKey(bRes.item) !== alphaKey(expectedBody)
        ) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: `forall-intro body must derive (${node.boundary} ⊩+ ${itemKey(expectedBody)}).`,
          });
        }
        return {
          ok: true,
          boundary: node.boundary,
          polarity: "+",
          item: qItem,
          requiredBaseIds: bRes.requiredBaseIds,
          requiredGrounds: bRes.requiredGrounds,
        };
      }

      case "forall-elim": {
        const uRes = verifyNode(node.universal, assumptions, eigenScope);
        if (!uRes.ok) {
          return uRes;
        }
        if (uRes.polarity !== "+" || uRes.item.kind !== "forall") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "forall-elim requires a positive universal item ∀(x : D) A(x).",
          });
        }
        if (!isAdmissibleTerm(boundaries, node.term, uRes.item.domain, eigenScope)) {
          return refused("G56", {
            ok: false,
            violation: "inadmissible-term",
            reason: `Term "${node.term}" is neither a scoped eigenvariable nor an admissible handle in "${uRes.item.domain}".`,
          });
        }
        if (uRes.item.domainConstraint !== undefined) {
          if (node.constraintProof === undefined) {
            return refused("G55", {
              ok: false,
              violation: "type-mismatch",
              reason: `forall-elim on constrained universal "${itemKey(uRes.item)}" requires constraintProof.`,
            });
          }
          const expectedCons = substituteHandle(
            uRes.item.domainConstraint,
            uRes.item.variable,
            node.term,
          );
          const cRes = verifyNode(node.constraintProof, assumptions, eigenScope);
          if (!cRes.ok) {
            return cRes;
          }
          if (
            cRes.polarity !== "+" ||
            cRes.boundary !== uRes.boundary ||
            alphaKey(cRes.item) !== alphaKey(expectedCons)
          ) {
            return refused("G55", {
              ok: false,
              violation: "type-mismatch",
              reason: `forall-elim constraintProof must derive (${uRes.boundary} ⊩+ ${itemKey(expectedCons)}).`,
            });
          }
          return {
            ok: true,
            boundary: uRes.boundary,
            polarity: "+",
            item: substituteHandle(uRes.item.body, uRes.item.variable, node.term),
            requiredBaseIds: mergeSorted(uRes.requiredBaseIds, cRes.requiredBaseIds),
            requiredGrounds: mergeGroundDeps(uRes.requiredGrounds, cRes.requiredGrounds),
          };
        }
        if (node.constraintProof !== undefined) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "forall-elim received constraintProof for an unconstrained universal.",
          });
        }
        return {
          ok: true,
          boundary: uRes.boundary,
          polarity: "+",
          item: substituteHandle(uRes.item.body, uRes.item.variable, node.term),
          requiredBaseIds: uRes.requiredBaseIds,
          requiredGrounds: uRes.requiredGrounds,
        };
      }

      case "exists-intro": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.domain)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Existential domain "${node.domain}" must be defined and non-empty.`,
          });
        }
        const hasCons = node.domainConstraint !== undefined;
        const hasProof = node.constraintProof !== undefined;
        if (hasCons !== hasProof) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "exists-intro must pair domainConstraint with constraintProof.",
          });
        }
        if (!isAdmissibleTerm(boundaries, node.witnessTerm, node.domain, eigenScope)) {
          return refused("G56", {
            ok: false,
            violation: "inadmissible-term",
            reason: `Witness term "${node.witnessTerm}" is not admissible in domain "${node.domain}".`,
          });
        }
        const wRes = verifyNode(node.witnessProof, assumptions, eigenScope);
        if (!wRes.ok) {
          return wRes;
        }
        const expected = substituteHandle(node.templateBody, node.variable, node.witnessTerm);
        if (wRes.polarity !== "+" || alphaKey(wRes.item) !== alphaKey(expected)) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: `exists-intro witness proof must derive +(${itemKey(expected)}).`,
          });
        }
        if (node.constraintProof !== undefined) {
          const cRes = verifyNode(node.constraintProof, assumptions, eigenScope);
          if (!cRes.ok) {
            return cRes;
          }
          const expectedCons = substituteHandle(
            // The pairing check above gives every constraintProof its domainConstraint.
            node.domainConstraint!,
            node.variable,
            node.witnessTerm,
          );
          if (
            cRes.polarity !== "+" ||
            cRes.boundary !== wRes.boundary ||
            alphaKey(cRes.item) !== alphaKey(expectedCons)
          ) {
            return refused("G55", {
              ok: false,
              violation: "type-mismatch",
              reason: `exists-intro constraintProof must derive (${wRes.boundary} ⊩+ ${itemKey(expectedCons)}).`,
            });
          }
          return {
            ok: true,
            boundary: wRes.boundary,
            polarity: "+",
            item: exists(node.variable, node.domain, node.templateBody, node.domainConstraint),
            requiredBaseIds: mergeSorted(wRes.requiredBaseIds, cRes.requiredBaseIds),
            requiredGrounds: mergeGroundDeps(wRes.requiredGrounds, cRes.requiredGrounds),
          };
        }
        return {
          ok: true,
          boundary: wRes.boundary,
          polarity: "+",
          item: exists(node.variable, node.domain, node.templateBody),
          requiredBaseIds: wRes.requiredBaseIds,
          requiredGrounds: wRes.requiredGrounds,
        };
      }

      case "exists-elim": {
        const eRes = verifyNode(node.existential, assumptions, eigenScope);
        if (!eRes.ok) {
          return eRes;
        }
        if (eRes.polarity !== "+" || eRes.item.kind !== "exists") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "exists-elim requires a positive existential item ∃(x : D) A(x).",
          });
        }
        if (
          eigenScope.has(node.witnessVar) ||
          stateHandles.has(node.witnessVar) ||
          isHandleInAssumptions(node.witnessVar, assumptions) ||
          collectAllIdentifiers(eRes.item).has(node.witnessVar)
        ) {
          return refused("G42", {
            ok: false,
            violation: "eigenvariable-not-fresh",
            reason: `Existential witness variable "${node.witnessVar}" is not fresh.`,
          });
        }
        if (assumptions.has(node.assumptionId)) {
          return refused("G55", {
            ok: false,
            violation: "shadowed-assumption",
            reason: `Assumption identifier "${node.assumptionId}" shadows an active outer assumption.`,
          });
        }
        if (node.constraintAssumpId !== undefined) {
          if (eRes.item.domainConstraint === undefined) {
            return refused("G55", {
              ok: false,
              violation: "type-mismatch",
              reason: "exists-elim cannot bind constraintAssumpId when existential has no domainConstraint.",
            });
          }
          if (
            assumptions.has(node.constraintAssumpId) ||
            node.constraintAssumpId === node.assumptionId
          ) {
            return refused("G55", {
              ok: false,
              violation: "shadowed-assumption",
              reason: `Constraint assumption identifier "${node.constraintAssumpId}" shadows an active or peer assumption.`,
            });
          }
        }
        const nextEigen = new Map(eigenScope);
        nextEigen.set(node.witnessVar, eRes.item.domain);
        const nextAssumptions = new Map(assumptions);
        nextAssumptions.set(node.assumptionId, {
          boundary: eRes.boundary,
          item: substituteHandle(eRes.item.body, eRes.item.variable, node.witnessVar),
        });
        if (node.constraintAssumpId !== undefined) {
          nextAssumptions.set(node.constraintAssumpId, {
            boundary: eRes.boundary,
            item: substituteHandle(
              // The check above refuses a constraintAssumpId for an existential without a domainConstraint.
              eRes.item.domainConstraint!,
              eRes.item.variable,
              node.witnessVar,
            ),
          });
        }
        const bRes = verifyNode(node.body, nextAssumptions, nextEigen);
        if (!bRes.ok) {
          return bRes;
        }
        if (bRes.polarity !== "+" || bRes.boundary !== eRes.boundary) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: `exists-elim body must derive (${eRes.boundary} ⊩+ E).`,
          });
        }
        if (collectHandles(bRes.item).has(node.witnessVar)) {
          return refused("G42", {
            ok: false,
            violation: "eigenvariable-escape",
            reason: `Existential witness variable "${node.witnessVar}" escapes into conclusion "${itemKey(bRes.item)}".`,
          });
        }
        // γ stands for no handle outside the box, so it escapes into the grounds the derivation
        // requires no more than into E (core.md §3 item 12).
        const escaped = bRes.requiredGrounds.find((dep) => collectHandles(dep.item).has(node.witnessVar));
        if (escaped !== undefined) {
          return refused("G42", {
            ok: false,
            violation: "eigenvariable-escape",
            reason: `Existential witness variable "${node.witnessVar}" escapes into required ground (${escaped.boundary} ⊩${escaped.polarity} ${itemKey(escaped.item)}).`,
          });
        }
        return {
          ok: true,
          boundary: eRes.boundary,
          polarity: "+",
          item: bRes.item,
          requiredBaseIds: mergeSorted(eRes.requiredBaseIds, bRes.requiredBaseIds),
          requiredGrounds: mergeGroundDeps(eRes.requiredGrounds, bRes.requiredGrounds),
        };
      }

      case "flip-intro": {
        const iRes = verifyNode(node.inner, assumptions, eigenScope);
        if (!iRes.ok) {
          return iRes;
        }
        return {
          ok: true,
          boundary: iRes.boundary,
          polarity: iRes.polarity === "+" ? "-" : "+",
          item: flip(iRes.item),
          requiredBaseIds: iRes.requiredBaseIds,
          requiredGrounds: iRes.requiredGrounds,
        };
      }

      case "flip-elim": {
        const iRes = verifyNode(node.inner, assumptions, eigenScope);
        if (!iRes.ok) {
          return iRes;
        }
        if (iRes.item.kind !== "flip") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "flip-elim requires an item of form ~A.",
          });
        }
        return {
          ok: true,
          boundary: iRes.boundary,
          polarity: iRes.polarity === "+" ? "-" : "+",
          item: iRes.item.inner,
          requiredBaseIds: iRes.requiredBaseIds,
          requiredGrounds: iRes.requiredGrounds,
        };
      }

      case "equiv-refl": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.boundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Reflexivity boundary "${node.boundary}" must be defined and non-empty.`,
          });
        }
        if (!isAdmissibleTerm(boundaries, node.term, node.boundary, eigenScope)) {
          return refused("G56", {
            ok: false,
            violation: "inadmissible-term",
            reason: `Term "${node.term}" is not admissible in "${node.boundary}".`,
          });
        }
        const identity = { boundary: node.boundary, polarity: "+", item: equiv(node.boundary, node.term, node.term) } as const;
        const domain = eigenScope.get(node.term);
        introduced.push(domain === undefined ? identity : { ...identity, over: { variable: node.term, domain } });
        return {
          ok: true,
          ...identity,
          requiredBaseIds: [],
          requiredGrounds: [],
        };
      }

      case "equiv-subst": {
        const eqRes = verifyNode(node.equivProof, assumptions, eigenScope);
        if (!eqRes.ok) {
          return eqRes;
        }
        const tRes = verifyNode(node.targetProof, assumptions, eigenScope);
        if (!tRes.ok) {
          return tRes;
        }
        if (eqRes.polarity !== "+" || eqRes.item.kind !== "equiv" || tRes.item.kind !== "atom") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "equiv-subst requires positive (t1 ≈_B t2) and an atomic relational item.",
          });
        }
        const meetStatus = boundaries.meetStatus(eqRes.boundary, tRes.boundary);
        if (meetStatus.kind === "unknown") {
          return refused("G43", {
            ok: false,
            violation: "unknown-meet",
            reason: `The overlap of "${eqRes.boundary}" and "${tRes.boundary}" is unknown; declare their meet or their disjointness.`,
          });
        }
        const meetB = meetStatus.kind === "overlap" ? meetStatus.meet : BOT_BOUNDARY;
        if (meetB === BOT_BOUNDARY) {
          return refused("G43", {
            ok: false,
            violation: "disjoint-meet",
            reason: `Disjoint boundaries "${eqRes.boundary}" and "${tRes.boundary}" cannot substitute equivalence.`,
          });
        }
        if (
          !boundaries.refines(eqRes.boundary, eqRes.item.boundary) ||
          !boundaries.hasNativeRelation(eqRes.item.boundary, tRes.item.relation)
        ) {
          return refused("G47", {
            ok: false,
            violation: "non-native-relation",
            reason: `Relation "${tRes.item.relation}" is not native to congruence boundary "${eqRes.item.boundary}".`,
          });
        }
        const fromHandle = node.direction === "left-to-right" ? eqRes.item.left : eqRes.item.right;
        const toHandle = node.direction === "left-to-right" ? eqRes.item.right : eqRes.item.left;
        // Congruence rewrites one occurrence at a time, to a handle of a domain of 𝔅(Σ) or to an
        // eigenvariable in scope, which stands for a handle of its domain (core.md §2 item 6, §3
        // item 12, §5 item 14).
        if (
          !eigenScope.has(toHandle) &&
          !boundaries.nonEmptyBoundaries().some((b) => boundaries.getHandle(b, toHandle) !== undefined)
        ) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: `equiv-subst rewrites to "${toHandle}", which is neither a variable in scope nor the handle of a declared boundary.`,
          });
        }
        const occurrences = tRes.item.roles.flatMap((r, i) => (r.handle === fromHandle ? [i] : []));
        const position = node.position ?? (occurrences.length === 1 ? occurrences[0] : undefined);
        if (!occurrences.some((i) => i === position)) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason:
              // mutation-equivalent next-line ConditionalExpression `occurrences.length === 0` -> `false`: the test only picks the reason text, both branches report type-mismatch, and no contract reads reason.
              // mutation-equivalent next-line ConditionalExpression `occurrences.length === 0` -> `true`: the test only picks the reason text, both branches report type-mismatch, and no contract reads reason.
              // mutation-equivalent next-line EqualityOperator `occurrences.length === 0` -> `occurrences.length !== 0`: the test only picks the reason text, both branches report type-mismatch, and no contract reads reason.
              occurrences.length === 0
                ? `equiv-subst finds no occurrence of "${fromHandle}" to rewrite.`
                // mutation-equivalent next-line StringLiteral `", "` -> `""`: the separator only shapes the reason text, which no contract reads.
                : `equiv-subst rewrites one occurrence at a time; "${fromHandle}" occurs at positions [${occurrences.join(", ")}], so name one with position.`,
          });
        }
        const rewritten: Item = {
          kind: "atom",
          relation: tRes.item.relation,
          roles: tRes.item.roles.map((r, i) => (i === position ? { role: r.role, handle: toHandle } : r)),
        };
        return {
          ok: true,
          boundary: meetB,
          polarity: tRes.polarity,
          item: rewritten,
          requiredBaseIds: mergeSorted(eqRes.requiredBaseIds, tRes.requiredBaseIds),
          requiredGrounds: mergeGroundDeps(eqRes.requiredGrounds, tRes.requiredGrounds),
        };
      }

      case "refl-intro": {
        if (!isDefinedNonEmptyBoundary(boundaries, node.boundary)) {
          return refused("G35", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Reflection boundary "${node.boundary}" must be defined and non-empty.`,
          });
        }
        // mutation-equivalent next-line ConditionalExpression `node.reflItem.kind !== "refl"` -> `false`: only a reflection item carries targetStage, so any other item of the declared types fails the second disjunct with the same violation.
        if (node.reflItem.kind !== "refl" || node.reflItem.targetStage === undefined) {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "refl-intro requires a stage-indexed reflection item Refl_k@Σ_t(J).",
          });
        }
        const {
          reflectedLevel,
          targetBoundary,
          targetPolarity,
          targetItem,
          targetStage,
          targetStatus,
        } = node.reflItem;
        if (!Number.isInteger(targetStage) || targetStage < 0 || targetStage >= engine.stage) {
          return refused("G44a", {
            ok: false,
            violation: "stratification-violation",
            reason: `Cross-stage reflection target stage ${targetStage} must satisfy 0 <= t < current stage ${engine.stage}.`,
          });
        }
        // A level outside ℕ, of this reflection or of one within it, makes the comparison below false.
        if (!reflectionLevelsAreNatural(node.reflItem)) {
          return refused("G44a", {
            ok: false,
            violation: "stratification-violation",
            reason: `Reflection ${itemKey(node.reflItem)} holds a level outside the natural numbers.`,
          });
        }
        const requiredLevel = computeItemLevel(targetItem);
        if (reflectedLevel < requiredLevel) {
          return refused("G44a", {
            ok: false,
            violation: "stratification-violation",
            reason: `Reflection level ${reflectedLevel} cannot reflect item requiring level ${requiredLevel}.`,
          });
        }
        if (!engine.isReflectionWellScopedAtStage(targetStage, targetBoundary, targetItem)) {
          return refused("G44a", {
            ok: false,
            violation: "invalid-boundary",
            reason: `Reflected target boundary "${targetBoundary}" or inner boundary reference was not defined and non-empty at stage Σ_${targetStage}.`,
          });
        }
        const reflVar = reflectionNamesScopedVar(node.reflItem, eigenScope);
        if (reflVar !== undefined) {
          return refused("G44a", {
            ok: false,
            violation: "inadmissible-term",
            reason: `refl-intro cannot evaluate ${itemKey(node.reflItem)}: it names the variable "${reflVar}" in scope, which has no value valid for every handle it stands for.`,
          });
        }
        const priorSnap = engine.evaluateAtStage(targetStage, [targetItem]);
        if (
          targetStatus === undefined &&
          priorSnap.authorityOf(targetBoundary, targetPolarity, targetItem) === "Undetermined"
        ) {
          return refused("G44a", {
            ok: false,
            violation: "ground-not-live",
            reason: `The authority of (${targetBoundary} ⊩${targetPolarity} ${itemKey(targetItem)}) at stage Σ_${targetStage} is Undetermined, so the reflection has no value.`,
          });
        }
        const holds =
          targetStatus !== undefined
            ? priorSnap.localStatus(targetBoundary, targetItem) === targetStatus
            : priorSnap.isLive(targetBoundary, targetPolarity, targetItem);
        const polarity = holds ? "+" : "-";
        introduced.push({ boundary: node.boundary, polarity, item: node.reflItem });
        return {
          ok: true,
          boundary: node.boundary,
          polarity,
          item: node.reflItem,
          requiredBaseIds: [],
          requiredGrounds: [],
        };
      }

      case "ex-falso-bottom": {
        if (mode !== "UL-Intuitionistic") {
          return refused("G34", {
            ok: false,
            violation: "ex-falso-disallowed",
            reason: `Rule ex-falso-bottom (⊥ → C) is disallowed in mode "${mode}" (requires "UL-Intuitionistic").`,
          });
        }
        const bRes = verifyNode(node.bottomProof, assumptions, eigenScope);
        if (!bRes.ok) {
          return bRes;
        }
        if (bRes.polarity !== "+" || bRes.item.kind !== "bottom") {
          return refused("G55", {
            ok: false,
            violation: "type-mismatch",
            reason: "ex-falso-bottom requires a positive derivation of ⊥.",
          });
        }
        return {
          ok: true,
          boundary: bRes.boundary,
          polarity: "+",
          item: node.target,
          requiredBaseIds: bRes.requiredBaseIds,
          requiredGrounds: bRes.requiredGrounds,
        };
      }
    }
  }

  return verifyNode(rootNode, new Map<string, ActiveAssumption>(), new Map<string, string>());
}

function collectLiveGroundItems(node: ProofNode): readonly Item[] {
  const out: Item[] = [];
  const visit = (n: ProofNode): void => {
    switch (n.kind) {
      case "live-ground":
        out.push(n.item);
        return;
      // mutation-equivalent next-line StringLiteral `"assume"` -> `""`: assume has no premises, and a kind that no case matches visits nothing, as this case does.
      case "assume":
      // mutation-equivalent next-line StringLiteral `"equiv-refl"` -> `""`: equiv-refl has no premises, and a kind that no case matches visits nothing, as this case does.
      case "equiv-refl":
      // mutation-equivalent next-line StringLiteral `"refl-intro"` -> `""`: refl-intro has no premises, and a kind that no case matches visits nothing, as this case does.
      case "refl-intro":
        return;
      case "weaken-boundary":
        visit(n.proof);
        return;
      case "implies-intro":
      case "forall-intro":
      case "flip-intro":
      case "flip-elim":
        visit(n.kind === "implies-intro" || n.kind === "forall-intro" ? n.body : n.inner);
        return;
      case "implies-elim":
        visit(n.premise);
        visit(n.conditional);
        return;
      case "and-intro":
        visit(n.left);
        visit(n.right);
        return;
      case "and-elim":
        visit(n.pair);
        return;
      case "or-intro":
        visit(n.witness);
        return;
      case "or-cover-intro":
      case "cover-glue":
        for (const cp of n.cellProofs) {
          visit(cp.proof);
        }
        return;
      case "or-elim":
        visit(n.disjunction);
        visit(n.leftBranch);
        visit(n.rightBranch);
        return;
      case "forall-elim":
        visit(n.universal);
        if (n.constraintProof !== undefined) {
          visit(n.constraintProof);
        }
        return;
      case "exists-intro":
        visit(n.witnessProof);
        if (n.constraintProof !== undefined) {
          visit(n.constraintProof);
        }
        return;
      case "exists-elim":
        visit(n.existential);
        visit(n.body);
        return;
      case "equiv-subst":
        visit(n.equivProof);
        visit(n.targetProof);
        return;
      case "ex-falso-bottom":
        visit(n.bottomProof);
        return;
    }
  };
  visit(node);
  return out;
}

/**
 * Verify a natural-deduction proof tree against `engine`'s current evaluation state Σ
 * under the specified deductive tier (`UL-Core`, `UL-Minimal`, or `UL-Intuitionistic`).
 */
export function verifyDerivation(
  engine: InquiryEngine,
  proof: ProofNode,
  // mutation-equivalent next-line StringLiteral `"UL-Core"` -> `""`: any mode other than UL-Minimal and UL-Intuitionistic is checked as UL-Core, so only the mode a reason quotes changes.
  mode: DeductionMode = "UL-Core",
): DerivationResult {
  return verifySnapshot(engine, snapshotProof(proof), mode);
}

/** verifyDerivation on the verifier's own copy of the proof, made by snapshotProof. */
function verifySnapshot(engine: InquiryEngine, proof: ProofNode, mode: DeductionMode): DerivationResult {
  // A derivation names only boundaries of 𝔅(Σ) (core.md §3 item 12), refused before the evaluation
  // below, which would throw on a cited item that names another (audit-undeclared-boundary-references).
  const undeclared = engine.undeclaredBoundary(introducedItems(proof));
  if (undeclared !== undefined) {
    return refused("G35", {
      ok: false,
      violation: "invalid-boundary",
      reason: `The derivation names the boundary "${undeclared.boundary}" in ${itemKey(undeclared.item)}, which 𝔅(Σ) does not declare.`,
    });
  }
  const snapshot = engine.evaluate(collectLiveGroundItems(proof));
  if (mode === "UL-Minimal" || mode === "UL-Intuitionistic") {
    if (!engine.monotoneOnly || !snapshot.isCollisionFree()) {
      return refused("G44d", {
        ok: false,
        violation: "mode-precondition",
        reason: `Mode "${mode}" requires monotoneOnly Σ and No-Gluts (zero collisions).`,
      });
    }
  }
  const stateHandles = engine.mentionedHandles();
  const introduced: IntroducedGround[] = [];
  const res = verifyRoot(engine, snapshot, stateHandles, mode, proof, introduced);
  if (!res.ok) {
    return res;
  }
  const introducedGrounds = mergeGroundDeps(introduced);
  return { ...res, requiredCovers: coversUsed(proof), ...(introducedGrounds.length > 0 ? { introducedGrounds } : {}) };
}

const PROOF_KINDS = new Set<string>([
  // mutation-equivalent next-line StringLiteral `"live-ground"` -> `""`: a live-ground step has no premises, so proofNodes finds no cover or ex-falso step beneath one, whether or not it descends into it.
  // mutation-equivalent next-line StringLiteral `"assume"` -> `""`: an assume step has no premises, so proofNodes finds no cover or ex-falso step beneath one, whether or not it descends into it.
  "live-ground", "assume", "weaken-boundary", "implies-intro", "implies-elim", "and-intro", "and-elim",
  "or-intro", "or-cover-intro", "or-elim", "cover-glue", "forall-intro", "forall-elim", "exists-intro",
  // mutation-equivalent next-line StringLiteral `"equiv-refl"` -> `""`: an equiv-refl step has no premises, so proofNodes finds no cover or ex-falso step beneath one, whether or not it descends into it.
  // mutation-equivalent next-line StringLiteral `"refl-intro"` -> `""`: a refl-intro step has no premises, so proofNodes finds no cover or ex-falso step beneath one, whether or not it descends into it.
  "exists-elim", "flip-intro", "flip-elim", "equiv-refl", "equiv-subst", "refl-intro", "ex-falso-bottom",
]);

/** Every proof node of `proof`, depth first. */
function proofNodes(proof: ProofNode): ProofNode[] {
  // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: a seeded string has no kind, so neither coversUsed nor the ex-falso check of admission matches it.
  const out: ProofNode[] = [];
  const visit = (node: ProofNode): void => {
    out.push(node);
    for (const value of Object.values(node)) {
      if (Array.isArray(value)) {
        for (const el of value) {
          // mutation-equivalent next-line LogicalOperator `el !== null && typeof el === "object"` -> `el !== null || typeof el === "object"`: cellProofs, the only array field of a proof node, holds objects with a proof, so a weaker test matches the same elements.
          // mutation-equivalent next-line LogicalOperator `el !== null && typeof el === "object" && "proof" in el` -> `el !== null && typeof el === "object" || "proof" in el`: cellProofs, the only array field of a proof node, holds objects with a proof, so a weaker test matches the same elements.
          // mutation-equivalent next-line ConditionalExpression `el !== null && typeof el === "object" && "proof" in el` -> `true`: proofNodes walks only accepted proofs, whose cover rules read cp.cell and checked cp.proof of every element, so each element is an object with a proof.
          // mutation-equivalent next-line ConditionalExpression `el !== null && typeof el === "object"` -> `true`: proofNodes walks only accepted proofs, whose cover rules read cp.cell and checked cp.proof of every element, so each element is an object with a proof.
          // mutation-equivalent next-line ConditionalExpression `el !== null` -> `true`: proofNodes walks only accepted proofs, whose cover rules read cp.cell and checked cp.proof of every element, so each element is an object with a proof.
          // mutation-equivalent next-line ConditionalExpression `typeof el === "object"` -> `true`: proofNodes walks only accepted proofs, whose cover rules read cp.cell and checked cp.proof of every element, so each element is an object with a proof.
          if (el !== null && typeof el === "object" && "proof" in el) {
            visit((el as { readonly proof: ProofNode }).proof);
          }
        }
        // mutation-equivalent next-line ConditionalExpression `value !== null` -> `true`: no field of a proof of the declared types is null, so typeof alone excludes the same values; only a null field outside those types, such as a JSON null position, could tell them apart.
      } else if (value !== null && typeof value === "object" && PROOF_KINDS.has((value as { kind?: unknown }).kind as string)) {
        visit(value as ProofNode);
      }
    }
  };
  visit(proof);
  return out;
}

/**
 * The items a derivation takes as given rather than derives: a cited ground, the antecedent of
 * `→I`, the side `∨I` adds, both sides of a cover disjunction, the domain constraint of `∀I` and the
 * target of ex falso. Every other item of a derivation is one of these, a part or an instance of a
 * premise's item, or matched against one: the template of `∀I` and `∃I`, the domain constraint of
 * `∃I` and the item of `cover-glue` against what their premises derive. The boundaries a rule names
 * outside its items, a quantifier's domain, a congruence's boundary in `equiv-refl` and a reflection's
 * in `refl-intro`, are checked by the rule itself.
 */
function introducedItems(proof: ProofNode): readonly Item[] {
  const out: Item[] = [];
  for (const node of proofNodes(proof)) {
    switch (node.kind) {
      case "live-ground":
        out.push(node.item);
        break;
      case "implies-intro":
        out.push(node.antecedent);
        break;
      case "or-intro":
        out.push(node.other);
        break;
      case "or-cover-intro":
        out.push(node.left, node.right);
        break;
      case "forall-intro":
        if (node.domainConstraint !== undefined) {
          out.push(node.domainConstraint);
        }
        break;
      case "ex-falso-bottom":
        out.push(node.target);
        break;
    }
  }
  return out;
}

/** The covers a derivation uses, each once. */
function coversUsed(proof: ProofNode): readonly CoverDependency[] {
  const seen = new Map<string, CoverDependency>();
  for (const node of proofNodes(proof)) {
    if (node.kind === "or-cover-intro" || node.kind === "cover-glue") {
      const cells = [...new Set(node.cellProofs.map((cp) => cp.cell))].sort();
      seen.set(JSON.stringify([node.boundary, ...cells]), { boundary: node.boundary, cells });
    }
  }
  return [...seen.values()];
}

/**
 * Verify `proof` and, if valid, admit the derived judgment back into `engine` as a
 * named theorem anchored to its underlying base leaves (`requiredBaseIds`).
 */
export function admitVerifiedDerivation(
  engine: InquiryEngine,
  proof: ProofNode,
  theoremId: string,
  // mutation-equivalent next-line StringLiteral `"UL-Core"` -> `""`: any mode other than UL-Minimal and UL-Intuitionistic is checked as UL-Core, so only the mode a reason quotes changes.
  mode: DeductionMode = "UL-Core",
): DerivationResult {
  // The verifier's own copy of the proof, read once: the proof verified is the proof whose rules
  // admission inspects, so a node cannot show ex falso to the check and hide it from this one.
  const derivation = snapshotProof(proof);
  const res = verifySnapshot(engine, derivation, mode);
  if (!res.ok) {
    return res;
  }
  // Ex falso lies outside UL-Core (core.md §3 item 10): a UL-Intuitionistic result that uses it is
  // verified but not admitted into Σ, whose later growth could break No-Gluts.
  if (proofNodes(derivation).some((node) => node.kind === "ex-falso-bottom")) {
    return refused("G34", {
      ok: false,
      violation: "mode-only-rule",
      reason: "The derivation uses ex-falso-bottom, which lies outside UL-Core; it is verified but not admitted into Σ.",
    });
  }
  // A result whose item or required grounds name a handle outside every domain, such as an
  // eigenvariable, is verified but not admitted (core.md §3 item 12).
  const foreign = engine.handleOutsideEveryDomain(res.item, res.requiredGrounds);
  if (foreign !== undefined) {
    return refused("G32", {
      ok: false,
      violation: "inadmissible-term",
      reason: `The derivation names "${foreign.handle}" in ${itemKey(foreign.item)}, a handle in no domain of 𝔅(Σ); it is verified but not admitted into Σ.`,
    });
  }
  // Whatever recording a theorem refuses, such as B ⊩⁺ ⊥ from an observed +(A → ⊥) under
  // UL-Minimal or an identifier already used, is verified but not admitted (core.md §3 item 12).
  // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: verifyDerivation sets requiredCovers on every accepted result, so the fallback is never used.
  const covers = res.requiredCovers ?? [];
  const introduced = res.introducedGrounds ?? [];
  const refusal = engine.theoremRefusal(res.boundary, res.polarity, res.item, theoremId, res.requiredGrounds, covers, introduced);
  if (refusal !== undefined) {
    return refused("G57", {
      ok: false,
      violation: "unrecordable-theorem",
      reason: `${refusal} The derivation is verified but not admitted into Σ.`,
    });
  }
  engine.recordTheorem(
    res.boundary,
    res.polarity,
    res.item,
    theoremId,
    res.requiredBaseIds,
    res.requiredGrounds,
    covers,
    introduced,
  );
  return res;
}
