/**
 * Syntax, role-indexed atomic grammar (G3), and Curry Paradox firewall
 * (Stratified Reflection + Strict Positivity) for UL-Core.
 *
 * Implements spec/core.md §1 items 1-3.
 */

import { guardError, refused, type Refused } from "./guards.ts";

export type RoleArg = {
  readonly role: string;
  readonly handle: string;
};

export type Polarity = "+" | "-";

export type ReflectionStatus = "Open" | "Grounded" | "Excluded" | "Collision";

export type Item =
  | { readonly kind: "atom"; readonly relation: string; readonly roles: readonly RoleArg[] }
  | { readonly kind: "bottom" }
  | { readonly kind: "equiv"; readonly boundary: string; readonly left: string; readonly right: string }
  | { readonly kind: "flip"; readonly inner: Item }
  | { readonly kind: "and"; readonly left: Item; readonly right: Item }
  | { readonly kind: "or"; readonly left: Item; readonly right: Item }
  | { readonly kind: "implies"; readonly antecedent: Item; readonly consequent: Item }
  | {
      readonly kind: "forall";
      readonly variable: string;
      readonly domain: string;
      readonly body: Item;
      readonly domainConstraint?: Item;
    }
  | {
      readonly kind: "exists";
      readonly variable: string;
      readonly domain: string;
      readonly body: Item;
      readonly domainConstraint?: Item;
    }
  | {
      readonly kind: "refl";
      readonly reflectedLevel: number;
      readonly targetBoundary: string;
      readonly targetPolarity: Polarity;
      readonly targetItem: Item;
      readonly targetStage?: number;
      readonly targetStatus?: ReflectionStatus;
    }
  | { readonly kind: "ref"; readonly name: string };

export type RecursiveDef = {
  readonly name: string;
  readonly level: number;
  readonly body: Item;
};

export type PositivityViolation =
  | "left-of-implies"
  | "polarity-flip"
  | "boundary-promotion"
  | "stratification-violation";

export type WellFormedResult =
  | { readonly ok: true; readonly minLevel: number }
  | Refused<{ readonly ok: false; readonly violation: PositivityViolation; readonly reason: string }>;

/** Role-indexed relational claim R(r1: t1, ..., rn: tn). */
export function atom(relation: string, roles: readonly RoleArg[] = []): Item {
  return { kind: "atom", relation, roles };
}

/** Unsatisfiable item bottom (never witnessed on non-empty boundaries). */
export function bottom(): Item {
  return { kind: "bottom" };
}

/** Boundary-scoped congruence t1 ≈_B t2. */
export function equiv(boundary: string, left: string, right: string): Item {
  return { kind: "equiv", boundary, left, right };
}

/** Strong polarity flip ~A (Sanskrit paryudasa). */
export function flip(inner: Item): Item {
  return { kind: "flip", inner };
}

/** Dual-polarity conjunction A ∧ C. */
export function and(left: Item, right: Item): Item {
  return { kind: "and", left, right };
}

/** Cover-witnessed disjunction A ∨ C. */
export function or(left: Item, right: Item): Item {
  return { kind: "or", left, right };
}

/** Scoped conditional A → C. */
export function implies(antecedent: Item, consequent: Item): Item {
  return { kind: "implies", antecedent, consequent };
}

/** Structural impossibility shorthand: ¬_⊥ A := A → ⊥. */
export function structImposs(inner: Item): Item {
  return implies(inner, bottom());
}

/** Boundary-scoped universal quantifier ∀(x : D) A(x), with optional constraint [δ]. */
export function forall(
  variable: string,
  domain: string,
  body: Item,
  domainConstraint?: Item,
): Item {
  return domainConstraint !== undefined
    ? { kind: "forall", variable, domain, body, domainConstraint }
    : { kind: "forall", variable, domain, body };
}

/** Boundary-scoped existential quantifier ∃(x : D) A(x), with optional constraint [δ]. */
export function exists(
  variable: string,
  domain: string,
  body: Item,
  domainConstraint?: Item,
): Item {
  return domainConstraint !== undefined
    ? { kind: "exists", variable, domain, body, domainConstraint }
    : { kind: "exists", variable, domain, body };
}

/** Stratified reflection Refl_k(B ⊩± A) (optionally stage-indexed at Σ_t) on a judgment of level k < n. */
export function refl(
  reflectedLevel: number,
  targetBoundary: string,
  targetPolarity: Polarity,
  targetItem: Item,
  targetStage?: number,
): Item {
  return targetStage !== undefined
    ? {
        kind: "refl",
        reflectedLevel,
        targetBoundary,
        targetPolarity,
        targetItem,
        targetStage,
      }
    : { kind: "refl", reflectedLevel, targetBoundary, targetPolarity, targetItem };
}

/** Cross-stage status reflection Refl_k@Σ_t(B : A == status) for stage t < currentStage. */
export function reflStatus(
  reflectedLevel: number,
  targetStage: number,
  targetBoundary: string,
  targetItem: Item,
  targetStatus: ReflectionStatus,
): Item {
  return {
    kind: "refl",
    reflectedLevel,
    targetBoundary,
    targetPolarity: "+",
    targetItem,
    targetStage,
    targetStatus,
  };
}

/** Named reference inside recursive definitions. */
export function ref(name: string): Item {
  return { kind: "ref", name };
}

/**
 * The end of a switch over the kinds of an item: refuses an item of a kind the grammar does not have
 * (core.md §1 items 2 and 3), such as one read from JSON with a misspelt kind. Its parameter is
 * `never`, so a switch that gives a kind no case fails to compile here. The message shows a string
 * as JSON and any other value by its type alone, so that no code of the caller's runs to show it.
 */
function refuseUnknownKind(kind: never): never {
  const given: unknown = kind;
  const shown = typeof given === "string" ? JSON.stringify(given) : typeof given;
  throw guardError("G74", `An item of unknown kind ${shown}: the kind of an item is one of atom, bottom, equiv, flip, and, or, implies, forall, exists, refl, ref (core.md §1 items 2 and 3).`);
}

/**
 * The kernel's own copy of a caller's item: every node and role list copied and frozen, each field
 * of each node read once, and an optional field left out when it reads as undefined. A transition
 * takes each item through it at entry and reads only the copy after, so what its guards check is
 * what it records, however the caller's object answers a second read, and no caller keeps a
 * reference into Σ. A list is copied by Array.from, never by a method the caller's array may carry
 * as its own, so each element is copied by the kernel, whatever that method would return; the
 * entries that take a caller's list of items copy it the same way. An item of unknown kind, at any
 * depth, has no copy and is refused (G74): a domain constraint left out for it would read as none,
 * and the quantifier would claim more than the caller did.
 */
export function snapshotItem(item: Item): Item {
  const kind = item.kind;
  switch (kind) {
    case "atom": {
      const { relation, roles } = item;
      return Object.freeze({
        kind: "atom",
        relation,
        roles: Object.freeze(Array.from(roles, ({ role, handle }) => Object.freeze({ role, handle }))),
      });
    }
    case "bottom":
      return Object.freeze({ kind: "bottom" });
    case "equiv": {
      const { boundary, left, right } = item;
      return Object.freeze({ kind: "equiv", boundary, left, right });
    }
    case "flip":
      return Object.freeze({ kind: "flip", inner: snapshotItem(item.inner) });
    case "and": {
      const { left, right } = item;
      return Object.freeze({ kind: "and", left: snapshotItem(left), right: snapshotItem(right) });
    }
    case "or": {
      const { left, right } = item;
      return Object.freeze({ kind: "or", left: snapshotItem(left), right: snapshotItem(right) });
    }
    case "implies": {
      const { antecedent, consequent } = item;
      return Object.freeze({
        kind: "implies",
        antecedent: snapshotItem(antecedent),
        consequent: snapshotItem(consequent),
      });
    }
    case "forall": {
      const { variable, domain, body, domainConstraint } = item;
      return Object.freeze({
        kind: "forall",
        variable,
        domain,
        body: snapshotItem(body),
        ...(domainConstraint === undefined ? {} : { domainConstraint: snapshotItem(domainConstraint) }),
      });
    }
    case "exists": {
      const { variable, domain, body, domainConstraint } = item;
      return Object.freeze({
        kind: "exists",
        variable,
        domain,
        body: snapshotItem(body),
        ...(domainConstraint === undefined ? {} : { domainConstraint: snapshotItem(domainConstraint) }),
      });
    }
    case "refl": {
      const { reflectedLevel, targetBoundary, targetPolarity, targetItem, targetStage, targetStatus } = item;
      return Object.freeze({
        kind: "refl",
        reflectedLevel,
        targetBoundary,
        targetPolarity,
        targetItem: snapshotItem(targetItem),
        ...(targetStage === undefined ? {} : { targetStage }),
        ...(targetStatus === undefined ? {} : { targetStatus }),
      });
    }
    case "ref":
      return Object.freeze({ kind: "ref", name: item.name });
    default:
      return refuseUnknownKind(kind);
  }
}

/**
 * The characters a key uses to end a name or to open one of its forms: whitespace, the quote, and
 * `( ) [ ] , : @ ~ ∀ ∃ ≈ ⊓ ⊩ ∧ ∨ →` (audit-item-key-injectivity).
 */
const KEY_PUNCTUATION = /[\s"()\[\],:@~∀∃≈⊓⊩∧∨→]/;

/**
 * A name as itemKey and collectRelations write it: as it is, or as a JSON string literal when it
 * is empty or holds a character of KEY_PUNCTUATION. A name written as it is then holds no
 * character that ends a name in a key, and does not start with a quote; a quoted one ends at its
 * first unescaped quote. So every name in a key reads back as itself, and a key reads back as one
 * item. Names of ordinary letters, digits and symbols such as `_`, `-` and `⊤` are written as
 * they are, so their keys are those itemKey always gave.
 */
export function nameKey(name: string): string {
  return name === "" || KEY_PUNCTUATION.test(name) ? JSON.stringify(name) : name;
}

/**
 * The key that shows an item: deterministic, one per item up to the order of an atom's roles, and
 * what messages, history and reports quote; see nameKey for names. It writes the names of bound
 * variables, so two items that differ only in them have different keys: alphaKey, not itemKey,
 * decides whether two items are the same.
 */
export function itemKey(item: Item): string {
  switch (item.kind) {
    case "atom": {
      // Roles in code-unit order, role first and handle second, so the key follows neither the
      // order the roles come in nor the locale (audit-item-key-role-order). Array.prototype.sort
      // with no comparator orders strings by their UTF-16 code units and ties only equal strings.
      const roles = [...new Set(item.roles.map((r) => r.role))].sort();
      const rendered = roles
        .flatMap((role) =>
          item.roles
            .filter((r) => r.role === role)
            .map((r) => r.handle)
            .sort()
            .map((handle) => `${nameKey(role)}:${nameKey(handle)}`),
        )
        .join(",");
      return `${nameKey(item.relation)}(${rendered})`;
    }
    case "bottom":
      return "⊥";
    case "equiv":
      return `(${nameKey(item.left)} ≈_${nameKey(item.boundary)} ${nameKey(item.right)})`;
    case "flip":
      return `~(${itemKey(item.inner)})`;
    case "and":
      return `(${itemKey(item.left)} ∧ ${itemKey(item.right)})`;
    case "or":
      return `(${itemKey(item.left)} ∨ ${itemKey(item.right)})`;
    case "implies":
      return `(${itemKey(item.antecedent)} → ${itemKey(item.consequent)})`;
    case "forall": {
      const dom = item.domainConstraint !== undefined
        ? `${nameKey(item.domain)} ⊓ [${itemKey(item.domainConstraint)}]`
        : nameKey(item.domain);
      return `∀(${nameKey(item.variable)}:${dom}).${itemKey(item.body)}`;
    }
    case "exists": {
      const dom = item.domainConstraint !== undefined
        ? `${nameKey(item.domain)} ⊓ [${itemKey(item.domainConstraint)}]`
        : nameKey(item.domain);
      return `∃(${nameKey(item.variable)}:${dom}).${itemKey(item.body)}`;
    }
    case "refl":
      if (item.targetStatus !== undefined) {
        return `Refl_${item.reflectedLevel}@Σ${item.targetStage ?? "?"}(${nameKey(item.targetBoundary)} : ${itemKey(item.targetItem)} == ${item.targetStatus})`;
      }
      if (item.targetStage !== undefined) {
        return `Refl_${item.reflectedLevel}@Σ${item.targetStage}(${nameKey(item.targetBoundary)} ⊩${item.targetPolarity} ${itemKey(item.targetItem)})`;
      }
      return `Refl_${item.reflectedLevel}(${nameKey(item.targetBoundary)} ⊩${item.targetPolarity} ${itemKey(item.targetItem)})`;
    case "ref":
      return `@${nameKey(item.name)}`;
  }
}

/**
 * The key that decides whether two items are the same item (core.md §1 item 2): two items share it
 * exactly when they differ at most in the names of the handle variables their quantifiers bind
 * (α-equivalence, audit-alpha-equivalent-items) and in the order of an atom's roles. The kernel and
 * the oracle compare and index items by it; itemKey shows them.
 *
 * It is the JSON of a nameless tree of the item. Every name stays as written except a bound
 * variable's: a binder keeps no name, and an occurrence of a bound variable becomes the number of
 * binders around its own binder (its De Bruijn level), which renaming the binder and its occurrences
 * leaves as it is. Free handles stay strings, and JSON writes a string and a number apart, so no
 * free handle reads as a bound occurrence. A quantifier binds its variable in its constraint and its
 * body, as substituteHandle and collectHandles read it. An atom's roles are ordered by the code units
 * of their JSON (audit-item-key-role-order). JSON writes distinct trees as distinct text, with every
 * name quoted and escaped, so items of distinct trees never share a key; and an item can be rebuilt
 * from its tree up to the names of its binders, so items of one tree differ at most in those. An item
 * of unknown kind, at any depth, has no key and is refused (G74), so that no quantifier shares the
 * key of the unconstrained one for a constraint that cannot be read.
 */
export function alphaKey(item: Item): string {
  return JSON.stringify(alphaTree(item));
}

/** A node of the nameless tree that alphaKey writes. */
type AlphaTree = string | number | null | readonly AlphaTree[];

/**
 * The nameless tree of an item whose enclosing binders bind `bound`, outermost first. Numbers are
 * written as itemKey writes them, so levels and stages outside ℕ keep apart as they do there.
 */
function alphaTree(item: Item, ...bound: string[]): AlphaTree {
  const handle = (name: string): AlphaTree => {
    // The innermost binder of the name binds it.
    const level = bound.lastIndexOf(name);
    return level < 0 ? name : level;
  };
  const kind = item.kind;
  switch (kind) {
    case "atom":
      return [
        item.kind,
        item.relation,
        item.roles.map((r) => JSON.stringify([r.role, handle(r.handle)])).sort(),
      ];
    case "bottom":
      return item.kind;
    case "equiv":
      return [item.kind, item.boundary, handle(item.left), handle(item.right)];
    case "flip":
      return [item.kind, alphaTree(item.inner, ...bound)];
    case "and":
    case "or":
      return [item.kind, alphaTree(item.left, ...bound), alphaTree(item.right, ...bound)];
    case "implies":
      return [item.kind, alphaTree(item.antecedent, ...bound), alphaTree(item.consequent, ...bound)];
    case "forall":
    case "exists":
      return [
        item.kind,
        item.domain,
        item.domainConstraint === undefined
          ? null
          : alphaTree(item.domainConstraint, ...bound, item.variable),
        alphaTree(item.body, ...bound, item.variable),
      ];
    case "refl":
      // A status reflection holds no polarity in its key, as in itemKey.
      return [
        item.kind,
        String(item.reflectedLevel),
        String(item.targetStage),
        item.targetBoundary,
        alphaTree(item.targetItem, ...bound),
        item.targetStatus ?? item.targetPolarity,
      ];
    case "ref":
      return [item.kind, item.name];
    default:
      return refuseUnknownKind(kind);
  }
}

/**
 * Capture-avoiding handle substitution for single-variable instantiations. An item of unknown kind
 * where it substitutes is refused (G74), so that no instance leaves out a constraint.
 */
export function substituteHandle(item: Item, variable: string, replacement: string): Item {
  const kind = item.kind;
  switch (kind) {
    case "atom":
      return atom(
        item.relation,
        item.roles.map((r) =>
          r.handle === variable ? { role: r.role, handle: replacement } : r,
        ),
      );
    case "bottom":
    case "ref":
      return item;
    case "equiv":
      return equiv(
        item.boundary,
        item.left === variable ? replacement : item.left,
        item.right === variable ? replacement : item.right,
      );
    case "flip":
      return flip(substituteHandle(item.inner, variable, replacement));
    case "and":
      return and(
        substituteHandle(item.left, variable, replacement),
        substituteHandle(item.right, variable, replacement),
      );
    case "or":
      return or(
        substituteHandle(item.left, variable, replacement),
        substituteHandle(item.right, variable, replacement),
      );
    case "implies":
      return implies(
        substituteHandle(item.antecedent, variable, replacement),
        substituteHandle(item.consequent, variable, replacement),
      );
    case "forall":
    case "exists": {
      const prepared = prepareQuantifierSubstitution(item, variable, replacement);
      if (prepared === undefined) {
        return item;
      }
      return item.kind === "forall"
        ? forall(prepared.variable, item.domain, prepared.body, prepared.domainConstraint)
        : exists(prepared.variable, item.domain, prepared.body, prepared.domainConstraint);
    }
    case "refl": {
      const subTarget = substituteHandle(item.targetItem, variable, replacement);
      if (item.targetStatus !== undefined) {
        return {
          kind: "refl",
          reflectedLevel: item.reflectedLevel,
          targetBoundary: item.targetBoundary,
          targetPolarity: item.targetPolarity,
          targetItem: subTarget,
          targetStatus: item.targetStatus,
          ...(item.targetStage !== undefined ? { targetStage: item.targetStage } : {}),
        };
      }
      return refl(
        item.reflectedLevel,
        item.targetBoundary,
        item.targetPolarity,
        subTarget,
        item.targetStage,
      );
    }
    default:
      return refuseUnknownKind(kind);
  }
}

function prepareQuantifierSubstitution(
  item: Extract<Item, { kind: "forall" | "exists" }>,
  variable: string,
  replacement: string,
): { readonly variable: string; readonly body: Item; readonly domainConstraint?: Item } | undefined {
  // mutation-equivalent next-line ConditionalExpression `variable === replacement` -> `false`: substituting a handle by itself renames nothing (the rename needs the replacement to be the bound variable, which the first disjunct refuses), so it rebuilds a structurally equal item; only object identity changes, and the kernel compares items by itemKey.
  if (item.variable === variable || variable === replacement) {
    return undefined;
  }
  const freeInBody = collectHandles(item.body).has(variable);
  const freeInConstraint =
    item.domainConstraint !== undefined && collectHandles(item.domainConstraint).has(variable);
  if (item.variable === replacement && (freeInBody || freeInConstraint)) {
    const used = collectAllIdentifiers(item);
    let idx = 1;
    let fresh = `${item.variable}_${idx}`;
    while (used.has(fresh)) {
      idx += 1;
      fresh = `${item.variable}_${idx}`;
    }
    const renamedBody = substituteHandle(item.body, item.variable, fresh);
    const renamedConstraint =
      item.domainConstraint !== undefined
        ? substituteHandle(item.domainConstraint, item.variable, fresh)
        : undefined;
    return {
      variable: fresh,
      body: substituteHandle(renamedBody, variable, replacement),
      ...(renamedConstraint !== undefined
        ? { domainConstraint: substituteHandle(renamedConstraint, variable, replacement) }
        : {}),
    };
  }
  return {
    variable: item.variable,
    body: substituteHandle(item.body, variable, replacement),
    ...(item.domainConstraint !== undefined
      ? { domainConstraint: substituteHandle(item.domainConstraint, variable, replacement) }
      : {}),
  };
}

/** Collect all free handles AND all bound quantifier variable identifiers occurring anywhere in an item. */
export function collectAllIdentifiers(item: Item): Set<string> {
  const out = new Set<string>();
  walkItem(item, (node) => {
    if (node.kind === "atom") {
      for (const r of node.roles) {
        out.add(r.handle);
      }
    } else if (node.kind === "equiv") {
      out.add(node.left);
      out.add(node.right);
    } else if (node.kind === "forall" || node.kind === "exists") {
      out.add(node.variable);
    }
  });
  return out;
}

/** Collect all boundary identifiers referenced anywhere inside an item. */
export function collectBoundaryRefs(item: Item): Set<string> {
  const out = new Set<string>();
  walkItem(item, (node) => {
    if (node.kind === "equiv") {
      out.add(node.boundary);
    } else if (node.kind === "forall" || node.kind === "exists") {
      out.add(node.domain);
    } else if (node.kind === "refl") {
      out.add(node.targetBoundary);
    }
  });
  return out;
}

/**
 * The congruence on `boundary` as collectRelations and signedLiterals write it. A relation name
 * holding `≈` is quoted, so no relation reads as a congruence (audit-item-key-injectivity).
 */
export function congruenceKey(boundary: string): string {
  return `≈_${nameKey(boundary)}`;
}

/**
 * Collect the relations occurring anywhere inside an item: each relation as nameKey writes it, and
 * each congruence as congruenceKey does.
 */
export function collectRelations(item: Item): Set<string> {
  const out = new Set<string>();
  walkItem(item, (node) => {
    if (node.kind === "atom") {
      out.add(nameKey(node.relation));
    } else if (node.kind === "equiv") {
      out.add(congruenceKey(node.boundary));
    }
  });
  return out;
}

/**
 * The signed literals of an item read with `polarity`, under classical polarity (core.md §2 item 7,
 * CORE-22): each relation, each congruence, `⊥`, each reflection item and each named reference. A flip
 * and the antecedent of a conditional turn the polarity. The domain constraint of an `∃` keeps it, and
 * that of a `∀` counts with both, since such a `∀` takes one part of its instances from the handles
 * that meet the constraint and the rest from those that do not. A reflection item gives the relations
 * of the item it judges, quoted, or `⊥` quoted when that names none. Every literal but a relation is
 * written with a character for which nameKey quotes a name, so no relation reads as another literal.
 */
export function signedLiterals(item: Item, polarity: Polarity): ReadonlySet<string> {
  const out = new Set<string>();
  const visit = (node: Item, sign: Polarity): void => {
    const turned = sign === "+" ? "-" : "+";
    const kind = node.kind;
    switch (kind) {
      case "atom":
        out.add(`${sign}${nameKey(node.relation)}`);
        return;
      case "equiv":
        out.add(`${sign}${congruenceKey(node.boundary)}`);
        return;
      case "bottom":
        out.add(`${sign}(⊥)`);
        return;
      case "ref":
        out.add(`${sign}ref ${nameKey(node.name)}`);
        return;
      case "refl": {
        const quoted = new Set<string>();
        walkItem(node.targetItem, (inner) => {
          if (inner.kind === "atom") {
            quoted.add(nameKey(inner.relation));
          }
        });
        for (const relation of quoted.size === 0 ? ["(⊥)"] : quoted) {
          out.add(`${sign}⊩${relation}`);
        }
        return;
      }
      case "flip":
        visit(node.inner, turned);
        return;
      case "and":
      case "or":
        visit(node.left, sign);
        visit(node.right, sign);
        return;
      case "implies":
        visit(node.antecedent, turned);
        visit(node.consequent, sign);
        return;
      case "exists":
        if (node.domainConstraint !== undefined) {
          visit(node.domainConstraint, sign);
        }
        visit(node.body, sign);
        return;
      case "forall":
        if (node.domainConstraint !== undefined) {
          visit(node.domainConstraint, "+");
          visit(node.domainConstraint, "-");
        }
        visit(node.body, sign);
        return;
      default:
        refuseUnknownKind(kind);
    }
  };
  visit(item, polarity);
  return out;
}

/** Collect all free constant/handle identifiers occurring inside an item. */
export function collectHandles(item: Item): Set<string> {
  const out = new Set<string>();
  function visit(node: Item, bound: ReadonlySet<string>): void {
    switch (node.kind) {
      case "atom":
        for (const r of node.roles) {
          if (!bound.has(r.handle)) {
            out.add(r.handle);
          }
        }
        return;
      case "equiv":
        if (!bound.has(node.left)) {
          out.add(node.left);
        }
        if (!bound.has(node.right)) {
          out.add(node.right);
        }
        return;
      // mutation-equivalent next-line StringLiteral `"bottom"` -> `""`: ⊥ holds no handle, and a kind that no case matches leaves the switch and returns, as this case does.
      case "bottom":
      // mutation-equivalent next-line StringLiteral `"ref"` -> `""`: a reference holds no handle, and a kind that no case matches leaves the switch and returns, as this case does.
      case "ref":
        return;
      case "flip":
        visit(node.inner, bound);
        return;
      case "and":
      case "or":
        visit(node.left, bound);
        visit(node.right, bound);
        return;
      case "implies":
        visit(node.antecedent, bound);
        visit(node.consequent, bound);
        return;
      case "forall":
      case "exists": {
        const nextBound = new Set(bound);
        nextBound.add(node.variable);
        if (node.domainConstraint !== undefined) {
          visit(node.domainConstraint, nextBound);
        }
        visit(node.body, nextBound);
        return;
      }
      case "refl":
        visit(node.targetItem, bound);
        return;
    }
  }
  visit(item, new Set());
  return out;
}

/** Compute the minimum stratification level required by an item. */
export function computeItemLevel(
  item: Item,
  knownLevels: ReadonlyMap<string, number> = new Map(),
): number {
  switch (item.kind) {
    case "atom":
    case "bottom":
    // mutation-equivalent next-line ConditionalExpression `case "equiv": return 0;` -> `case "equiv":`: an emptied case falls through to the ref case, which returns knownLevels.get(undefined) ?? 0 for these nameless items, and that is 0 for a map of the declared ReadonlyMap<string, number>, which has no undefined key.
    case "equiv":
      return 0;
    case "ref":
      return knownLevels.get(item.name) ?? 0;
    case "flip":
      return computeItemLevel(item.inner, knownLevels);
    case "and":
    case "or":
      return Math.max(
        computeItemLevel(item.left, knownLevels),
        computeItemLevel(item.right, knownLevels),
      );
    case "implies":
      return Math.max(
        computeItemLevel(item.antecedent, knownLevels),
        computeItemLevel(item.consequent, knownLevels),
      );
    case "forall":
    case "exists": {
      const bodyLevel = computeItemLevel(item.body, knownLevels);
      const constraintLevel =
        item.domainConstraint !== undefined
          ? computeItemLevel(item.domainConstraint, knownLevels)
          : 0;
      return Math.max(bodyLevel, constraintLevel);
    }
    case "refl": {
      const innerLevel = computeItemLevel(item.targetItem, knownLevels);
      return Math.max(item.reflectedLevel + 1, innerLevel + 1);
    }
  }
}

/**
 * True when `level` is a stratification level, a natural number (core.md §1 item 3). A level
 * outside ℕ, such as NaN, makes every stratification comparison false, so each check that reads
 * a level asks this first (audit-reflection-level-domain).
 */
export function isNaturalLevel(level: number): boolean {
  return Number.isInteger(level) && level >= 0;
}

/** True when every reflection within `item`, `item` itself included, reflects at a natural level. */
export function reflectionLevelsAreNatural(item: Item): boolean {
  let natural = true;
  walkItem(item, (node) => {
    if (node.kind === "refl" && !isNaturalLevel(node.reflectedLevel)) {
      natural = false;
    }
  });
  return natural;
}

type DependencyEdge = {
  readonly from: string;
  readonly to: string;
  readonly violation?: PositivityViolation;
};

/**
 * Validate a finite mutually recursive definition system against the Curry Paradox firewall:
 * 1) Level Stratification: every Refl_k(J) requires level(J) <= k < def.level,
 *    and def.level >= computeItemLevel(def.body, allLevels).
 * 2) Mutual Strict Positivity: no cycle in the definition dependency graph traverses
 *    a contravariant edge (left of `→`, inside `~`, or inside `[X]` / quantifier domain).
 */
export function checkRecursiveDefinitionSystem(
  defs: readonly RecursiveDef[],
  externalLevels: ReadonlyMap<string, number> = new Map(),
): WellFormedResult {
  const allLevels = new Map<string, number>(externalLevels);
  const definedNames = new Set<string>();

  for (const [name, level] of externalLevels) {
    if (!isNaturalLevel(level)) {
      return refused("G44b", {
        ok: false,
        violation: "stratification-violation",
        reason: `External name "${name}" has invalid level ${level}; level must be a non-negative integer.`,
      });
    }
  }
  for (const def of defs) {
    if (!isNaturalLevel(def.level)) {
      return refused("G44b", {
        ok: false,
        violation: "stratification-violation",
        reason: `Definition "${def.name}" has invalid level ${def.level}; level must be a non-negative integer.`,
      });
    }
    if (definedNames.has(def.name)) {
      return refused("G44b", {
        ok: false,
        violation: "stratification-violation",
        reason: `Duplicate recursive definition name "${def.name}" in system.`,
      });
    }
    definedNames.add(def.name);
    allLevels.set(def.name, def.level);
  }

  // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: a seeded non-edge has no from and no violation, so neither canReach nor the cycle check reads it.
  const edges: DependencyEdge[] = [];

  for (const def of defs) {
    function walkNode(
      node: Item,
      inAntecedent: boolean,
      inFlip: boolean,
      inDomainConstraint: boolean,
    ): WellFormedResult | undefined {
      switch (node.kind) {
        // mutation-equivalent next-line StringLiteral `"atom"` -> `""`: an atom holds no reference, and a kind that no case matches leaves the switch and returns undefined, as this case does.
        case "atom":
        // mutation-equivalent next-line StringLiteral `"bottom"` -> `""`: ⊥ holds no reference, and a kind that no case matches leaves the switch and returns undefined, as this case does.
        case "bottom":
        // mutation-equivalent next-line StringLiteral `"equiv"` -> `""`: a congruence holds no reference, and a kind that no case matches leaves the switch and returns undefined, as this case does.
        // mutation-equivalent next-line ConditionalExpression `case "equiv": return undefined;` -> `case "equiv":`: an emptied case falls through to the ref case, which returns undefined for these nameless items, since definedNames holds only the string names of the declared RecursiveDef type.
        case "equiv":
          return undefined;
        case "ref": {
          // mutation-equivalent next-line BlockStatement `{ return undefined; }` -> `{}`: an edge to a name the system does not define starts no path, since every edge leaves a defined name, so canReach never leads from it back to the definition and no cycle runs through it.
          // mutation-equivalent next-line ConditionalExpression `!definedNames.has(node.name)` -> `false`: an edge to a name the system does not define starts no path, since every edge leaves a defined name, so canReach never leads from it back to the definition and no cycle runs through it.
          if (!definedNames.has(node.name)) {
            return undefined;
          }
          const violation: PositivityViolation | undefined = inDomainConstraint
            ? "boundary-promotion"
            : inFlip
              ? "polarity-flip"
              : inAntecedent
                ? "left-of-implies"
                : undefined;
          edges.push(
            // mutation-equivalent next-line ConditionalExpression `violation !== undefined` -> `true`: an edge whose violation is undefined reads as one without it, since the cycle check tests edge.violation !== undefined and canReach never reads violation.
            violation !== undefined
              ? { from: def.name, to: node.name, violation }
              : { from: def.name, to: node.name },
          );
          return undefined;
        }
        case "flip":
          return walkNode(node.inner, inAntecedent, true, inDomainConstraint);
        case "and":
        case "or":
          return (
            walkNode(node.left, inAntecedent, inFlip, inDomainConstraint) ??
            walkNode(node.right, inAntecedent, inFlip, inDomainConstraint)
          );
        case "implies":
          return (
            walkNode(node.antecedent, true, inFlip, inDomainConstraint) ??
            walkNode(node.consequent, inAntecedent, inFlip, inDomainConstraint)
          );
        case "forall":
        case "exists": {
          if (node.domainConstraint !== undefined) {
            const domErr = walkNode(node.domainConstraint, inAntecedent, inFlip, true);
            if (domErr !== undefined) {
              return domErr;
            }
          }
          return walkNode(node.body, inAntecedent, inFlip, inDomainConstraint);
        }
        case "refl": {
          if (!isNaturalLevel(node.reflectedLevel)) {
            return refused("G44b", {
              ok: false,
              violation: "stratification-violation",
              reason: `Definition "${def.name}" reflects at invalid level ${node.reflectedLevel}; level must be a non-negative integer.`,
            });
          }
          const targetLevel = computeItemLevel(node.targetItem, allLevels);
          if (targetLevel > node.reflectedLevel || node.reflectedLevel >= def.level) {
            return refused("G44b", {
              ok: false,
              violation: "stratification-violation",
              reason: `Definition "${def.name}" at level ${def.level} failed stratification-violation via Refl_${node.reflectedLevel} (target level ${targetLevel}).`,
            });
          }
          return walkNode(node.targetItem, inAntecedent, inFlip, inDomainConstraint);
        }
      }
    }

    const walkErr = walkNode(def.body, false, false, false);
    if (walkErr !== undefined) {
      return walkErr;
    }

    const requiredLevel = computeItemLevel(def.body, allLevels);
    if (def.level < requiredLevel) {
      return refused("G44b", {
        ok: false,
        violation: "stratification-violation",
        reason: `Definition "${def.name}" declared level ${def.level} is below required body level ${requiredLevel}.`,
      });
    }
  }

  const canReach = (start: string, target: string): boolean => {
    const visited = new Set<string>();
    const stack = [start];
    while (stack.length > 0) {
      const cur = stack.pop();
      // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: the stack holds only names, so cur is never undefined, and a name popped again after its visit, which is not the target, only pushes names not yet visited again: the order of the work changes, not the result.
      // mutation-equivalent next-line LogicalOperator `cur === undefined || visited.has(cur)` -> `cur === undefined && visited.has(cur)`: the stack holds only names, so the && form never skips, and a name popped again after its visit, which is not the target, only pushes names not yet visited again: the order of the work changes, not the result.
      // mutation-equivalent next-line ConditionalExpression `cur === undefined || visited.has(cur)` -> `false`: the stack holds only names, so cur is never undefined, and a name popped again after its visit, which is not the target, only pushes names not yet visited again: the order of the work changes, not the result.
      // mutation-equivalent next-line ConditionalExpression `cur === undefined` -> `false`: the stack holds only names, so pop on a non-empty stack never returns undefined; the test only narrows the type.
      if (cur === undefined || visited.has(cur)) {
        continue;
      }
      if (cur === target) {
        return true;
      }
      visited.add(cur);
      for (const e of edges) {
        if (e.from === cur && !visited.has(e.to)) {
          stack.push(e.to);
        }
      }
    }
    return false;
  };

  for (const edge of edges) {
    if (edge.violation !== undefined && canReach(edge.to, edge.from)) {
      return refused("G44c", {
        ok: false,
        violation: edge.violation,
        reason: `Definition "${edge.from}" participates in a non-strictly-positive cycle via "${edge.to}" (${edge.violation}).`,
      });
    }
  }

  const minLevel = Math.max(0, ...defs.map((d) => computeItemLevel(d.body, allLevels)));
  return { ok: true, minLevel };
}

/**
 * Validate a single recursive definition against the Curry Paradox firewall.
 * Delegates to checkRecursiveDefinitionSystem([def], knownLevels).
 */
export function checkRecursiveDefinition(
  def: RecursiveDef,
  knownLevels: ReadonlyMap<string, number> = new Map(),
): WellFormedResult {
  return checkRecursiveDefinitionSystem([def], knownLevels);
}

function walkItem(item: Item, visitor: (node: Item) => void): void {
  visitor(item);
  switch (item.kind) {
    // mutation-equivalent next-line StringLiteral `"atom"` -> `""`: an atom has no sub-item, and a kind that no case matches leaves the switch and returns, as this case does.
    case "atom":
    // mutation-equivalent next-line StringLiteral `"bottom"` -> `""`: ⊥ has no sub-item, and a kind that no case matches leaves the switch and returns, as this case does.
    case "bottom":
    // mutation-equivalent next-line StringLiteral `"equiv"` -> `""`: a congruence has no sub-item, and a kind that no case matches leaves the switch and returns, as this case does.
    case "equiv":
    // mutation-equivalent next-line StringLiteral `"ref"` -> `""`: a reference has no sub-item, and a kind that no case matches leaves the switch and returns, as this case does.
    case "ref":
      return;
    case "flip":
      walkItem(item.inner, visitor);
      return;
    case "and":
    case "or":
      walkItem(item.left, visitor);
      walkItem(item.right, visitor);
      return;
    case "implies":
      walkItem(item.antecedent, visitor);
      walkItem(item.consequent, visitor);
      return;
    case "forall":
    case "exists":
      if (item.domainConstraint !== undefined) {
        walkItem(item.domainConstraint, visitor);
      }
      walkItem(item.body, visitor);
      return;
    case "refl":
      walkItem(item.targetItem, visitor);
      return;
  }
}
