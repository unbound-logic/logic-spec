/**
 * What the three test files of the limit of provenance entries share (CORE-23 item 8, spec/core.md
 * §2 item 7): the inquiry, its many observations and the answer to a narrowing. test/evidence-limits.test.ts and
 * test/evidence-limits-rest.test.ts have a case each of what the limit does not count, and
 * test/evidence-limits-state.test.ts has a state past it. In each case the kernel lists entries up to the
 * limit at least once, so the case holds much memory, and a test file has a bound on that in the mutation runs.
 */
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine, type M1RefinementRequest } from "../src/engine.ts";
import { atom, forall, type Item } from "../src/syntax.ts";

export type Predicate = (term: string) => Item;
const relation = (name: string): Predicate => (term) => atom(name, [{ role: "arg", handle: term }]);
export const [A, M, N, W, Z] = [relation("A"), relation("M"), relation("N"), relation("W"), relation("Z")] as const;

/** `B` with the handles `c`, a counterexample to `A`, and `h`, and the refinement target `T`, which leaves `c` out. */
export function inquiry(): InquiryEngine {
  const bs = new BoundarySystem();
  bs.defineBoundary("B", {
    nativeRelations: ["A", "M", "N", "W", "Z"],
    handles: ["c", "h"].map((id) => ({ id, criterion: "I", kind: "contingent" })),
  });
  bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c", refinementTarget: true });
  const e = new InquiryEngine(bs);
  e.observeNegative("B", A("c"), "ac");
  return e;
}

/** `times` observations against each of `items` on `B`. */
export function denied(e: InquiryEngine, times: number, ...items: readonly Item[]): void {
  for (let i = 0; i < times; i += 1) {
    items.forEach((item, k) => e.observeNegative("B", item, `${k} ${i}`));
  }
}

/** The answer to the narrowing of `∀(x : B) A(x)` to `T` by `criterion`. */
export function answerTo(e: InquiryEngine, criterion: Predicate): string {
  const request: M1RefinementRequest = {
    fromBoundary: "B",
    toBoundary: "T",
    originalUniversal: forall("x", "B", A("x")),
    targetRelation: "A",
    criterionItem: criterion("x"),
    criterionVariable: "x",
  };
  const r = e.refineBoundary(request);
  return r.ok ? "admitted" : r.violation;
}

export const PAST = /more than 250000 witnessing entries/;
