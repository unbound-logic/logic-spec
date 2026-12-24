# Keep a registered meet: `defineMeet` refuses to replace it

**Decided:** 2026-12-09 by Norman, in his answer 「採 (a)」 ("take (a)") on the options of the ledger row `kernel-meet-replacement`: `defineMeet` refuses to replace a registered meet other than `⊥_B` by a different boundary. Its texts approved 2026-12-24, 「逐字核准，開 PR (Recommended)」 ("approve word for word, open the pull request").

## Context

CORE-4 reads a registered meet as the greatest lower bound of its pair, and a greatest lower bound is unique. The kernel's `defineMeet` still let a second registration put another boundary in its place, which took back the refinements inferred from the first one. A boundary that lay below the first meet could then stop refining a member of the pair, and a recorded theorem whose chain went through it was no longer shown to stay chained: MT-4 held that case aside, the Lean model had no counterpart for the step, and no role of CORE-21 held it.

## Options

**(a) Refuse the replacement (chosen).** With it no edit of the boundary system removes a refinement. A meet registered in error is corrected in a new boundary system. What `restore` can take back, which is no edit, is settled by [`2026-12-24-registry-states-by-identity`](2026-12-24-registry-states-by-identity.md).

**(b) Keep the replacement and re-check the recorded theorems after it.** Rejected: a boundary edit could then retire a theorem.

**(c) Leave the kernel as it is, with MT-4's exception.** Rejected: reachable kernel states stay outside a proved claim.

## Decision

1. `defineMeet` refuses a boundary other than the registered one for a pair that has a meet, in either order of the pair: under guard `G71` when it is a declared boundary other than `⊥_B` that refines both members, and otherwise under the guard that refused it before. Registering the same meet again stays accepted. It is logged and raises the version as before, and it changes no meet and no refinement.
2. The kind `declare-meet-replacement` leaves the kernel's list of transitions and the rights table.
3. MT-4 and `formal/README.md` drop their exception.

**Scope.** The registration of a meet only. A declared disjointness over a registered meet, and a meet over a declared disjointness, were refused before and still are.

## Premises

- Before the change a second meet replaced the first: checked by `test_a_registered_meet_is_not_replaced`, run against the `src/` of `39e7142`, where the second registration is accepted.
- No edit but `defineMeet` took a declared refinement or a registered meet away, since the sets that hold them are written, the constructor, `clone` and `restore` aside, only by `defineBoundary`, which first refuses an identifier already defined, and by `defineMeet`: checked by a reading of the lines that `grep -nE "#(defined|parents|explicitMeets)\.(add|set|delete|clear)|is already defined" src/boundary.ts` prints at `39e7142`. The one way round that first refusal, a handle filter that declares the identifier while the call runs, is closed by the record of 2026-12-24.
- With the refusal thrown under the existing guard `G29`, exactly the tests that replace a meet fail, twelve of the 1071 of `test/*.test.ts`: checked by a run of the suite on `39e7142` with that change and nothing else, and by a reading of each of the twelve.
- With the refusal under its own guard `G71`, two more fail until `test/guards/outcomes.ts` lists it, "GUARD_IDS lists the guards of the outcome table, each once" and "every guard has a site, and no offTransitionPath site is reachable": checked by a run of the suite on `39e7142` with that change and nothing else.

## Consequences

It permits registering a meet once for a pair, and again as itself. It excludes a second, different meet. A registration can still be told from noise: the meet must refine both members, respect declared disjointness and the domains, and now agree with what the registry already says.

What it costs: an inquiry whose registrar named the wrong meet cannot repair it in place. It takes a new boundary system, as a wrong boundary does.

**Reopen if:** a deployment needs to correct a meet inside a running inquiry; or the Lean model of the boundary system that the todo on that evaluation weighs shows that a replaced meet can be admitted without losing a refinement.

## Rules changed

None.
