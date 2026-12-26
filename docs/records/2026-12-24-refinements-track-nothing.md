# A refinement tracks nothing: its items are queried, never tracked

**Decided:** 2026-12-24 by Norman, in his answers to the manager session's questions on the design of the narrowing gate, which the manager session relayed. With 「請求什麼都不追蹤 (Recommended)」 ("a request tracks nothing") he chose that a `RefineBoundary` adds no item to those that `Σ` tracks, so its admission changes no status, except through the stage it opens, as any transition does. With 「先寫明，PR 3 後設計 (Recommended)」 ("state it first, design it after PR 3") he chose that what a recorded theorem can do by the items it tracks is stated now and stays open as a row of its own, whose design follows the change of `M1` (i). The texts that go with this decision: 2026-12-24 by Norman, 「逐字核准 (Recommended)」 ("approve word for word"). The query sets in decision 1, the sixth premise and the sentence on a self-referring criterion in Consequences were corrected afterwards and approved on 2026-12-26. The Lean statements and definitions it changes: 2026-12-27 by Norman, in his review under `lean-theorem-behind-proof` (a).

## Context

A refinement tracked its universal and its criterion instances. Tracking an item that has no record of its own can close a possible conflict, and so take away the only `Live` premise of a derived counterexample. The party that asks for the refinement chooses those items, so it could erase the refutation that its own request answers, and `M1` and `M2` admitted it. Two such requests could also shut each other out, each order keeping a different one.

## Options

**B1. A refinement tracks nothing (chosen).** Item 14 already evaluates queried items above `Σ`: they read its records and supply none. A refinement's items are only ever read to judge the refinement, so they belong there. The splitting theorem for logic programs (Lifschitz and Turner, 1994) and its counterpart for the well-founded semantics describe the same shape: a bottom program that the items above it cannot change.

**(a) of the row: refuse a request whose tracked items would erase a refutation, by evaluation.** Rejected: it would refuse 8 of the 750 requests that the suite admits, 10 when the refutation of any slot counts, one more check would stand beside those of `M1`, it reads the state once and so needs a standing form, and a refinement would still change statuses it does not name.

**(c) of the row: change what tracking may do for every transition.** Rejected here: it changes the reading that `audit-wfs-collision-over-report` decided, for observations too.

**(b) and (d) of the row.** (b) states what B1 gives. (d) left the choice to the refiner.

## Decision

1. `State.refine` and `refineBoundary` record the request and track nothing. Each check reads with a query of its own: `M2` with the universal; `M1` (iii) with the universal and `δ(h)` for each `h` of `Dom(B')`; `M1` (iv) and its obligations with the universal and `δ(h)` for each `h` of the current `Dom(B)`. `M1` (i) reads the incompatibilities and the `Live` conditionals of `Σ`, which no query changes, and the standing verdict reads each check with that check's query. There is no single set for all of them. In two states built by hand, the universal with every `δ(h)` of `Dom(B)` refuses a request that the kernel and Lean admit: once in `M2`, by an item that only the criterion carries, and once in `M1` (iii), by an item that only `δ` of the excised handle carries. In these two cases the plain criterion is admitted under both sets. That does not make the smaller sets safe: `audit-request-item-in-own-check` arises under them.
2. `M2`, CORE-16, CORE-18, CORE-21 (5) and (7), MT-7 (1), MT-10 and MT-11 (a) say so, and say which refutations a later transition of another kind can still take away.
3. What a recorded theorem can still change through the items it tracks, a derived refutation, a verdict of `M1`, and with it the closure of the narrowed claim's slot, and the authority of an observed fact, is the new row `audit-theorem-tracking-erasure`. CORE-21 item 5 names it among what lies outside `M1` and `M2`.

**Scope.** Only `RefineBoundary`. What observations, constraints and recorded theorems track does not change. Refused requests stay as CORE-17 has them.

## Premises

Each was checked before Norman was asked, at `308e18b` and on a prototype of parts B and C, by the scratch scripts of the design; what the sixth says of the general case was found later, by the review of the change. The scripts, the design and its review are kept outside the tree.

- At `308e18b` an admitted refinement turns the refuted universal from `Excluded` to `Open`, by a derived counterexample and with a constrained universal: checked by the reproduction of the ledger's row and by the script `12-residual`, and on the prototype both keep `Excluded`.
- On the prototype no admitted refinement changes the status or the authority of a slot: checked by the scripts `13-compare` on 2,800 states and `24-wide-alias-fuzz` on 2,400 random states, with no change found. Neither generator puts a reflection on the stage that the admission closes.
- The stage that an admission opens can take away the premise of a derived counterexample, as the stage of any other transition can: checked by the script `m11-stage-opening` of the coordinator's reviewer, at `308e18b` and on the prototype.
- The refusal of option (a) would refuse 8 of the 750 requests that the suite admits, 10 when the refutation of any slot counts, and this decision refuses none of them: checked by the script `32-option-a`, a run of the 44 test files that hold a request with a kernel that records each one.
- On the prototype the standing verdict of a record is the verdict of its request on the state itself: checked by the same two scripts, on every one of their states, against the state in which the other transition came first.
- In the generated states no item queried beside a universal changed the universal's status: checked by the script `17-joint-query`, 114,000 reads over 28,500 states and no difference. The script compares no other item and no authority. That items read together never change each other does not hold in general: in a state that holds an undetermined slot, an item of a request can take the authority of `-δ(v)` away inside the query that reads both, which is the row `audit-request-item-in-own-check`. B1 does not rest on this premise. B1 says what an admission leaves in `Σ`, and no slot of `Σ` changes there; the kernel in which a refinement still tracked its items admits the same requests.
- A theorem `Z → Z`, checked and recorded, still turns a refutation by a derived counterexample to `Open`, and so does an observation of `R(b) ∨ Z`: checked by the script `12-residual` on the prototype.
- A theorem `U → U` that the claimant records through the facade turns the refusal `M1-unwitnessed-proxy` into an admission, and takes away a standing obligation of that code: checked by the reviewer's script `r20-tautology-lifts-refusal`, at `308e18b` and on the prototype. After that admission the facade closes the slot, and the narrowed claim is `Grounded` over a kept handle that the criterion excludes: checked by the script `m6-tautology-grounds-narrowed-claim` of the coordinator's reviewer, on both.
- Lean's `State.tracked` reads the refinements in its last summand only: checked by reading `formal/ULFormal/Pi/State.lean`; the new theorems were not compiled when this was written.

## Consequences

It permits every refinement that `M1` and `M2` admit now, whatever its criterion carries, and it admits one that was refused only because another refinement's items had erased the refutation it reads. It excludes any change of a status by a narrowing, except through the stage that every transition opens. A valid move can still be told from noise: `M1` and `M2` judge the request as before, and a self-referring criterion that forms a cycle of its own stays above `Σ`, where it changes no slot of `Σ`. It can still change what `M1` reads of its own request (`audit-request-item-in-own-check`).

A reader of the bare engine that wants the refined universal must query it. That is the todo on the status of an item outside the universe.

The third condition under which `2026-12-18-standing-admissibility` reopens names a decision of the row without its option (a), "so that the tracking lever of two requests that shut each other out stays open". This decision is not option (a), and it closes that lever, so the condition is not met.

**Reopen if:** a use needs the universal or the criterion of an admitted refinement in `U(Σ, ∅)`; item 14 comes to let a queried item supply a record to a tracked one; or `audit-theorem-tracking-erasure` is decided by a rule on tracking that covers refinements too.

## Rules changed

None.
