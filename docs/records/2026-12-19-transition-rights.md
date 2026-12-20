# State which party may make each transition, and enforce it in a facade over the kernel

**Decided:** 2026-12-19 by Norman, in his answers to the manager session's questions D1 to D5 on the design for the todo `state-claimant-rights`, which the manager session relayed; D6 to D10 the same day by the unbound-logic manager session, each as the design picked it. The follow-ups to D5, that a refinement target is closed slot by slot, the order of a slot closure against a lost standing, and a separate `M1` change for a link on the target itself: 2026-12-20 by Norman, in his answers to questions the manager session and the homelab coordinator relayed. The class of the target residual: 2026-12-20 by the manager session. The exact text of the claims this record adds, CORE-21 and MT-11, and of the edits to `spec/metatheory.md` that MT-11 brings (the renumbering of the results of §5, the pointer beside MT-7 horizon (a) and the status line at the head of the file): 2026-12-20 by Norman, in his answer 「照原文批准」 ("approved as written") to the wording batch that showed him that text after a wording check, which the manager session relayed. The review of MT-11's Lean theorems, which raises MT-11 to `Proved`, and the wording of MT-11 (0) that it changes: 2026-12-20 by Norman, in his answers to the manager session's questions on that review, which the manager session relayed.

## Context

The class [`no-authority-model`](../problem-classes.md#no-authority-model) says that the party a guard constrains chooses the guard's inputs, and that nothing says which moves that party may make. Its instances are [`audit-chosen-derived-erasure`](../design-review.md#audit-chosen-derived-erasure), the red-team findings X1, X2 and X3 that [`audit-m1-lawful-entailment-overblocking`](../design-review.md#audit-m1-lawful-entailment-overblocking) records, and X4 and X5, which the todo `state-claimant-rights` records. Its "Covered now" is "none".

`M1` and `M2` constrain only `RefineBoundary`. The kernel's transitions take no actor, so any caller may make any transition:

- **X4.** The claimant skips `RefineBoundary`. It declares a boundary that leaves out the counterexample, closes that boundary's domain, and the narrowed universal is grounded by enumeration.
- **X5.** The claimant retracts the counterexample.

The todo's literal fix, that the claimant may not `Declare` a boundary it makes a claim on, leaves X4 open: at the moment of the `Declare`, the boundary is not yet one the claimant claims on. The honest path and X4 differ only in what follows the `Declare`. The ratified ℝ → ℝ* test declares its target with a handle filter that leaves out the counterexample, exactly as X4's `Declare` does.

`CORE-14` already uses "authority" for the authority of a record. This record says **transition rights** and **roles**.

## Options

**D1. Where the model lives.**

- *Spec only*, the todo's original framing. It is rejected: no test could show that the rights hold, the class would stay "Covered now: none", and anyone who holds an engine could still run X4 and X5.
- *Kernel only.* It is rejected: the guarantee rests on each party getting only its own handle, which the kernel cannot see, so a passing check would be read as more than it is.
- **Both (chosen):** the claim CORE-21 in `spec/core.md` item 7, the result MT-11 in `spec/metatheory.md`, and a facade in the kernel. The spec states the model and the assumption it rests on, the facade enforces the table by type and at run time, and Lean proves what separation buys.

**D2. The roles.** Four, `claimant`, `observer`, `registrar` and `arbiter`, a closed set. Fewer roles would merge a gating right into a role that does not need it.

**D3. Whether the claimant may observe.** No, in neither polarity. `Observe⁺` of a universal grounds it by fiat, and `Observe⁻` of a criterion instance `δ(w)` shapes the domain of the criterion (X2). The rejected alternative, allowing one polarity, keeps one of these two routes open.

**D4. Who may retract.** The arbiter only, by least privilege. Giving `Retract` to the observer is rejected: it would join "who records evidence" and "who removes it".

**D5. The honest path for the target `B′` of a refinement.**

- **(a′) (chosen):** a typed *refinement target*, declared by the registrar at the claimant's request, with a closure precondition: `close-domain` on a refinement target is refused until the engine's record holds an admitted `RefineBoundary` into it. It needs no new kind, and it does not change `M1`'s `RefineBoundary`.
- *(b)* a claimant right to declare a target. It is rejected: it puts a `Declare` in the claimant's hands, which is X4's first step.
- *(c)* `RefineBoundary` declares `B′` itself. It is rejected: it changes item 7 and `M1`'s code.

**D6. How rights are granted.** Statically, fixed with `Σ₀`. A grant at run time is rejected: it would itself need a right, which regresses. A new party means a new inquiry.

**D7. Scope.** The whole inquiry. A per-boundary scope is rejected: it reopens X4 (at the `Declare` the boundary is not yet claimed on) and X3 (a parallel boundary reaches the claim through the handles of `Dom(⊤_B)`), and any syntactic rule for which boundaries a claim touches is evaded by renaming.

**D8. The shape of the change.** One pull request of five commits after `M1`'s first pull request (#111), with this record first, then one exploration property after `M1`'s second pull request. Splitting the work into several pull requests is rejected: it would run the merge gate several times on one design.

**D9. Theorems.** The facade records a theorem only through a checked derivation (`admitVerifiedDerivation`). A bare `recordTheorem` is rejected: it records any theorem, and a premise-free one grounds by fiat, which is X4's effect without a closure.

**D10. How a party is bound to its rights.** By a capability handle whose type is computed from the rights table, with the run-time check kept. An actor id passed as an argument is rejected: whoever holds the facade can forge it.

**The follow-ups to D5 (2026-12-20).**

- *The target residual.* Under (a′), once any refinement into a target `T` is admitted, closing `T` grounds every universal over `T`, including one whose own refinement `M1` refused. Binding the target to a single claim is rejected, because renaming the claim evades it. The options were to keep the residual as a stated limit, or to close the target **slot by slot**, through a new kind `CloseSlot(D, u)` that licenses the enumerative grounding of one universal `u` only. Norman chose the slot closure. It does not gate the dual `-∃`: anything the slot closure does not name stays refused (default-deny).
- *The order of a slot closure against a lost standing.* Gating a slot closure on the current standing of its refinement was rejected: CORE-19 reports a refinement that has lost its standing as an obligation and keeps it. The facade grants a slot closure whatever the refinement's current standing, and this is stated.
- *A link on the target itself.* `M1` (i) and CORE-16 look for a link from the criterion to the target relation only on the source boundary and above it, so a link on `T` itself is never seen. Folding the fix into `M1`'s first pull request was rejected: it is its own `M1` change, with its own design and review.

## Decision

Norman's answers of 2026-12-19, as the design's decision block records them, verbatim:

> **Decided** (2026-12-19). Norman decided D1–D5, all as picked. His answers, verbatim:
>
> - D1: 「三處都放 (Recommended)」. This answer also covers one more step: once commit 1 is drafted, Norman ratifies CORE-21's verbatim `[Decided]` wording, as he did for the M1 wording batch.
> - D2 and D4: 「四個角色，Retract 只給 arbiter (Recommended)」
> - D3: 「兩種都不行 (Recommended)」
> - D5 residual and the N1 deployment assumption: 「兩項都接受 (Recommended)」
>
> The unbound-logic Manager settled D6–D10 as picked (2026-12-19).

In English: 「三處都放」 is "put it in all three places" (the spec claim, the metatheory result and the kernel facade); 「四個角色，Retract 只給 arbiter」 is "four roles, and `Retract` only for the arbiter"; 「兩種都不行」 is "neither is allowed" (neither polarity of `Observe`); 「兩項都接受」 is "accept both" (the target residual of D5 as a stated limit, and the deployment assumption that no party code runs in the facade's JavaScript realm). "(Recommended)" marks the option the manager session recommended. "commit 1" is this record, and "the M1 wording batch" is the ratification that [`2026-12-18-standing-admissibility`](2026-12-18-standing-admissibility.md) records.

Norman's answers of 2026-12-20, on the follow-ups to D5:

- The slot closure: 「Slot closure (Recommended)」. The question said that a slot closure does not gate the dual `-∃`, that it reopens D5 and CORE-21's list of what it leaves outside `M1` and `M2`, and that its code comes in its own pull request after `M1`'s first pull request and after this one.
- The order of a slot closure against a lost standing: 「接受並寫明 (Recommended)」 ("accept it and state it"). CORE-19 stays, and nothing gates a slot closure on standing.
- The link on the target itself: 「另開 M1 變更 (Recommended)」 ("open a separate M1 change"). `M1`'s first pull request finishes without it, the change is the todo `m1-law-scope-to-target`, and the link on the target stays a stated residual until that change closes it.

What is decided, in short:

1. **Roles and tables.** `RIGHTS` names, for each `TransitionKind`, the roles that may make it, and `GATING` says whether the kind is gating. Both are total over the kinds, so a new kind cannot be added without a row in each. A kind with no role is refused, and so is an actor with no role. The claimant holds only `refine-boundary` and `record-theorem`, its theorems through checked derivations only. The observer holds `Observe` in both polarities, the arbiter `Retract`, and the registrar `Declare`, `CloseDomain`, `WitnessCover`, `Constrain` and `Withdraw`. `declare-meet-replacement` has no holder until [`kernel-meet-replacement`](../design-review.md#kernel-meet-replacement) is decided.
2. **Grants.** Rights are fixed with `Σ₀` in a policy from actor to roles, and no transition grants or revokes one. An actor whose roles include `claimant` holds no gating kind (separation of duties), and the facade refuses a policy that breaks this.
3. **The facade.** A `GovernedInquiry` builds and owns its engine from `Σ₀` as data, hands each party a capability handle with only its role's methods, and checks the right again at run time. Only plain data crosses it, in either direction, and no party function runs inside it.
4. **The refinement target.** At the claimant's request the registrar declares a refinement target, in a typed shape with one parent and a list of excluded handles. The facade refuses `close-domain` on a refinement target until an admitted `RefineBoundary` into it is on record. The slot closure later replaces this precondition (the follow-ups above).
5. **The deployment assumption**, which CORE-21 states as `MT-7` horizon (a) states archive integrity: the facade stays with the deployment principal, each party receives only its own handle, the parties are distinct principals, and no party code runs in the facade's JavaScript realm unless the built-ins are frozen first. The registrar judges by the domain's facts and, on request, only declares refinement targets; the arbiter retracts only an observation it has found discredited.
6. **Semantics.** `UL-Core`'s semantics do not change: `Π(Σ)` reads no actor.
7. **What MT-11 gives.** Under separation, a run of the claimant's kinds alone keeps every base refutation of an unconstrained tracked universal derived. It does not keep the verdict: a `+` record can still make it a Collision.
8. **The class of the target residual** is [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route), not [`no-authority-model`](../problem-classes.md#no-authority-model): the route is closing the target, which `M1`'s guards never read, and the closure is the registrar's choice, so the member test of `no-authority-model`, that every transition is chosen by the claimant, fails. The design's register list named `no-authority-model` for it, and that was wrong.

**The review of MT-11's Lean theorems (2026-12-20).** Norman's answers, each the label he picked in the manager session's questions of 2026-12-20 on the statement review of MT-11's Lean theorems, which the manager session relayed:

- **The Lean statements and definitions:** 「看過，相符 (Recommended)」 ("reviewed, they match"). This covers the theorems of MT-11 (0), (a), (b) and (c) and for the claimant, the definitions they use, and the examples that meet their premises, and the `Retract` control. MT-11 is raised to `Proved`. Its Proof reads "tracked" in (a) as tracked in `σ`, and says that no theorem states that a `+` record can still put the universal in `Collision`.
- **The induction sentence of MT-11 (0):** 「照草稿逐字核准 (Recommended)」 ("approve the draft word for word"). "(a)–(c) follow from (0) by induction on the run." becomes "(b) and (c) follow from (0) by induction on the run; (a) also uses MT-7: no step removes a tracked item, and (1)." This is how the Lean proves (a): its tracked half is MT-7's `Step.tracked_sub`, and its `-` record MT-7 (1)'s `pi_counterexample_refutes`.
- **The two doubts of the pull request's review:** 「兩個都照現狀接受 (Recommended)」 ("accept both as they are"). No example runs an `S` that holds `observe`, so the case of (0) with an `observe` step is met only by the proof, and the Proof says so; and the kind `witness-cover` is the Lean `declare`, as MT-11's statement names `Declare` with `WitnessCover`. `formal/` does not change.
- **The head of pull request #113:** 「已在 GitHub 核准 (Recommended)」 ("approved on GitHub").

**Scope.** This record covers the model, the facade and the claims CORE-21 and MT-11 of D1 to D10, the decisions on the follow-ups to D5, and the review of MT-11's Lean theorems. It does not cover the slot closure's own text, gate and code, which come with their own pull request, or the change `m1-law-scope-to-target`.

## Premises

Each premise but the last was checked on `main` at `db39c04` on 2026-12-20, by the command named; the last names its own checks.

- The kernel's transitions take no actor: `git grep -n -i actor db39c04 -- src` prints nothing.
- `TRANSITION_SOURCES` lists 18 transition kinds: `sed -n 19,41p src/transitions.ts | grep -cE '^  ("[a-z-]+"|retract):'` prints 18.
- `Observe⁺` refuses the item `⊥` and the boundary `⊥_B`, but not a universal: `sed -n 862,898p src/engine.ts` and the helper `#addBaseObservation` it calls show guards on `⊥_B`, `⊥`, the identifier and the handles (`G04`, `G07`, `G03`, `G06`, `G05`), and none on the item's connective.
- `recordTheorem` takes an item and its dependencies, not a proof, while `admitVerifiedDerivation` verifies a proof before it records: `sed -n 899,907p src/engine.ts` and `sed -n 1621,1631p src/deduction.ts`.
- A witnessed `CloseDomain(D)` licenses the enumerative grounding of a universal over `D`: `sed -n 155p spec/core.md` and `sed -n 267p spec/core.md`.
- Only `Retract` removes an observation in the Lean model: `sed -n 120p formal/ULFormal/Pi/MT7.lean` shows `Step.keeps_observation`.
- `refineBoundary` refuses a target that is not a non-empty sub-boundary of the source, so the target must be declared first: `sed -n 1474,1484p src/engine.ts` (guard `G46`).
- The ratified ℝ → ℝ* test declares its target with a handle filter that leaves out the counterexample's handle: `sed -n 791,794p test/boundary-and-inquiry.test.ts`.
- The record of admitted refinements only grows, so the closure precondition's pass stays a pass: `grep -n "#refinements" src/engine.ts` shows the field at `:719` and only a `push` at `:1420`.
- A `Declare` is an edit of the caller's `BoundarySystem`, which the engine keeps and stages at its next call: `sed -n 753,766p src/engine.ts` (`#syncBoundaries`).
- Since #111's commit "feat: read each request once into a frozen copy at every entry point", every public entry of the kernel copies its request into a frozen copy, and a handle filter receives only frozen handle specifications: `test/request-snapshot.test.ts`, its tests at `:209`, `:225`, `:242` and `:454`.
- The kernel still returns some of its own objects: `sed -n 743,746p src/engine.ts` and `sed -n 1268,1271p src/engine.ts` return a fresh array of the stored entries, and a `node` script of twelve lines that writes `text` on an element of `transitionEntries` sees the next `transitionLog` change. So the facade's data-only rule is still needed on `main`.
- CORE-17 says a refused request leaves no trace, and CORE-19 reports a refinement that lost its standing as an obligation: `sed -n 186p spec/core.md` and `sed -n 385p spec/core.md`.
- The member test of `no-authority-model` is "the erasure uses only legal transitions, each chosen by the claimant", and that of `guard-bypass-by-route` is "the bypass works in a single fixed order, through a form or a route that the guard's code never reads": `sed -n '73p;86p' docs/problem-classes.md`.
- The todos `state-claimant-rights` and `m1-law-scope-to-target` exist, the second with the class `guard-bypass-by-route`: `grep -n "^## state-claimant-rights\|^## m1-law-scope-to-target" docs/todo.md` prints `:297` and `:462`, and `sed -n 467p docs/todo.md` prints its class.
- The premises of the review of 2026-12-20, each checked before Norman was asked. The statements and definitions he reviewed are those of `75f5e26` (commit "feat(formal): prove MT-11 in Lean for runs without gating steps", pull request #113), and no later commit of the pull request changes `formal/`: checked before Norman was asked by `git log -- formal/` over the commits of the pull request after it, which listed none, and rerun after the merge as `git log 75f5e26..018283c -- formal/` on `main`, which lists none, `018283c` being the pull request's last commit on `main`. The premises of `pi_mt11_a` are those of MT-7 (1), with the universal tracked in `σ` and `B` and `B₀` boundaries of `σ`; `pi_mt11_b_enumeration` reads a domain that `σ` does not close as one not in `σ.closed`; and no theorem states that a `+` record can still put the universal in `Collision`: checked by the statement review against the claim's text, and by the `formal` check, which builds the modules.

## Consequences

It permits a deployment that splits the parties among the roles to run every transition that a lawful inquiry needs, ℝ → ℝ* included, through the facade. It excludes, against the claimant, every route that needs a gating kind: from any state the claimant reaches alone, and from any state in which the needed closure, cover or constraint is not already in place.

- **X5** and **X3** are closed against the claimant. X5 needs `Retract`, and X3 needs a `Declare` and a `Constrain` of a collapse.
- **X4**'s direct route is closed against the claimant: it holds neither a `Declare` nor `CloseDomain`, and a target declared at its request cannot be closed before `M1` admits a refinement into it. Three things remain: the registrar declaring and closing such a boundary on its own judgment, which CORE-21's assumption covers; a state in which the domain is already closed before the claimant's run; and the target residual of D5.
- **X1** and **X2** move but stay open. `M1` admits the refinement, and the narrowed universal then needs the registrar's closure or a checked theorem. The registrar judges whether the domain is exhaustive, not the criterion, so horizon (b) stays.
- [`audit-chosen-derived-erasure`](../design-review.md#audit-chosen-derived-erasure) narrows and stays open: its observation route now needs the observer, and its tracking lever stays with the claimant.
- [`kernel-meet-replacement`](../design-review.md#kernel-meet-replacement) and the over-blocking findings O1 and O2 are unchanged.
- The bare `InquiryEngine` keeps its behaviour: a deployment that uses it rather than the facade has no rights model, and CORE-21 says so. The oracle differential, the mutation runs and the `M1` tests keep driving it.
- In a deployment where one person holds both the claimant's and the observer's handles, the model gives attribution, not separation.

**What stays open**, each with its class:

- **The slot closure**, its own pull request after this one: a new kind `CloseSlot(D, u)`, which takes the alphabet from 18 kinds to 19, replaces the closure precondition and changes CORE-21's list of what it leaves outside `M1` and `M2`. Until it lands, the target residual is a stated limit of CORE-21. **Class:** [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route).
- **A link on the target itself** (residual (D) of the slot closure's design): `M1` (i) and CORE-16 look for links only on the source boundary and above it, so a law on the target is never seen. The change `m1-law-scope-to-target` closes it. **Class:** [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route).
- **The registrar's and the arbiter's own judgment**, and the choice of the criterion (horizon (b)), stay outside `M1` and `M2`, as CORE-21 states. No ledger row is added for them: no rule of the facade could close them.
- **The exploration property P4**, which takes random runs of the claimant alone from random reachable states, comes after `M1`'s second pull request.

**Reopen if:** a deployment needs a right granted or revoked during an inquiry; a case needs a right scoped to some boundaries only; a lawful refinement needs a target that the typed shape cannot express, such as one with two parents or with a native relation of its own; a legitimate scenario that the bare engine admits is refused under every split of its parties among the roles; MT-11 as stated fails to prove in Lean; a deployment must run party code in the facade's realm without frozen built-ins; or the slot closure or the change `m1-law-scope-to-target` is dropped, leaving its residual with no planned fix.

## Rules changed

None. The decision adds the claims CORE-21 and MT-11 and the facade, and changes no rule of `docs/rules/`.
