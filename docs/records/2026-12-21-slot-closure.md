# Close a refinement target slot by slot, with a new kind CloseSlot

**Decided:** 2026-12-20 by Norman, in his answers on the follow-ups to D5 that [`2026-12-19-transition-rights`](2026-12-19-transition-rights.md) records: a refinement target is closed slot by slot, through a new kind `CloseSlot(D, u)`; the facade grants a slot closure whatever the refinement's current standing; and a link on the target itself is a separate `M1` change. The repair of MT-1 (2) by a slot disjunct, and the rule that this change rewrites every landed text that states the target residual: 2026-12-20 by the unbound-logic manager session, each as the design picked it. The design of the slot closure: approved on 2026-12-20 by the homelab coordinator, after its review. The exact text this record adds to `spec/core.md`, `spec/metatheory.md` and the normative files: 2026-12-21 by Norman, in his answers to the questions the manager session relayed. The Lean statements and definitions it changes: 2026-12-21 by Norman, in his review under `lean-theorem-behind-proof` (a).

## Context

Under D5 (a′) of [`2026-12-19-transition-rights`](2026-12-19-transition-rights.md), the facade refuses `close-domain` on a refinement target until an admitted `RefineBoundary` into it is on record. Once any refinement into a target `T` is admitted, closing `T` grounds every universal over `T`, including one whose own refinement `M1` refused. CORE-21 item 5 states this target residual as a limit. Its class is [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route): the route is closing the target, which `M1`'s guards never read (item 8 of that record). On 2026-12-20 Norman chose to close the target slot by slot. This record states how: the kind, its gate in `Π(Σ)`, its entry refusals, its place in the modes, and the facade's policy.

## Options

**S1. A new kind `CloseSlot(D, u)` (chosen).** The kind `close-slot` licenses the enumerative grounding of one universal `u` over `D`, and nothing else.

- The authority model is keyed by kind: `RIGHTS`, `GATING`, the transition log's kinds, `MODE_RESTRICTIONS` and MT-11's excluded set. A separate kind makes "refuse the full closure of a target" and "allow a slot closure" two entries of total tables.
- Every total table keyed by `TransitionKind` or `ConstraintKind` (a `Record`, such as `RIGHTS`, `GATING` and `WITHDRAW_KIND`), and every Lean case split on `Step`, `Label` or `Constraint` that names each constructor, fails to compile until it names the new kind. A partial table, a Lean case split with a wildcard arm and the `switch` statements do not, so `withdraw`'s switch on the constraint kind gains an exhaustive `default`.
- The existing closure keeps its type: the engine's closures, the stage's and `PiInput`'s `closedDomains`, the Lean `closed`, and the lists of the oracle and the bridge. Slot closures live in new fields, so a state with none evaluates exactly as before.
- The log and the archive name the slot that each `CloseSlot` answered.

*S2. `CloseDomain(D)` with an optional slot.* It is rejected: it keeps 18 kinds, but an absent slot is exactly the full closure, so a branch that forgets the check grants the full closure, default-allow by omission. Every table and every reader of `closed` would treat a slot closure as a full one until changed. The kind count is not a property worth buying with a default-allow branch.

*S3. Gate the slot closure on the refinement's current standing.* It is rejected: CORE-19 says that no guard of item 7 reads the standing obligations, and the gate would decide the open row [`audit-m1-lawful-entailment-overblocking`](../design-review.md#audit-m1-lawful-entailment-overblocking) by fiat. Norman decided this on 2026-12-20.

*S4. Widen `M1` (i)'s scope to the target in this change.* It is rejected here: it changes `M1`'s code and MT-7's proved statement, so it is its own `M1` change, the todo `m1-law-scope-to-target`, with its own design and review. Norman decided this on 2026-12-20.

*S5. Refuse `CloseSlot` over an empty `Dom(D)`, instead of the slot disjunct in MT-1 (2).* It is rejected: `piOn_premise_free_of_nonVacuous` is stated for every state, so an entry refusal would not spare its statement a change, and `CloseSlot` would treat an empty domain differently from `CloseDomain`, which the kernel accepts over an empty `Dom(D)` and, of the declared boundaries, refuses only `⊥_B` (G22).

*S6. Let a slot closure gate the dual `-∃` too.* It is rejected for now, as default-deny: what a slot closure does not name stays refused. A later decision can add the dual without breaking anything, since it only adds rule instances.

## Decision

Norman's answers of 2026-12-20, as [`2026-12-19-transition-rights`](2026-12-19-transition-rights.md) records them, verbatim:

- The slot closure: 「Slot closure (Recommended)」.
- The order of a slot closure against a lost standing: 「接受並寫明 (Recommended)」.
- The link on the target itself: 「另開 M1 變更 (Recommended)」.

The manager session's answer of 2026-12-20, verbatim: "Q1 and Q2: go with your picks. The authority-model PR writes guard-bypass-by-route in §10. S's PR rewrites every landed text that states the residual."

Norman's answers of 2026-12-21 on the exact text, verbatim:

- On the text this record adds to `spec/core.md` and `spec/metatheory.md`: 「照檔案逐字核准 (Recommended)」.
- On this record, the ledger line, the glossary entries and the oracle readings: 「照檔案逐字核准 (Recommended)」.
- On the eleven choices that text left open, each by its recommended option: 「全部照建議 (Recommended)」.

In English: 「接受並寫明」 is "accept it and state it", 「另開 M1 變更」 is "open a separate M1 change", 「照檔案逐字核准」 is "approve it word for word as the file has it", and 「全部照建議」 is "all as recommended". "(Recommended)" marks the option the manager session recommended. "S" is this change, and "§10" is the design's section that the authority-model pull request landed in that record.

What is decided, in short:

1. **The kind.** `CloseSlot(D, u)`, the kind `close-slot`, joins `CloseDomain(D)` in sub-item 5 of item 7, so the alphabet grows from 18 kinds to 19 and item 7 still numbers seven transitions. A slot closure is a closure for `Withdraw` (`withdraw-closure`), for the side conditions of item 14 and for MT-6. Its universal `u` is the key of its gate, not a tracked item.
2. **The gate.** Enumerative `+∀(x : D) A(x)` holds when `D ≠ ⊥_B` and either `CloseDomain(D)` is witnessed or a `CloseSlot(D, u)` is witnessed whose `u` is that item, with its domain constraint if any, up to the names of bound variables. Nothing else is gated by a slot closure: `-∃` and the `∃` exclusion keep `CloseDomain(D)` alone.
3. **MT-1 (2).** A slot closure over an empty `Dom(D)`, `D ≠ ⊥_B`, makes the `∀` generic instance premise-free, so the premise-free sources of MT-1 (2) gain the slot closure, in its text and in the Lean `FactSource.vacuousAll`.
4. **The entry refusals.** `CloseSlot(D, u)` is refused before it spends an identifier or starts a stage when `D` is `⊥_B` or undeclared, when `u` is not a `∀` whose domain is `D` by name, or when `u` names, at any depth, a boundary not declared in `𝔅(Σ)`. `UL-Core` puts no provenance precondition on it.
5. **The modes.** `monotoneOnly` refuses a `Declare` that would invalidate a closure or a slot closure. UL-Classical's (C3) does not count a slot closure: (C7) would give classical values to every quantified item over `D`, where a slot closure licenses one `+u`.
6. **The facade.** This paragraph replaces item 4's closure precondition:

   > **Closing a refinement target (kernel-checked in the facade).** The registrar never closes a refinement target's whole domain: `close-domain` on a boundary marked as a refinement target is refused, whatever the record holds. It closes the target slot by slot: `close-slot(T, X)` is allowed only when the engine's record holds an admitted `RefineBoundary` whose provenance slot (CORE-20) is `(T, X)`, compared up to the names of bound variables, that was asked from the parent `T` was declared with, and `X` is `∀(x : T) R(t̄)`, with no domain constraint and a body that is one atom of that refinement's target relation `R`.
   > - A universal over `T` that no such refinement answers, whether refused, asked only from a higher boundary, renamed or never requested, gets no enumeration over `T`. This is an allowlist of admitted slots, not a denylist, so a renamed claim has nothing to match.
   > - M1 (i) looks for links on the boundary a refinement is asked from and above. Asking from the parent puts every strict ancestor of `T` in scope. A link on `T` itself, a law, an incompatibility or one step of a chain, is outside M1 (i)'s scope, so this paragraph does not cover a narrowing that such a link makes circular (CORE-21 item 5).
   > - `close-slot` on a boundary that is not a refinement target is refused. The registrar closes such a boundary whole, on its own judgment.
   > - The slot's body is the relation M1 (i) judged and nothing more. A compound body or a domain constraint can name a relation that M1 (i) never judged, so its slot is not closable, though M1 admitted the refinement.
   > - If M1 refuses every refinement into the target, no slot of it is closable. Its narrowed universal stays `Open` over `T` unless a checked theorem grounds it.
   > - Covers are not gated.
   > - Both guard outcomes are `monotone`. The target mark is set at declaration and never cleared, and the record only grows. The facade grants and keeps a slot closure whatever the refinement's current standing: a slot closure unlocked by a refinement that later loses standing stays, and a refinement admitted at request time whose standing has since turned to a refusal still unlocks its slot. M1 reports the refinement's standing obligation beside the slot.
   > - The record names the slot the guards checked.

7. **Standing.** By Norman's answer, CORE-19 stays: `close-slot` reads no current standing, and nothing gates a slot closure on standing.
8. **The classes.** The target residual stays [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route), item 8 of [`2026-12-19-transition-rights`](2026-12-19-transition-rights.md). The entry refusals of point 4 are [`out-of-sort-input`](../problem-classes.md#out-of-sort-input). A slot closure against a refinement that loses standing is [`time-of-check-guard`](../problem-classes.md#time-of-check-guard), the order route of `audit-m1-lawful-entailment-overblocking`. MT-1 (2)'s old text is [`statement-overclaims`](../problem-classes.md#statement-overclaims), and a `withdraw` switch with no exhaustive case is [`vacuous-evidence`](../problem-classes.md#vacuous-evidence).
9. **What it supersedes**, in [`2026-12-19-transition-rights`](2026-12-19-transition-rights.md), which is not amended: D5's rationale for (a′) that "it needs no new kind", while (a′)'s typed target and `M1`'s unchanged `RefineBoundary` stay; item 1, whose registrar also holds `CloseSlot`; item 4's closure precondition, which point 6 replaces; and the entry "The slot closure" of its "What stays open". Its item 8 stays true.

**Scope.** This record covers the kind `CloseSlot`, its text in `spec/core.md` and `spec/metatheory.md`, its gate in the kernel, the oracle and the Lean model, the Lean statements and definitions that change with it, and the facade's policy. It does not cover the change `m1-law-scope-to-target`, or a gate on the dual `-∃`.

## Premises

Each premise was checked on `main` at `6094b6a` on 2026-12-21, by the command named.

- `TRANSITION_SOURCES` lists 18 transition kinds: `sed -n 19,41p src/transitions.ts | grep -cE '^  ("[a-z-]+"|retract):'` prints 18.
- The kernel grounds enumerative `+∀` only on a closed domain other than `⊥_B`: `sed -n 2746p src/engine.ts` prints `const closed = item.domain !== BOT_BOUNDARY && input.closedDomains.has(item.domain);`.
- Of the declared boundaries, the kernel refuses `CloseDomain` on `⊥_B` alone, and it accepts an empty domain: `sed -n 1236,1240p src/engine.ts` shows `G22` as the only guard before the handles are read.
- The facade marks a target when it declares it and never clears the mark, and its closure precondition reads that mark: `grep -n "#targets\|#refined" src/governed.ts` shows the fields at `:129` and `:131`, writes at `:215` and `:259`, the check at `:238`, and no `delete`.
- The record of admitted refinements only grows: `grep -n "#refinements" src/engine.ts` shows the engine's field at `:719`, read at `:1080` and `:2068` and written only by the `push` at `:1420`; the lines `:353`, `:362`, `:526` and `:551` belong to `EvaluationSnapshot`, another class.
- `narrowingProvenanceOf` returns the admitted refinements into a boundary whose universal matches up to the names of bound variables, each with its request and current standing: `sed -n 548,560p src/engine.ts`.
- `M1` (i) looks for links only on the boundary a refinement is asked from and above: `sed -n 1578p src/engine.ts` passes `req.fromBoundary`, and `sed -n 1971p src/engine.ts` keeps the boundaries that `boundary` refines.
- The switch of `withdraw` on the constraint kind has no `default`: `sed -n 1299,1316p src/engine.ts | grep -c default` prints 0.
- CORE-21 item 3 states the precondition this record replaces, and CORE-19 says no guard of item 7 reads the standing obligations: `sed -n 192p spec/core.md` and `sed -n 407p spec/core.md`.
- The member tests of the classes of point 8: `sed -n '19p;28p;86p;95p;135p' docs/problem-classes.md` prints those of `time-of-check-guard`, `statement-overclaims`, `guard-bypass-by-route`, `out-of-sort-input` and `vacuous-evidence`.
- The todo `m1-law-scope-to-target` exists: `grep -n "^## m1-law-scope-to-target" docs/todo.md` prints `:454`.

## Consequences

It permits the registrar to close a refinement target for exactly the universals `M1` admitted into it, one slot at a time, each slot named in the log. It excludes, through the facade, any enumeration over a target for a universal that no admitted refinement asked from the target's parent answers with one atom of its target relation: a refused, renamed, compound, domain-constrained or never-requested universal, or one asked only from a higher boundary. Under `UL-Core`, a state with no slot closure evaluates as before.

- The target residual of D5 is closed, except for a link on the target itself.
- MT-1 (2)'s statement changes, and with it the Lean statements and definitions that `lean-theorem-behind-proof` brings to Norman's review.
- A boundary that is not a refinement target gets no slot closure through the facade: the registrar closes it whole, on its own judgment.

**What stays open**, each with its class:

- **A refinement that loses standing, before or after its slot is closed.** Its slot stays closed, or can still be closed, and its universal can still be `Grounded` by enumeration over the target; CORE-16 marks the refinement and CORE-20 shows the obligation beside the slot. **Class:** [`time-of-check-guard`](../problem-classes.md#time-of-check-guard), the order route of `audit-m1-lawful-entailment-overblocking`.
- **A link on the target itself**, which `M1` (i) and CORE-16 never see. The change `m1-law-scope-to-target` closes it. **Class:** [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route).
- **The generators draw no observation on a refinement target**, so the differential does not exercise the slot gate over a target: the todo `generator-target-observations`. **Class:** [`differential-blind-spot`](../problem-classes.md#differential-blind-spot).
- **A bound test name says "slot closure" for the closure of the slot report**: the todo `slot-report-test-name`. **Class:** [`spec-underspecified`](../problem-classes.md#spec-underspecified).
- **Stated limits**, which no rule of the facade could close and which add no ledger row: an unrefuted universal over a target has no slot to close, and is not over-blocking unless a target's closure is ruled to ground it; the registrar's own-judgment boundaries stay under CORE-21's assumption; a checked theorem can still derive a consequence of an admitted slot through an observed law, the question of `audit-m1-lawful-entailment-overblocking`; a refinement with a compound body or a domain constraint cannot be slot-closed; and `UL-Classical` refuses an item that quantifies over a refinement target.

**Reopen if:** a lawful refinement needs a slot with a compound body or a domain constraint; `M1` comes to judge every relation of a body; a case needs a slot closure to gate the dual `-∃`; a target's closure is ruled to ground an unrefuted universal; `audit-m1-lawful-entailment-overblocking` is decided in a way that reads standing; or the change `m1-law-scope-to-target` is dropped.

## Rules changed

None. The decision adds the kind `CloseSlot` to `UL-Core`'s text, the kernel and the facade, and changes no rule of `docs/rules/`.
