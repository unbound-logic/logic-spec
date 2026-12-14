# Report each collision as a settled or a possible conflict

**Decided:** 2026-12-12 by Norman, 「全部照建議」 ("all as recommended") on the manager session's review of the well-founded over-report, which the manager session relayed; on 2026-12-14 he said to start the work.

## Context

CORE-14 (`spec/core.md` §5 item 14, Reporting) reads `Π(Σ)` in its well-founded model `M` and puts `(B, A)` in `Collision` when `coll(B, A)` is true or undefined in `M`, "so a possible conflict is never hidden". It calls the undefined case a possible conflict, and notes that some possible conflicts are had by no two-valued model of `Π(Σ)`. [`audit-wfs-collision-over-report`](../design-review.md#audit-wfs-collision-over-report), decided by Norman on 2026-11-30, kept that reading. It rejected reading `Π(Σ)` by its stable models, and clearing an undefined `coll` that every stable model makes false.

On 2026-12-12 Norman asked the manager session to review that decision again. The review found the following:

- **Nothing reported tells the two cases apart.** The local status, the authority of each record and the revision obligation `Rev(B, A)` are the same for a slot whose `coll` is true and for one whose `coll` is undefined. This holds in the kernel (`src/engine.ts`) and in the oracle (`test/oracle/pi-sigma.ts`).
- **The authority of the records separates them only in part.**
  - When `coll(B, A)` is true, `obs(B, A)` is true, so every present record of `(B, A)` is `Quarantined`.
  - Conversely, an `Undetermined` record lies on a slot whose `coll` is not true.
  - A slot whose present records are all `Quarantined` may hold either. With the generator of `ea3bde9`, the undetermined suite of the differential states (`test/differential-states.ts`, its default seeds) holds 11 slots whose `coll` is undefined and whose present records, at least one, are all `Quarantined`.
- **The Lean evaluator already prints the value.** `pieval` already prints `coll(B, A)` for each slot, so the kind of a conflict can be compared with Lean without changing `formal/`.

## Options

- **(a) Report the kind of each collision by `coll(B, A)`.** A collision is a settled conflict when `coll(B, A)` is true in `M`, and a possible conflict when it is undefined. The kernel and the oracle each give the kind for a slot, and the comparisons with each other and with Lean check it. Chosen.
- **(b) Leave the kind unreported.** Rejected: a reader of the report cannot tell a conflict that `M` settles from one that `M` leaves open. Without the kind, "never hidden" holds only for the collision as a whole, not for the fact that the conflict is only possible.
- **(c) Read the kind from the authority of the records.** Rejected: authority separates the two kinds only in part, since a slot whose present records are all `Quarantined` may hold either.
- **(d) Also name the items of the cycle that leaves `coll` undefined.** Not part of this choice. Norman's choice left it out, and the review had proposed the kind alone. Naming the items would add to the report a cycle of the ground program, which nothing reports today.
- **(e) Decide what `M` leaves undefined.** The review weighed several ways: a search for two-valued models over the undefined components, other three-valued or argumentation semantics, pruning the tracked items, and dropping rules from the program's lower layer. It recommended none. Each would change which slots are in `Collision`, and so reopen `audit-wfs-collision-over-report`, while this choice keeps that reading and adds a report.

## Decision

Option (a):

- **The spec.** CORE-14 says that a `(B, A)` in `Collision` holds a **settled conflict** when `coll(B, A)` is true in `M`, and a **possible conflict** when `coll(B, A)` is undefined in `M`.
- **The kernel** gives the kind of a slot through `EvaluationSnapshot.conflictOf(B, A)`. It returns `"settled"`, `"possible"`, or `null` when `(B, A)` is not in `Collision`.
- **The oracle** gives the kind as the field `conflict` of each row, computed from its own `coll`.
- **The comparisons.**
  - The differential suites compare the kernel and the oracle on the kind for every slot.
  - `test/formal/lean-pi.ts` compares both with the `coll` that `pieval` prints.
- **The bound test.** `test_a_collision_holds_a_settled_or_a_possible_conflict`, bound under CORE-14, shows both kinds:
  - a settled conflict, from `+P(b)` and `-P(b)` observed on one boundary;
  - the possible conflicts of [`repro-tracked-universal-changes-slot`](../design-review.md#repro-tracked-universal-changes-slot).

What this permits:
- A reader, or a later rule, can tell a conflict that `M` settles from one that `M` leaves open.
- Kernel, oracle and Lean can be checked to agree on which is which.

What this excludes:
- The kind is not a local status. It changes no local status, no authority, no `Rev(B, A)` and no rule of `Π(Σ)`.
- No Lean proof changes.
- No diagnostic names the items of an undefined cycle.

## Consequences

- **What a collision still carries.** A possible conflict still reads `Collision` and still carries `Rev(B, A)`, so it stays visible as `audit-wfs-collision-over-report` decided, and it is now told apart from a settled one.
- **What "possible" means.** "Possible" names a value of `M`: `coll(B, A)` is undefined. It does not mean that some two-valued model of `Π(Σ)` has the conflict. Some possible conflicts are had by no two-valued model, as [`repro-tracked-universal-changes-slot`](../design-review.md#repro-tracked-universal-changes-slot) and [`repro-cycle-without-quantifier`](../design-review.md#repro-cycle-without-quantifier) show. "Settled" means that `coll(B, A)` is true in `M`, and so in every stable model that `Π(Σ)` has, since each stable model of a normal program extends its well-founded model.
- **The ledger row.** [`audit-wfs-collision-over-report`](../design-review.md#audit-wfs-collision-over-report) recorded its decision before 2026-12-13, so it stays the record of that decision. This record keeps that decision and changes none of it: what is in `Collision`, its local status, its authority and its obligation are as the row decided. It adds a report of the kind on top. As [`decision-home`](../rules/project-records.md#decision-home) routes a later change to such a row, the row's status cell links this record.
- **The rest of the same answer.** It also chose two items that this record does not carry:
  - a design check, kept outside this repository, of which items are tracked at each history;
  - the todo [`replay-lean-in-checkers`](../todo.md#replay-lean-in-checkers).

**Reopen if:**
- a state where the kernel, the oracle and Lean disagree on the kind of a conflict;
- a rule or a transition that has to treat a settled conflict and a possible one differently;
- `audit-wfs-collision-over-report` reopens for a reading that decides what `M` leaves undefined.

## Rules changed

None. CORE-14 is a claim of `spec/`, not a rule of `docs/rules/`.
