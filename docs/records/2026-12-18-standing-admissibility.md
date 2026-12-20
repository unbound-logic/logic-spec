# Re-read a refinement's admission checks in every later state, report the slot it answers, and check the sort of its universal

**Decided:** 2026-12-15 by Norman, in his answers to the manager session's questions on the time-of-check class, one for each gap below, and on the design that follows them (D1, D2), which the manager session relayed. The exact text of the claims this record adds, CORE-15 to CORE-20, the wording of CORE-4 and CORE-6 that his answer on default kinds changes, MT-10 and the glossary entry Standing Obligation: 2026-12-18 by Norman, in his answer 「照原文批准」 ("approved as written") to the wording batch that showed him that text, which the manager session relayed. The review of MT-10's Lean theorems, which raises MT-10 to `Proved`, and the wording of CORE-16 and MT-10 it changes: 2026-12-20 by Norman, in his answers to the manager session's questions on that review, which the manager session relayed.

## Context

A guard read once, at the time of check, and invalidated by a later transition is the class [`time-of-check-guard`](../problem-classes.md#time-of-check-guard). The register names the design that follows [`audit-m1-lawful-entailment-overblocking`](../design-review.md#audit-m1-lawful-entailment-overblocking) as its planned coverage, and names it for [`differential-blind-spot`](../problem-classes.md#differential-blind-spot) too.

The class audit built a matrix of the guards of `spec/core.md` §2 item 7, the state each reads and the later transitions that change that state, at `37325dd`. `spec/`, `src/` and `formal/` are unchanged between `37325dd` and `61b9c32`.

- **Guards audited:** every admission condition and refusal of the transitions of item 7, 47 guards. 44 were read from the spec by hand, and three more were found by instrumenting the kernel, one of them M2's refutation precondition. They include every condition of `RefineBoundary` (the pre-checks, M2, M1 (i)–(iv)), the registrations of item 4, `CloseDomain`, `Withdraw`, the admission of a recorded theorem (item 12) and reflection introduction.
- **State read:** for each guard, the parts of `Σ` it reads, derived mechanically by logging the kernel's reads of `Σ` on every test and generator sequence, then cross-checked against the spec read by hand.
- **Later transitions:** the 19 transitions of item 7, applied after each guard's check.
- **Outcomes:** each cell ends as proven unaffected; already re-checked or obligated (covers, collisions, the kept side of M1 (iv), theorem dependencies); time-of-check by intent, stated in the spec or decided by Norman; or a gap, reproduced in two orders against the kernel. The first three become the closed outcomes of a guard inventory test, which adds one more, for refusal sites no transition reaches, and an overlay for the meet replacement of [`kernel-meet-replacement`](../design-review.md#kernel-meet-replacement).
- **Who may make each transition** is recorded as unstated for all 19, and left to the todo `state-claimant-rights`.
- **Not covered:** the kernel-only meet replacement as a later transition of the audit, which its own row holds (the replay still reaches it for `RefineBoundary`'s checks); the authority model; the other metamorphic relations (todo `spec-adequacy-checks`); and guards outside item 7's transitions, such as evaluation itself, which is recomputed on every state and so has no time of check.

Every gap found has one shape. `RefineBoundary` admits a request once its check passes, and a later transition makes the same check fail. Nothing then reports it, except the kept side of M1 (iv) and a slot in `Collision`. Rerunning the same request on the final state gives the refusal that the other order gave.

| Check | Later transition |
|---|---|
| M1 (i) | an `Observe⁺` of a conditional or an alias; a `Constrain`; a meet above `B`; tracking |
| M1 (ii)/(iii), the kind of a handle on `⊤_B` | a `Declare` that makes an excised handle contingent |
| M1 (iii), a `Live +δ(u)` witness | a `Retract` of its ground; an `Observe⁻` refuting `u` |
| M1 (iv), `Live -δ(h)` on an excised handle | a `Retract`; a `Withdraw` of a collapse or an incompatibility |
| M2's precondition | (i), (ii): a `Retract` of the counterexample or of a derived counterexample's premise, a quarantine; (iii): the refinement's own tracking |
| a kind taken by default under a later meet | a `Declare` of a meet |

## Options

- **M1 (i)–(iv) and M2's precondition: re-check in every state and record an obligation when the check fails** (picked). The refinement stays recorded and keeps counting, flagged.
  - **Invalidate**: a refinement whose check fails stops counting. Rejected: no case among the 13 reproductions or the 161 refinements of the harness needs a refinement to stop counting, and the items a refinement tracks change statuses, so invalidating it changes more than the record.
  - **Time of check by intent**: state that the check is read once. Rejected for these checks, since nothing would report a refinement whose check now fails.
- **M2's precondition, case (iii)**, a refutation that the refinement's own tracking erases: left to [`audit-chosen-derived-erasure`](../design-review.md#audit-chosen-derived-erasure) (picked), since a re-check on a state that holds the refinement would refuse every refinement at once.
- **A default kind under a later meet:** write the reading of [`audit-m1-guard-bypasses`](../design-review.md#audit-m1-guard-bypasses) into CORE-4 and CORE-6 (picked), or reopen it so that a later meet can re-kind a default kind.
- **D1, [`audit-m1-indirect-overblocking`](../design-review.md#audit-m1-indirect-overblocking):**
  - **K**, keep its test, with a dated note whose own reopen list replaces its reopen clause 1 (picked). `audit-m1-lawful-entailment-overblocking` stays open on its structural question.
  - **O**, obligation only for the indirect half of M1 (i). Rejected: it breaks the refusal list of `audit-m1-lawful-entailment-overblocking`, and a flag would stand in for a refusal at admission.
  - **L**, provenance. It waits for the authority model.
- **D2, the differences no obligation marks:**
  - **By intent** (picked): a refused request is a verdict at its time of check, first come, first served, as CORE-5 already says of registration.
  - **A model of pending requests**: refused requests kept in `Σ` and re-checked. It is the only option that would flag them, and it is left as the reopen case.
- **The slot report:** report the provenance slot `(B', u[B'])` with the refinement and its obligations (picked). Rejected: any slot that some provenance DAG ties to an item the refinement tracks, which has no single answer and is option L; the counterfactual over `Σ ∖ r`, whose premise fails because `RefineBoundary` does not create `B'`, and which costs a full evaluation per refinement and per slot read; every slot on `B'`, since `B'` stands on its own `Declare`.
- **The sort check:** in this change (picked), or right after it. The other way out of the slot report's finding for a non-`∀`, a rule that finds the reader's slot for it, has no definition: `A(c)` names no domain to replace.

## Decision

Norman's answers, each the label he picked in the manager session's questions of 2026-12-15, which the manager session relayed:

- On M1 (i): 「每步重查，失敗就記 obligation (Recommended)」 ("re-check at every step, and record an obligation when it fails (recommended)").
- On M1 (ii), (iii) and (iv): 「跟〔M1 (i) 的問題〕用同一個機制 (Recommended)」 ("use the same mechanism as [the M1 (i) question] (recommended)"). His label named the M1 (i) question by the serial number the questions carried, which `no-serial-ids` keeps out of the tree; the brackets put its subject in its place.
- On M2's precondition: 「重查，記 obligation；(iii) 留給 dr:131 (Recommended)」 ("re-check and record an obligation; leave (iii) to dr:131 (recommended)"). dr:131 is [`audit-chosen-derived-erasure`](../design-review.md#audit-chosen-derived-erasure).
- On a default kind under a later meet: 「把 dr:105 的讀法寫進 core:80/113 (Recommended)」 ("write dr:105's reading into core:80/113 (recommended)"). dr:105 is [`audit-m1-guard-bypasses`](../design-review.md#audit-m1-guard-bypasses); core:80 and core:113 are the meet bullet of CORE-4 and the Domain Monotonicity bullet of CORE-6.
- D1: 「K：保留測試 (Recommended)」 ("K: keep the test (recommended)").
- D2: 「照設計本意，先到先處理 (Recommended)」 ("by the design's intent, first come, first served (recommended)").

With his D answers he was told that the M1 (i) question had said that the record of refinements decides no verdict directly, which holds only for the record read as a record (the premise on the record below), and that D2 meets the reopen condition of his M1 (i) answer, which only pending requests would remove.

**Standing admissibility (M1 (i)–(iv) and M2's precondition; CORE-16, CORE-19).**

- `Σ ∖ r` is `Σ` with every record of `r`'s request erased from the record of refinements. The archive of earlier stages is not rewritten.
- The standing verdict of a recorded refinement `r` is the verdict its recorded request gets on `Σ ∖ r` from the checks that admit a refinement: the pre-checks, the sort check among them, then M2, then M1 (i)–(iv).
- `Σ` holds the standing refinement obligation `(r, c)` whenever that verdict is the refusal `c`. It is computed from `Σ`, never stored, and clears in any state where the verdict is again none. The refinement stays recorded, and its narrowing and tracking keep their effect.
- It is read on `Σ ∖ r`, not on `Σ`, because admission turns the universal and each `δ(h)` into tracked items: in `test/mt7-non-erasure.test.ts` the universal is `Excluded` before an admission and `Open` right after it, so a re-check on `Σ` would refuse at once. A refinement's own tracking therefore never counts against it, which is case (iii) of M2's precondition, left to `audit-chosen-derived-erasure`.
- The re-check is the admission function itself, so every check of `RefineBoundary` is re-read in every state, a check added later included, and every later transition is covered, those the audit did not imagine included. Every other guard is classified by the guard inventory test and checked by running every pair of transitions in both orders within bounded scopes.
- Neither evaluation nor any guard reads a standing obligation, so the re-check cannot recurse into itself.

**Derived tracking (CORE-18).** The items an admitted refinement tracks become a function of its record and the current boundary registry: its universal, and `δ(h)` for every handle `h` of the current domain of its original boundary.

- Today they are appended at admission, so `Σ ∖ r` could not be computed from the record, and the kernel would need per-source counting, since its tracked set is keyed by item.
- At admission the tracked set is the same as today. It differs only after a `Declare` grows `Dom(⊤_B)` under a refinement of `⊤_B`: the new handle's instance is now tracked, as it would have been had the handle been there at admission.
- This answers the reopen condition "a guard's replay needs state the record cannot keep": nothing beyond the record and the current state is needed. The kernel's recorded refinement gains the original universal and the target relation, which it drops today.

**Keep the test of `audit-m1-indirect-overblocking` (D1).** This is the dated note of that row, which its status cell links; the row, decided on 2026-11-28, stays as written.

- Its first reopen clause, "a criterion that aliases the target passes", was met on 2026-12-15, the second time: `audit-m1-guard-bypasses` met it on 2026-11-30 and resolved it in place. The test is kept, as it was then.
- An alias observed after an admitted refinement no longer passes unnoticed: the refinement keeps counting, flagged with the standing obligation `M1-circular` (CORE-16, MT-10). The route is flagged, not closed, so the clause stays met in that order for good and would gate nothing.
- The clause is therefore replaced by this note's own reopen list. Reopen `audit-m1-indirect-overblocking` if the authority model provides a provenance distinction between a law and an alias; if `audit-m1-lawful-entailment-overblocking` finds a structural distinction between them; or if a ratified example needs a refinement mediated by a law. Case 2A's route through the field law is a candidate: if the todo `case-2a-grounding-steps` chooses that route for `worked-examples.md` §2, the flag lands on a ratified example.
- Its second clause, "the ratified refinements of worked-examples.md §1 and §2 are refused", stands as written.

**A refused request (D2; CORE-17).** A refused request is a verdict at its time of check, not a pending request. Two orders of the same transitions differ with no obligation when a later transition would let a refused request pass, when an obligation that marked a difference clears, or when two requests shut each other out. The last of these was reproduced with two cross-wired refinements, each erasing the other's derived refutation through tracking; its lever goes to option (a) of `audit-chosen-derived-erasure`. These differences are counted and listed by the exploration of the change that implements this record.

**The slot report (CORE-20).** A status that rests on a refinement with an obligation read clean: in the alias case of `audit-m1-lawful-entailment-overblocking`, `(B*, ∀A)` stays `Grounded`, and the obligation that marks the difference sits in a list apart from the slot. The provenance slot `(B', u[B'])`, the slot that M2 says carries `r`'s narrowing provenance, is reported with every record of `r` and every obligation against it, standing and M1 (iv)'s. The report changes no local status, no authority and no `Rev(B, A)`.

- `u[B']` is `u` with the domain of its outermost `∀` replaced by `B'`, its body and its domain constraint kept, compared up to the names of bound variables.
- **Limit.** The report is on `r`'s own universal only. A universal over `B'` that implies `u[B']`, or that `u[B']` implies, is a claim `r` did not answer. Such a reader exists: at `61b9c32`, in sort, `(B', ∀(x : B') A(x))` can go `Grounded` with no entry when `r`'s body is not `A(x)`. It is accepted as a limit until the target relation is tied to the body, a todo of the change that implements this record.
- **Reopen if** `(B', u[B'])` itself lacks an entry, or a case shows a reader taking the status of a slot on a boundary below `B'` for the answer to `r`'s counterexample.

**The sort check (CORE-15).** `RefineBoundary(B → B')` is refused with `M2-out-of-sort` unless its universal is a `∀` whose domain is `B`, by name, with or without a domain constraint. The check names the one admitted shape and refuses every other, and it comes after every other pre-check, so a request those refuse keeps its code. Its class is [`out-of-sort-input`](../problem-classes.md#out-of-sort-input).

- **Its findings,** at `61b9c32`, kernel and Lean agreeing:
  - M2 reads a refutation outside `Dom(B)`. A `∀` over `⊤_B` or over a boundary above `B`, and a universal that is no `∀`, are admitted on a counterexample outside `Dom(B)`, where the in-sort `∀(x : B) A(x)` of the same body is refused with `M2-not-refuted`.
  - M1 (iii) skips the target instance of a universal that is no `∀`: `A(c)` is admitted where the in-sort request is refused with `M1-unwitnessed-proxy`, and in the other order carries no standing obligation where the in-sort one does.
  - For a universal that is no `∀`, the provenance slot is not the slot a reader reads: in the alias case with `u = A(c)`, `(B_star, A(c))` carries the entry while `(B_star, ∀(x : B_star) A(x))` goes `Grounded` with none.
- **Why it lands with standing admissibility.** The check closes the first two findings by construction, and the third for every shape with no `∀` over `B'`: with every universal a `∀` over `B`, `u[B']` is always a `∀` over `B'`, the slot M2 names. The slot report has no other way to find the reader's slot for a universal that is no `∀`, since `A(c)` names no domain to replace. The check reads only the request, so its verdict is the same in every later state, and it adds no time-of-check question to the standing verdict. Landing it here changes the Lean model's refusals once, with MT-10's proofs. Against: the change grows, and the M2 and M1 (iii) findings are older than it.
- **What it does not close:** a refutation outside `Dom(B)` in sort, and a target relation other than the one refuted; a body that carries the criterion, each a todo of the change that implements this record; erasure by a refinement's own tracking (`audit-chosen-derived-erasure`); and the in-sort reader of `∀(x : B') A(x)` when the body is not `A(x)`, the limit of the slot report.
- **The domain is compared by name:** a `∀` over another boundary with the same domain is refused. Reopen if a case needs one.

**A default kind under a later meet (CORE-4, CORE-6).** A meet is refused when a refinement it infers would put a boundary that holds a handle structural below one that holds it contingent, and a sub-boundary that takes its handles by default takes their contingent status when it is declared. This is the reading `audit-m1-guard-bypasses` decided and tests; the text now says it.

**MT-10** states standing admissibility of the Lean model: the standing verdict at admission is none; after further transitions from a state that records no copy of it, it is the verdict of a rebuild without the refinement; for one swap with a transition other than a refinement, the three cases of the table above; with no standing obligation, the refinement meets M1 and M2 on `Σ ∖ r`; and two runs that differ only in where their refinements sit, the refinements in the same relative order, every step admitted in both, end in equal states. The kernel's agreement is tested, under premise P-refl.

**The review of MT-10's Lean theorems (2026-12-20).** Norman's answers, each the label he picked in the manager session's questions of 2026-12-20 on the statement review of MT-10's Lean theorems, which the manager session relayed:

- **The Lean statements and definitions:** 「看過，相符 (Recommended)」 ("reviewed, they match"). This covers the main theorems of MT-10, the definitions they use, the twelve examples that meet their premises, and the place of the slot-report theorems. MT-10 is raised to `Proved`. Its Proof names the slot-report theorems in a sentence of their own, as witnesses of CORE-20, not of MT-10, and CORE-20 stays `Tested`, since they state membership only and its "duplicates included" is not proved.
- **CORE-16's scope:** 「改條文，行為不變 (Recommended)」 ("change the text, behaviour unchanged"). A refinement's own tracking never counts against its standing verdict, while admitting a further copy of its request reads `Σ`, where that tracking does count. Admission keeps reading `Σ`, and no code changes.
- **The erasure in `Σ ∖ r`, and MT-10 (2) and (5):** 「三處都照改 (Recommended)」 ("change all three as written"). `Σ ∖ r` removes the erased records' tracking, while an item another source tracks stays tracked; MT-10 (2) runs from a state that records no copy of `r`; and MT-10 (5) keeps the refinements in the same relative order. Each is what the Lean theorems state.
- **MT-7's reading:** 「確認，文字不改 (Recommended)」 ("confirmed, text unchanged"). "Admitted by `M1 + M2`" in MT-7 means the full admission check, the refusals that precede M2 included, which is what MT-10 (4)'s Lean conclusion, MT-7's `M1M2Conditions`, states. MT-7's text does not change.

## Premises

The factual premises D1 and D2 rest on, each with the check that holds it. Every check ran before Norman was asked. The files named below are the design's notes and scratchpad reproductions, kept outside the tree.

- dr:83, `audit-m1-indirect-overblocking`, was decided on 2026-11-28 and made M1 (i)'s indirect half a directed, boundary-scoped reachability test; its first reopen clause, "a criterion that aliases the target passes", is met; dr:105, `audit-m1-guard-bypasses`, decided on 2026-11-30, met the same clause before and resolved it in place: checked by a subagent reading the ledger, by review r2, and by `git show 61b9c32:docs/design-review.md`.
- O2's refinement is refused when the field law comes first and admitted with no report when it comes after; an alias observed after the refinement leaves `(B*, ∀A)` `Grounded` with no report: checked by reproduction scripts run at `37325dd`, confirmed by a fresh reviewer.
- The refusal list of `audit-m1-lawful-entailment-overblocking` holds `repro-m1-indirect-overblocking`, `test_m1_indirect_reference_through_registered_links`, Case 2B Attempt 1 and the `Marked` case, and option O stops refusing the indirect ones: checked by reviews r1 and r2.
- Case 2A can be grounded through the field law observed after the refinement, or through `+Invertible(2)` and `CloseDomain(ℝ*)`: checked against the todo `case-2a-grounding-steps` in review r2.
- O1, the Latin-1 case, was not reproduced: checked by the reproduction scripts at `37325dd`.
- A request refused at its time of check is admitted after a later transition, and `Σ` keeps no trace of the refusal: checked by every gap's reverse order in the reproduction scripts, and by a reading of the kernel by a fresh reviewer.
- Two cross-wired refinements each erase the other's derived refutation through tracking, each order keeps a different one, and neither holds an obligation: checked by review r1's script, run at `37325dd`.
- CORE-5 already accepts order dependence for registration, "The order of registration can still decide what is registered": checked by `grep` of `spec/core.md` at `37325dd` and `61b9c32`.
- Option (a) of `audit-chosen-derived-erasure` would refuse both cross-wired refinements, because each erases a refutation of a tracked item: checked by review r2.
- The record of refinements decides no transition's verdict by being read as a record: the kernel reads it only for obligations and the archive; through the items it tracks it changes statuses, and so the verdicts of later refinements and theorem admissions and the handles that eigenvariable freshness reads: checked by a fresh reviewer's reading of `src/engine.ts` and `src/deduction.ts`, and by the coordinator's review.
- D2's statement that the unmarked differences all come from refused requests covers item 7's transitions; the kernel-only meet replacement adds unmarked differences of another kind, a theorem or a cover admitted before it and kept in force with no mark, which belong to `kernel-meet-replacement`: checked by a reproduction rerun on `src/` of `37325dd`, unchanged at `61b9c32`, and by the Homelab Manager's script at `61b9c32`.
- `RefineBoundary` does not create `B'`, so `B'` is in `Σ ∖ r`; in the alias case `(B_star, ∀A)` is `Grounded` in `Σ` and in `Σ ∖ r`; the kernel admits a universal that is no `∀` and a `∀` over `⊤_B`: checked by reading `src/engine.ts`, `formal/ULFormal/Pi/State.lean` and `formal/ULFormal/Pi/Refine.lean` at `61b9c32`, and by two reproduction scripts run there.
- The kernel and Lean check no sort of the universal; M2 admits a `∀` over `⊤_B` or a boundary above `B`, and a universal that is no `∀`, refuted on `B` only outside `Dom(B)`; M1 (iii) probes no target instance for a universal that is no `∀`; the provenance slot is not the reader's slot for a universal that is no `∀`, nor, in sort, for a body other than `A(x)`; M1 (i), M1 (ii) and the alias case read every shape alike: checked by a red-team subagent's eight scripts at `61b9c32`, five of them re-run with the same output, by the Homelab Manager's in-sort script at `61b9c32`, and by reading `src/engine.ts` and `formal/ULFormal/Pi/Refine.lean`.
- The premises of the review of 2026-12-20, each checked before Norman was asked. The statements and definitions he reviewed are those of `f60589f` (commit "feat: prove MT-10 in Lean, with the standing verdict of each refinement", pull request #111), and no later commit of the pull request changes `formal/`: checked before Norman was asked by `git log -- formal/` over the commits of the pull request after it, which listed none, and rerun after the merge as `git log f60589f..db39c04 -- formal/` on `main`, which lists none, `db39c04` being the pull request's last commit on `main`. Only `pi_mt10_admission` has an admission premise, (1)'s: it assumes `m1m2 σ r = true`; the theorems of (3), (4) and (5) have none, so they state more than the claim, and the twelve examples meet their premises: checked by the statement review against the claim's text, and by the `formal` check, which builds the modules. The slot-report theorems state membership in the slot report only, so CORE-20's "duplicates included" is not stated in Lean: checked by reading `mem_narrowingProvenance` in `formal/ULFormal/Pi/MT10.lean`. Lean's `Σ ∖ r` filters the record list only, so an item another record or another source tracks stays tracked; `pi_mt10_run` assumes a state with no copy of `r`; and `pi_mt10_permute` assumes the refinements in the same order: checked by reading `State.unrefine` in `formal/ULFormal/Pi/Refine.lean` and the theorems' hypotheses. MT-7's Lean conclusion `M1M2Conditions` holds the refusals that precede M2, the sort check among them: checked by reading `formal/ULFormal/Pi/MT7.lean`, which defines it.

## Consequences

The checks of `RefineBoundary` hold in every state, not only at admission, and a refinement whose check now fails is reported with the slot it answers. The re-check costs a re-run of the admission checks per recorded refinement each time the obligations are read; ordinary transitions pay nothing until then.

The spec claims of this record are `Decided`: the kernel and the Lean model do not yet meet them. The change that implements them raises CORE-15 to CORE-20 to `Tested` once their tests exist, and MT-10 to `Proved` once its Lean theorems are reviewed. Derived tracking changes which items are tracked after `Dom(⊤_B)` grows, and under K, O2 and Case 2A's route through the law are flagged in the order where they pass cleanly today.

A drift found on the way is corrected here, since the row it is in was decided before 2026-12-13 and stays as written: the resolution of [`audit-theorem-dependency-gaps`](../design-review.md#audit-theorem-dependency-gaps) says that a recorded theorem names "the constraints its derivation uses, covers included", while the `Theorem` row of `spec/core.md` §5 item 14, which that row's commits wrote, and the kernel name, of the constraints, only the covers it uses, beside the base observations it names and the grounds it requires. The row's status cell links this paragraph's record; its decision is unchanged.

What stays open: a request refused at its time of check leaves no trace; erasure by a refinement's own tracking stays with `audit-chosen-derived-erasure`; the meet replacement's effect on recorded theorems and covers stays with `kernel-meet-replacement`; the in-sort reader of a body other than `A(x)` is the slot report's limit; and a guard other than `RefineBoundary`'s whose outcome is wrong and whose counterexample needs a longer run than the exploration's bounds is not caught.

**Reopen if:** a case needs a refinement to stop counting, not only to be flagged; the re-check costs too much on the runners; a guard's re-check needs state the record cannot keep; a use case needs a request to wait for its guard, or `audit-chosen-derived-erasure` is decided without its option (a), so that the tracking lever of two requests that shut each other out stays open; a use case needs a later meet to re-kind a default kind; `(B', u[B'])` itself lacks an entry, or a case shows a reader taking the status of a slot on a boundary below `B'` for the answer to `r`'s counterexample; or a case needs a `∀` over another boundary with the same domain as `B`.

## Rules changed

None. The claims added and reworded are claims of `spec/` and an entry of `docs/glossary.md`, not rules of `docs/rules/`.
