# Claim status

How each claim of the specification states its evidence: the claim status ladder, the identifiers of claims and the tests bound to them, and when a Lean theorem stands behind a claim's `Proof:`.

## claim-status-ladder

**Every specification claim carries exactly one label of the claim status ladder.**

**Status:** active
**Check:** `npm run spec-guard:claims`; unchecked: that no label claims more evidence than exists

Mark every specification claim with exactly one label from the ladder below. Each label implies the one before it, and no label may claim more evidence than exists:

- **`[Exploratory]`** — a tentative hypothesis under debate.
- **`[Decided]`** — ratified by the maintainer for the specification.
- **`[Tested]`** — decided and exercised by a behavioral test bound to the claim.
- **`[Proved]`** — tested and backed by a written proof that the maintainer has reviewed, cited by `Proof:` in the claim's own text (not in a nested item, which counts as a separate claim).

## definitions-top-at-tested

**A definition is labelled at most Tested.**

**Status:** active
**Check:** unchecked: review of each definition's label

Definitions top out at `[Tested]`, since a definition has nothing to prove.

## no-exploratory-as-axiom

**No exploratory remark is treated as settled, and no named test as a proof.**

**Status:** active
**Check:** unchecked: review

Never silently treat an exploratory remark as a settled axiom or specification rule, and never present a named test as a proof.

## claim-identifiers-stable

**Every claim carries a stable identifier, and claims are cited by it.**

**Status:** active
**Check:** dev-method `no-serial-ids`; unchecked: that every claim carries an identifier and is cited by it rather than by position, and that an identifier never changes

Every claim carries a stable identifier at the start of its title: `CORE-n` in `spec/core.md`, `MT-n` in `spec/metatheory.md`, `WE-n` in `spec/worked-examples.md`. An identifier never changes when items are reordered or relabelled, and a new claim takes the next free number; cite claims by identifier rather than by position.

## assert-count-binds-tests

**Each assert-count binding names a test of its claim alone.**

**Status:** active
**Check:** `npm run spec-guard`; `npm run spec-guard:prove`; unchecked: whether a test bundles parts of separate claims

Each `@assert-count` binding names a test that exercises its claim; a test that bundles separate parts for different claims is split along those parts.

## label-every-claim

**Every claim in a repository document is labelled with its ladder status.**

**Status:** active
**Check:** `npm run spec-guard:claims`; unchecked: documents outside `spec/`

Label every claim in a repository document with its ladder status ([`claim-status-ladder`](claim-status.md#claim-status-ladder)) so readers never mistake tentative hypotheses for settled specification, or tested behavior for proved results.

## lean-theorem-behind-proof

**A Lean theorem stands behind a claim's Proof only when four conditions hold.**

**Status:** active
**Check:** `npm run spec-guard:prove`; job `formal` of `.github/workflows/formal.yml`; unchecked: condition a, the maintainer's review of each statement, and condition d, the wording of each Proof line

A Lean theorem stands behind `Proof:` in a claim only when all four of these hold: (a) the maintainer has reviewed the Lean statement and the definitions it uses and found that they match the claim; (b) the `formal` check passes, so no declaration depends on an axiom beyond `propext` and `Quot.sound`; (c) the theorems stay checked after the review: the `Proof:` names each module and its theorems; the claim binds each of them, and each `nonvacuous_*` example that meets a premise of one, with an `@assert-count` on the `.lean` file of `formal/` that declares it (for instance `symbol="theorem pi_mt1_collision_free"`), so that renaming or deleting one fails `npm run verify`; the required `formal` check rechecks their axioms and examples on every pull request's head; and a change of their statements changes `formal/`, a code-owner file, so it needs the maintainer's approval; the commit at which the maintainer reviewed them is only a record, and it is the commit at which the theorems landed, not the commit that cites them; (d) the `Proof:` states that the translation's agreement with item 14 is tested by the three-way comparison (`test/formal/lean-pi.ts`), not proved.
