# Lean proofs

How the Lean proofs of `formal/` are built and checked: the package, its foundations and its toolchain, and the engineering rules that every Lean proof a change adds follows. When a Lean theorem stands behind a claim's `Proof:` is [`lean-theorem-behind-proof`](claim-status.md#lean-theorem-behind-proof).

## lean-in-formal-package

**The Lean code lives in formal/, a Lake package with a pinned toolchain.**

**Status:** active
**Check:** job `formal` of `.github/workflows/formal.yml`

The Lean code lives in `formal/` of this repository, a Lake package whose toolchain `formal/lean-toolchain` pins (Lean 4.36.0), so that a change of the specification and the change of its proofs can travel in one pull request.

## lean-core-axioms-only

**Lean's core library only, and no axiom beyond propext and Quot.sound.**

**Status:** active
**Check:** job `formal` of `.github/workflows/formal.yml`

Lean's core library only, the libraries that come with the toolchain: no Mathlib and no other package. No declaration of the package may depend on an axiom beyond `propext` and `Quot.sound`: not `sorryAx` (an unfinished proof), not `Classical.choice` (and with it excluded middle, so that every case split is decided by a computation), and not the trust in the compiler that `native_decide` adds.

## lean-toolchain-pinned

**The workflow builds every change with the pinned Lean release, checked by its digest.**

**Status:** active
**Check:** job `formal` of `.github/workflows/formal.yml`

The full build and the axiom check run on GitHub's runners.

The workflow runs on every pull request and every push to `main` with no `paths:` filter, so that its check `formal` can be required; it is a required check of `main` from 2026-11-29, by the maintainer's decision ([`required-checks`](merge-flow.md#required-checks)). It installs the Lean release that `formal/lean-toolchain` names by downloading it from GitHub and checking the SHA-256 that GitHub publishes for it, and fails when the workflow's pinned version and `formal/lean-toolchain` differ.

## lean-executable-evaluation

**Evaluation is an executable def, and the theorems are about it.**

**Status:** active
**Check:** unchecked: review of the Lean statements

Evaluation is an executable `def`, and the theorems are about that function, not only about a `Prop` relation beside it;

## lean-axiom-check

**The workflow checks the axioms of every declaration and refuses hidden examples.**

**Status:** active
**Check:** job `formal` of `.github/workflows/formal.yml`

The workflow prints `#print axioms` for each core theorem and fails when a declaration of the package depends on an axiom beyond `propext` and `Quot.sound` (`formal/scripts/AxiomCheck.lean`, which checks every other declaration of the package as well, so a theorem left off its list is still checked), and from 2026-12-06 fails on a source file of the package that holds an anonymous `example`, which Lean checks and then drops, so that no axiom check or binding could see it, or the words of an unfinished proof, of a proof that trusts the compiler or of code run while elaborating (`#check_sources`, [`audit-lean-anonymous-examples`](../design-review.md#audit-lean-anonymous-examples));

## lean-nonvacuous-premises

**Each theorem with a premise comes with a concrete program that meets it.**

**Status:** active
**Check:** `npm run spec-guard:prove`; unchecked: that each new theorem with a premise has its example line, and that each example meets its premise non-trivially

Each theorem with a premise comes with a concrete program that satisfies the premise non-trivially, so that no premise is vacuous;

## lean-binder-encoding

**Binders are encoded locally nameless or as well-scoped indices, behind a BoundaryAlgebra interface.**

**Status:** active
**Check:** unchecked: review

From phase 2, binders are encoded locally nameless or as well-scoped De Bruijn indices, and the boundary algebra stands behind a `BoundaryAlgebra` interface; an encoding chosen for the prover never changes the specification's semantics, and the translation carries the burden of matching it.
