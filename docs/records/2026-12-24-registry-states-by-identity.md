# Know a registry's state by its identity: an inquiry refuses a registry put back behind the state it read

**Decided:** 2026-12-24 by Norman, 「逐字核准，開 PR (Recommended)」 ("approve word for word, open the pull request"). The defects it closes are of the classes [`key-not-injective`](../problem-classes.md#key-not-injective) (the count of edits) and [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route) (the three other routes).

## Context

An inquiry holds the caller's boundary system by reference. Before each transition and evaluation it compared the registry's version, the number of edits made, with the number its current stage had read, and staged the edits in between as one `Declare`. `BoundarySystem.restore`, with which the governed facade undoes a refused `Declare`, puts a registry back to an earlier copy, its number included. So a caller that holds the registry could put it back and make as many edits as it had undone. The number agreed again, and the boundaries, refinements and meets of the undone edits were gone with no stage and no refusal. One edit more was staged as an ordinary `Declare` that named the new edit only. With no edit after it, the inquiry stopped with an internal error, `G54`. By this route a registered meet could still be exchanged under a theorem recorded below it, which [`2026-12-09-registered-meets-are-kept`](2026-12-09-registered-meets-are-kept.md) excludes for `defineMeet`.

The search for other routes to the same effect found three. `restore` emptied the registry before it read its argument, so an argument that has the type and is no boundary system at run time, such as a structured clone of one, made it throw with the boundaries gone and the number as before. The other two run code of the caller inside a call. The handle filter of `defineBoundary` runs after the check that the identifier is free, so a filter could declare the same boundary, have a theorem recorded on it, and see its parents overwritten when the outer call went on. And five methods read an object of the caller after the comparison of the versions: `observePositive` the handle authentication, `observeNegative` that and the item, and the queries `handleOutsideEveryDomain`, `undeclaredBoundary` and `isReflectionWellScopedAtStage` the items they are asked about. A getter there could put the registry back in between. The stage of an observation then took the exchanged registry as read, and the first of the queries answered from it.

## Options

- **Know a state by its identity (chosen).** Every edit makes a new state that keeps the state it was made on, and an inquiry asks for the edits that lead from the state it read to the present one. Two histories never share a state, whatever their lengths.
- **The same, with the new sets worked out first and then put in place together with the new state by assignments that call nothing.** Taken for `restore`, which copies every set in any case. Not taken for the edits: no half-written edit would exist at all, but each edit would copy the sets it changes, and a half-written edit under a state of its own takes nothing from a state that was read.
- **Name `restore` as an exception** in MT-4, `formal/README.md` and the Lean comments, and open a todo. Rejected: it brings back what option (c) of 2026-12-09 was rejected for, reachable kernel states outside a proved claim.
- **Compare the contents**, and refuse when a boundary, a refinement or a meet that was read is missing. Rejected: it lists what may be lost, and the list has to grow with every field the registry gains.
- **Count restores too, or never let the number fall.** Rejected: a number still says how much was done and not what, so the inquiry could tell that a registry was put back but not whether to the state it read, and the facade's own rollback would be refused.
- **Hide `restore`.** Rejected: the facade calls it from another module, and any module of `src/` can be imported. Removing it was not taken either: the facade needs it, because the engine can refuse a staged edit (`G30`, `G03`) after the registry has changed; a caller would lose the undo of edits that no inquiry has read; and a filter, a late read and an exchanged registry would still need the states and the copies.

## Decision

1. Every edit of a boundary system makes a new state, frozen, that holds the edit's kind and the state it was made on. `clone` and `restore` copy the state. The state is made before any of the sets is written, in one method that every edit goes through, so an edit that is cut off leaves no content under a state that had another. `restore` copies everything first, by a private method that no caller can replace, and then puts the copy in place, so a call whose argument is no boundary system changes nothing, and neither does one that is cut off. The version stays as the number of edits behind the state and identifies nothing.
2. An inquiry keeps the state its current stage read. It stages the edits that lead from there to the registry's present state. When the state read is neither the present one nor among those that led to it, it refuses under guard `G72`, before anything in it changes, and goes on refusing, whatever edits come after, until the registry is at the state read or at one made from it. The facade restores the very state its inquiry read, so its rollback passes.
3. `defineBoundary` refuses under guard `G73` when the registry is in another state after the handle filter ran than before it. What the filter itself did stands, as edits of its own.
4. The five methods copy the objects among their arguments before they ask for the registry's edits, as every other method of the engine that takes one does.

**Scope.** The bare kernel. `GovernedInquiry` keeps its registry to itself, restores only what it copied in the same call and takes plain data only, so no handle of it reached any of these routes. A caller that breaks the types of the kernel's interface, for example with an object in place of an identifier, or replaces a method of the boundary system by its own, stays outside this decision.

## Premises

- At `39e7142` an inquiry reads on, with no refusal and no stage, over a registry that was put back and given another meet: checked by the case "another meet" of `test_an_inquiry_refuses_a_registry_put_back_behind_the_state_it_read`, run alone against the `src/` of `39e7142`, where the stage reads 4 as before.
- At `39e7142` a filter that declares the boundary under declaration is not refused, and the outer call overwrites the parents: checked by `test_a_handle_filter_that_changes_the_registry_is_refused`, run against the `src/` of `39e7142`, and by a run of the same steps that reads the refinements after it.
- At `39e7142` a `restore` whose argument is a structured clone of a boundary system throws and leaves no boundary: checked by `test_a_restore_that_fails_changes_nothing`, run against the `src/` of `39e7142`.
- At `39e7142` each of the five methods goes on after a getter in an argument changed the registry: checked by `test_a_call_reads_its_arguments_before_the_registry`, each of its cases run alone against the `src/` of `39e7142`. Only the item of `observePositive` was copied in time: that case stops with `G54`.
- No other method of the engine reads an object among its arguments after it asks for the edits: checked by a reading of the 25 methods that `grep -n "#syncBoundaries()" src/engine.ts` prints at `39e7142`, the method itself aside.
- `restore` has one caller in `src/`, the facade's rollback: `grep -rn "\.restore(" src` prints `src/governed.ts` alone.
- The change alone fails seven of the 1071 tests of `test/*.test.ts`: four that ask `editsSince` by a number, the two that compare the guard list with `test/guards/outcomes.ts`, and the one that lists every call through a parameter: checked by a run of the suite on `39e7142` with the change and nothing else, and by a reading of each of the seven.

## Consequences

It permits putting a registry back to the state an inquiry read, or to any state made from it, so a caller can undo what the inquiry has not read yet. It excludes going on over a registry that lost something the inquiry has read. A refusal can be told from noise: it depends only on whether the state read is the present one or among those that led to it, and going back to that state ends it.

It refuses by history and not by content: a registry put back and given the same edits again is refused, though it holds the same boundaries. So a caller that kept no copy of the state read cannot take the inquiry further. Whoever wants to go on from an earlier registry starts a new inquiry over it. A registry keeps one small record per edit for as long as it lives, and so does each of its copies, which share them.

A query about an item outside its declared type, and a proof that holds one, can now end in a `TypeError` where it was answered; well-formed items are answered as before.

An edit that is cut off after its state is made counts as made, and is staged under its kind, though all or part of it may be missing.

The site of `G54` in the inquiry's staging, which a caller reached through `restore`, is gone with its equivalence comments, whose reason, that only an edit moves the version, was false.

**Reopen if:** a deployment needs an inquiry to go on over an earlier registry; an edit of the boundary system is added that does not make a state; a caller's code is found that runs inside a transition or a read after the inquiry has asked for the registry's edits; or the Lean model of the boundary system that the todo on that evaluation weighs reads a registry by its content alone.

## Rules changed

None.
