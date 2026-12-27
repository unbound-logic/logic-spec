---
principle: every-obligation-checked
module: decisions
engine: runner
---
# rule-dependencies

Some rules hold only while another rule holds. When a result a rule claims is
realized by a mechanism another rule governs, the first rule depends on the
second: the second is not changed by it, but a change to the second can break
the first, and a review of that change would not look at the first unless it
were told to. So a rule says what it depends on, in its own section of its
topic document, one line for each rule it depends on, after its `**Check:**`
line:

```markdown
**Depends on:** [docs-only-runs-docs-checks](ci-and-merge.md#docs-only-runs-docs-checks) (which jobs a pull request runs: a change to a Dockerfile still runs the supply-chain job)
```

The link names the rule depended on by its heading: `#<slug>` in the same
document, `<topic>.md#<slug>` in another. The parentheses name what the rule
relies on that rule for. A dependency that names nothing cannot be confirmed
when the rule it names changes, and confirming it is why it is written. The
line is optional: most rules depend on no other.

Nothing writes the reverse. `tools/rule-dependents.mjs` computes it: given a
slug, it lists every rule that depends on that rule; given a git ref, it lists
the rules that changed or were deleted since then, and what depends on each.
A `**Depended on by:**` line would be a second copy of what the dependents
already say ([one-source-of-truth](../METHOD.md#one-source-of-truth)).

This check is held by the runner. It reads the topic documents in
`docs/rules/` as [rule-checks](rule-checks.md) does: a line that starts `## `
opens a rule's section, which runs to the next one. It fails when:

- **a `**Depends on:**` line is no rule's**, above the first rule heading;
- **it links no rule, or more than one.** It has exactly one link, and the
  link leads to the `## <slug>` heading of a rule in a topic document. A link
  to a slug no topic document has, to a todo, a quantity, a heading below a
  rule or a document outside `docs/rules/`, is no dependency;
- **it names nothing.** After the link come parentheses, and they are not
  empty;
- **a rule depends on itself, or lists one rule twice;**
- **a rule's dependencies lead back to it**, directly or through other rules
  (since 1.5.0). A dependency points one way: the rule depended on is not
  changed by the rule that depends on it, so two rules that depend on each
  other, or a ring of three, say something that cannot hold both ways. Rules
  that depend on each other, directly or through others, form a group, and
  each group is one finding, so one run shows all there is to fix. The finding
  is at the first of the group's lines in file order; it names every rule in
  the group and one cycle through it, with that cycle's lines. Keep the
  dependency the record supports and delete the other, or make the rules one
  rule;
- **a line reads like a dependency and is not written as one**, such as
  `**Depends-on:**`, `**Depends on**:` or `- **Depends on:**`: the label
  starts the line, or the tool does not list it. A `**Depended on by:**` line
  fails too.

A line in an HTML comment or in a fenced code block declares nothing, as this
document's example shows. Each finding names the file and the line.

spec-graph reads the same line as a "depends on" relation between the two
topic documents, and [links-resolve](links-resolve.md) holds that its link
resolves, so a rule deleted while another depends on it fails there too. Two
topic documents whose rules depend on each other are no cycle to spec-graph,
which reports cycles of delegation and supersession only, nor to this check, as
long as no rule's dependencies lead back to that rule.

What no check can hold is whether a rule that depends on another says so. A
missing `**Depends on:**` line has no symptom, and only review finds one. When
a pull request changes or deletes a rule, it runs
`node .dev-method/<version>/tools/rule-dependents.mjs --changed-since <base>`
and says, for each rule the tool lists, whether it still holds; that, too, is
a judgment for review.
