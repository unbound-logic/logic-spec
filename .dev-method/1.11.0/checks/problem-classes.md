# Problem classes

The kinds of problem that come back, in every project that uses the method.
Each is named by a slug. A fix names its classes, and a sibling search asks
their questions of the other places that could hold the same problem
(METHOD.md, Problems). A design answers the questions of the classes marked
**Asked at design** (METHOD.md, Review).

**Which class.** Every class whose "Member if" the problem meets, two at most:
the search asks the questions of both. Go by what let the problem happen, not
by what was seen. Where more than two fit, name the two whose questions reach
the most other places. Where none fits, `unlisted`: a list that often does not
fit is changed, not stretched. The order of the list means nothing.

**What this list does not hold.** No instance, no project and no count: those
stay in each project's pull requests, todos and records. A project's own
classes stay in the project and name the shared class they belong to
([problem-records](problem-records.md)).

### trusted-without-proof

**Something acted on an input that the party it should have constrained could
choose.**

- **Member if:** what was read, believed or run could be set by a user, a
  caller, another service or anybody else it should have held to a rule, or by
  the change being judged, and nothing refused it.
- **Asked at design:** who may enter, and who can set each input? A party not
  named is refused.
- **Strongest guard known:** one entry that denies by default and checks the
  proof before anything is read; a judge takes its rules from the base branch,
  never from the change it judges.

### bounds-not-stated

**Something every written rule allows did the harm by its size, number, time
or form.**

- **Member if:** the harm came from an input, a load or a wait that no limit
  excluded or that the stated limit let through, and a right one would have
  stopped it. A limit that stopped lawful work is
  [guard-stops-good-work](#guard-stops-good-work).
- **Asked at design:** what is the largest size, number, time and store of
  each input, and what happens one past it?
- **Strongest guard known:** the limit in the type or in the one entry every
  input passes, and a test that walks every entry and finds none without one.

### silence-as-success

**No answer was taken for a good one.**

- **Member if:** a missing, empty, partial or unreadable result, or a tool
  that failed, led to the same outcome as "all is well".
- **Asked at design:** can no answer, an empty one or an unreadable one be
  taken as a pass?
- **Strongest guard known:** an outcome type in which "not known" is a value
  of its own and never a pass; every gate is proved with its input missing,
  empty and unreadable.

### two-sources-of-one-fact

**Two places hold or work out the same fact, and they differed.**

- **Member if:** the harm needed two copies, two readers or two definitions of
  one thing to disagree. A text or a stored copy that was right and went stale
  when what it describes changed is this class, and not
  [claim-without-evidence](#claim-without-evidence).
- **Asked at design:** where is the one source of this fact, and what reads
  it?
- **Strongest guard known:** one source, which the others read or are
  generated from; where a copy must exist, a required check compares the two.

### unmeasured-assumption

**The work relied on how something outside the project behaves, and it
behaves otherwise.**

- **Member if:** a platform, vendor, tool or library did what it does, nobody
  had measured it or read it for the version in use, and the design needed
  something else. Where no run had taken that path either, name
  [path-never-run](#path-never-run) too.
- **Asked at design:** which behaviour of a platform, vendor or tool does this
  rely on, and where was it measured?
- **Strongest guard known:** a probe of the real thing, in the version in use,
  kept as a test that runs again when the version moves.

### path-never-run

**Every part passed, and the whole had never run the way it ships.**

- **Member if:** no test and no run had ever taken the path it happened on, in
  the composition that ships, and one would have shown it: the first real
  start, or the path after a failure, a cancel or a restart, or the real thing
  in place of a stand-in. The cause names the path.
- **Asked at design:** has it run once from end to end the way it goes live,
  its failure, cancel and restart included?
- **Strongest guard known:** one journey through what ships, in CI: started,
  failed, cancelled and restarted.

### signal-without-reader

**It broke, and nobody who could act was told, or was told what was wrong.**

- **Member if:** a run, an alarm or an error was red, late, missing or
  misleading, and who could act did not learn from it that something was
  wrong, or what.
- **Asked at design:** who will know when this breaks, how soon, and does what
  they read name the cause?
- **Strongest guard known:** a named reader, a planted failure read at the far
  end, and a run that did not happen counted as red.

### check-that-cannot-fail

**A check stayed green although what it claims to hold was broken.**

- **Member if:** breaking on purpose what the check, or the tests together, are
  there to hold leaves them green. A mutant that survives and a case without a
  test are this class.
- **Question:** what was broken to see this check red?
- **Strongest guard known:** a planted fault for every check, run with it;
  mutation testing for code.

### checked-at-another-moment

**The check was right, but not about what was acted on.**

- **Member if:** in the product or in a gate, what was checked changed before
  it was used, or the check that knew ran after the merge, on another head or
  not at all for this change.
- **Question:** can what was checked change, or go unchecked, before it is
  used?
- **Strongest guard known:** check and use in one step, on the exact head that
  merges; a check that runs only later says so where the merge is decided.

### key-names-two-things

**A name, a key or a position stood for something else than was meant.**

- **Member if:** two things could share the key, or the key could move to
  another thing when an entry was lost, added or reordered.
- **Question:** can two things have this key, and does it still name the same
  thing after an entry is lost?
- **Strongest guard known:** an identity stored with the thing itself; a
  property test with lost, repeated and reordered entries and with separators
  inside names.

### refusal-by-list

**A guard names what is bad, and something it does not name passed.**

- **Member if:** another spelling, form or route of the same thing passed
  because the guard lists what it refuses.
- **Question:** does this name what is allowed, or what is refused?
- **Strongest guard known:** an allowlist or an exhaustive type, and
  everything else refused.

### guard-stops-good-work

**A guard, a check or a limit refused something lawful.**

- **Member if:** the refused thing broke no rule, or the refusal left no
  lawful way forward. Where a flaw published outside turned the check red, it
  is [flaw-published-later](#flaw-published-later), and this class only when
  the flaw does not reach the project.
- **Question:** which lawful cases was it run on, and what is the way out of a
  wrong refusal?
- **Strongest guard known:** a table of lawful cases taken from real use, run
  with the guard before it goes live and after every change to it.

### verdict-by-chance

**The same thing was run or judged twice, with two results.**

- **Member if:** the clock, a random draw, the order, the load, the machine or
  its settings decided the result, with nothing changed in what was judged.
- **Question:** what besides its input can change this result?
- **Strongest guard known:** clock, seed and order passed in as inputs, and
  the check run in a second environment.

### claim-without-evidence

**Something written was false or could not be followed, and nobody had looked.**

- **Member if:** a sentence, a label, an instruction or a reported result was
  wrong when it was written, and reading what it speaks about, running it, or
  trying to prove or refute it would have shown that. Text that went stale
  later is [two-sources-of-one-fact](#two-sources-of-one-fact).
- **Question:** what was run or read to know this sentence is true?
- **Strongest guard known:** the claim is generated from, or tested against,
  what it speaks about; documented commands run in CI.

### reach-beyond-need

**Something could read, change or publish more than its task needed.**

- **Member if:** an access, a credential or a target was there that the task
  had no use for, whether or not harm had used it yet; or a secret was shown
  where the task did not need it.
- **Question:** what can this read, change or publish that its task does not
  need?
- **Strongest guard known:** a credential of its own for each task, a target
  written out in full, and a sandbox without the real data.

### flaw-published-later

**Something taken from outside was good when it was chosen, and became known
to be bad.**

- **Member if:** a flaw, a withdrawal or an end of support was published for a
  dependency, an image, a tool or a service in use, after it was taken in.
- **Question:** where else is it used, and who learns of such news, how soon?
- **Strongest guard known:** one list of what is in use, read against the news
  every day, and a way to take one update in a change of its own.
