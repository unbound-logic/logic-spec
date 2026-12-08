// Tests of scripts/check-lines.ts, the check of every rule's Check line (check-lines-name-checks in
// docs/rules/project-records.md): docs/rules holds only topic documents, no rule line is hidden in
// fenced code or a comment, each rule's lines stand in the template's order, a pending rule has a
// todo for its clock, and each Check line names, in a closed grammar, checks that exist and that CI
// runs. The last tests run the check over this repository's own tree.

import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";
import { checkLines, ciReach, commandReaches, FORGE, fsTree, readCheckValue, readYaml, ReadError, type Entry, type Tree } from "../scripts/check-lines.ts";

const root = fileURLToPath(new URL("../", import.meta.url));

/** A tree of the given files, and of entries that are neither file nor directory, such as links. */
function memTree(files: Readonly<Record<string, string>>, others: readonly string[] = []): Tree {
  const dirs = new Map<string, Map<string, Entry["kind"]>>();
  const add = (p: string, kind: Entry["kind"]): void => {
    const parts = p.split("/");
    parts.forEach((name, i) => {
      const dir = parts.slice(0, i).join("/");
      const entries = dirs.get(dir) ?? new Map<string, Entry["kind"]>();
      dirs.set(dir, entries);
      entries.set(name, i === parts.length - 1 ? kind : "dir");
    });
  };
  for (const p of Object.keys(files)) add(p, "file");
  for (const p of others) add(p, "other");
  return {
    file: (p) => (Object.hasOwn(files, p) ? files[p] : undefined),
    dir: (p) => {
      const entries = dirs.get(p);
      return entries === undefined ? undefined : [...entries].sort().map(([name, kind]) => ({ name, kind }));
    },
  };
}

const front = (fields: string): string => `---\n${fields}\n---\n# a check\n`;

const BASE: Readonly<Record<string, string>> = {
  ".github/workflows/ci.yml": `name: ci
# A comment at the top.
on:
  pull_request:
  push:
    branches: [main]
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4 # a pinned action
      - name: "verify"
        run: |
          npm ci
          echo "npm run orphan is only text" >> "$GITHUB_STEP_SUMMARY"
          npm run verify
      - working-directory: sub
        run: node tool.ts
  call:
    uses: ./.github/workflows/called.yml
`,
  ".github/workflows/called.yml": `on:
  workflow_call:
jobs:
  inner:
    runs-on: ubuntu-latest
    steps:
    - run: limits=$(node scripts/called.ts --limits)
`,
  ".github/workflows/orphan.yml": `on: workflow_call
jobs:
  lost:
    steps:
      - run: node scripts/lost.ts
`,
  ".github/workflows/manual.yml": `on: [workflow_dispatch]
jobs:
  fuzz:
    steps:
      - run: node scripts/fuzz.ts
`,
  "package.json": JSON.stringify({
    scripts: {
      test: 'node --test "test/*.test.ts"',
      verify: "npm test && npm run lint && npm run dev-method",
      lint: "node scripts/lint.ts",
      prelint: "node scripts/prelint.ts",
      orphan: "node scripts/orphan.ts",
      "dev-method": "node .dev-method/1.8.0/checks/run.mjs",
    },
  }),
  "dev-method.json": JSON.stringify({
    version: "1.8.0",
    modules: ["decisions"],
    exceptions: [
      { rule: "one-source-of-truth", until: "a-todo", why: "a reason" },
      { rule: "every-obligation-checked", part: "a part", until: "a-todo", why: "a reason" },
    ],
  }),
  ".dev-method/1.8.0/checks/run.mjs": "",
  ".dev-method/1.8.0/checks/rule-checks.md": front("principle: every-obligation-checked\nmodule: decisions"),
  ".dev-method/1.8.0/checks/todo-triggers.md": front("principle: close-what-you-open\nmodule: core"),
  ".dev-method/1.8.0/checks/quantities.md": front("principle: names-not-numbers\nmodule: quantities"),
  ".dev-method/1.8.0/checks/reconciliation.md": front("module: core\nwhen: docs/reconciliation.md"),
  ".dev-method/1.8.0/checks/links-resolve.md": front("principle: one-source-of-truth\nmodule: core"),
  "docs/todo.md": "# Todo\n\n## wire-the-alarm\n\n**Wire the alarm.**\n\n**Next:** 2027-01-04\n\nWork.\n",
  "test/a.test.ts": "",
  "scripts/lint.ts": "",
  "scripts/prelint.ts": "",
  "scripts/orphan.ts": "",
  "scripts/called.ts": "",
  "scripts/lost.ts": "",
  "scripts/fuzz.ts": "",
  "sub/tool.ts": "",
};

interface RuleParts {
  readonly status?: string;
  readonly depends?: readonly string[];
  readonly text?: string;
}

function rule(slug: string, check: string, parts: RuleParts = {}): string {
  return [`## ${slug}`, "", "**A rule's title.**", "", `**Status:** ${parts.status ?? "active"}`, `**Check:** ${check}`, ...(parts.depends ?? []), "", parts.text ?? "The rule's text.", ""].join("\n");
}

/** A topic document: four lines of prose, then the rules, the first heading on line 5. */
const topic = (...rules: string[]): string => ["# A topic", "", "Prose above the first rule.", "", ...rules].join("\n");

const check = (files: Readonly<Record<string, string>>, base: Readonly<Record<string, string>> = BASE): string[] => checkLines(memTree({ ...base, ...files }));

/** The findings of one rule with this Check value, whose Check line is line 10. */
const checkValue = (value: string, base?: Readonly<Record<string, string>>): string[] => check({ "docs/rules/topic-one.md": topic(rule("some-rule", value)) }, base);

function assertOneFinding(findings: readonly string[], at: string, why: RegExp): void {
  assert.equal(findings.length, 1, findings.join("\n"));
  assert.ok(findings[0]?.startsWith(`${at}: `), findings[0]);
  assert.match(findings[0] ?? "", why);
}

test("a Check line of each kind that resolves has no finding", () => {
  for (const value of [
    "`npm run verify`",
    "`npm run lint`",
    "`npm run prelint`",
    "`test/a.test.ts`",
    "`sub/tool.ts`",
    "`scripts/called.ts`",
    "job `build` of `.github/workflows/ci.yml`",
    "job `inner` of `.github/workflows/called.yml`",
    "dev-method `rule-checks`",
    "dev-method `todo-triggers`",
    "forge `main-requires-pull-request`",
    "`npm run verify` (a note); `test/a.test.ts`; unchecked: a reviewer reads the diff; and more",
    "unchecked: a reviewer reads the diff",
  ]) {
    assert.deepEqual(checkValue(value), [], value);
  }
});

test("npm: a script package.json lacks, or one CI does not run, is a finding", () => {
  assertOneFinding(checkValue("`npm run missing`"), "docs/rules/topic-one.md:10", /not run by CI/);
  // orphan is a script, and the run block names it only inside a quoted echo.
  assertOneFinding(checkValue("`npm run orphan`"), "docs/rules/topic-one.md:10", /not run by CI/);
});

test("file: a missing file, or one no node command that CI runs reaches, is a finding", () => {
  assertOneFinding(checkValue("`scripts/nothing.ts`"), "docs/rules/topic-one.md:10", /is not a file/);
  for (const file of ["scripts/orphan.ts", "scripts/fuzz.ts", "scripts/lost.ts", ".github/workflows/ci.yml", "tool.ts"]) {
    const findings = checkValue(`\`${file}\``, { ...BASE, "tool.ts": "" });
    assertOneFinding(findings, "docs/rules/topic-one.md:10", /is not run by CI/);
  }
});

test("job: a job of a workflow that no trigger reaches, or a job a workflow lacks, is a finding", () => {
  for (const value of ["job `fuzz` of `.github/workflows/manual.yml`", "job `lost` of `.github/workflows/orphan.yml`", "job `build` of `.github/workflows/none.yml`"]) {
    assertOneFinding(checkValue(value), "docs/rules/topic-one.md:10", /is not run by CI/);
  }
  assertOneFinding(checkValue("job `nope` of `.github/workflows/ci.yml`"), "docs/rules/topic-one.md:10", /has no job nope/);
});

test("method: a check that dev-method's runner would not run is a finding", () => {
  assertOneFinding(checkValue("dev-method `quantities`"), "docs/rules/topic-one.md:10", /module quantities, which dev-method.json does not list/);
  assertOneFinding(checkValue("dev-method `reconciliation`"), "docs/rules/topic-one.md:10", /only when docs\/reconciliation.md exists/);
  assert.deepEqual(checkValue("dev-method `reconciliation`", { ...BASE, "docs/reconciliation.md": "" }), []);
  assertOneFinding(checkValue("dev-method `links-resolve`"), "docs/rules/topic-one.md:10", /switched off/);
  assertOneFinding(checkValue("dev-method `no-such-check`"), "docs/rules/topic-one.md:10", /has no check no-such-check/);
  const upgraded = { ...BASE, "dev-method.json": BASE["dev-method.json"]?.replace("1.8.0", "1.9.0") ?? "" };
  assertOneFinding(checkValue("dev-method `rule-checks`", upgraded), "docs/rules/topic-one.md:10", /mirrors the runner of 1.8.0 only/);
  const unrun = { ...BASE, "package.json": BASE["package.json"]?.replace(" && npm run dev-method", "") ?? "" };
  assertOneFinding(checkValue("dev-method `rule-checks`", unrun), "docs/rules/topic-one.md:10", /CI does not run .dev-method\/1.8.0\/checks\/run.mjs/);
});

test("forge: a setting outside the vocabulary is a finding, and each one says what shows it", () => {
  assertOneFinding(checkValue("forge `actions-pinned-by-sha`"), "docs/rules/topic-one.md:10", /not a setting of FORGE/);
  assert.ok(FORGE.size > 0);
  for (const [name, setting] of FORGE) {
    assert.match(name, /^[a-z][a-z0-9]*(?:-[a-z][a-z0-9]*)+$/);
    assert.match(setting.shownBy, /^GET repos\/unbound-logic\/logic-spec/);
    assert.ok(setting.says.length > 0);
  }
});

test("a Check line outside the grammar is a finding", () => {
  for (const value of [
    "",
    "the verify job",
    "`npm run verify`;`npm run lint`",
    "`npm run verify`; ",
    "`npm run verify`  (two spaces)",
    "`npm run verify` (a (nested) note)",
    "`npm run verify` ()",
    "`npm run verify` and more",
    "unchecked:",
    "unchecked:   ",
    "`../outside.ts`",
    "`scripts/../scripts/lint.ts`",
    "job build of `.github/workflows/ci.yml`",
    "forge main-requires-pull-request",
  ]) {
    const findings = checkValue(value);
    assert.equal(findings.length, 1, `${value}: ${findings.join("\n")}`);
    assert.ok(findings[0]?.startsWith("docs/rules/topic-one.md:10: "), findings[0]);
  }
  assert.deepEqual(readCheckValue("`a.ts` (why); forge `x`").holders, [
    { kind: "file", path: "a.ts" },
    { kind: "forge", setting: "x" },
  ]);
});

test("nothing in docs/rules is hidden in fenced code or a comment", () => {
  const fencedCheck = topic(rule("some-rule", "`npm run verify`", { text: "Text.\n\n```text\n**Check:** `npm run verify`\n```" }));
  assertOneFinding(check({ "docs/rules/topic-one.md": fencedCheck }), "docs/rules/topic-one.md:15", /in fenced code/);
  const fencedHeading = topic(rule("some-rule", "`npm run verify`", { text: "Text.\n\n~~~~\n## other-rule\n~~~~" }));
  assertOneFinding(check({ "docs/rules/topic-one.md": fencedHeading }), "docs/rules/topic-one.md:15", /rule heading in fenced code/);
  const comment = topic(rule("some-rule", "`npm run verify`", { text: "Text. <!-- **Check:** `npm run verify` -->" }));
  const findings = check({ "docs/rules/topic-one.md": comment });
  assert.equal(findings.length, 2, findings.join("\n"));
  assert.match(findings[0] ?? "", /^docs\/rules\/topic-one.md:12: an HTML comment/);
  assert.match(findings[1] ?? "", /^docs\/rules\/topic-one.md:12: a Status, Check or Depends on line out of its place/);
  const above = check({ "docs/rules/topic-one.md": `<!-- a note -->\n${topic(rule("some-rule", "`npm run verify`"))}` });
  assertOneFinding(above, "docs/rules/topic-one.md:1", /an HTML comment/);
});

test("docs/rules holds only regular top-level files named <slug>.md", () => {
  const document = topic(rule("some-rule", "`npm run verify`"));
  assertOneFinding(check({ "docs/rules/sub/topic-two.md": document }), "docs/rules/sub", /a subdirectory/);
  assertOneFinding(check({ "docs/rules/topic-two.txt": document }), "docs/rules/topic-two.txt", /not the name of a topic document/);
  for (const name of ["Topic-two.md", "topic.md", "to.md", "topic--two.md", "-topic-two.md"]) {
    assertOneFinding(check({ [`docs/rules/${name}`]: document }), `docs/rules/${name}`, /not the name of a topic document/);
  }
  assert.deepEqual(check({ "docs/rules/topic-2.md": document }), []);
  assertOneFinding(checkLines(memTree({ ...BASE }, ["docs/rules/topic-two.md"])), "docs/rules/topic-two.md", /not a regular file/);
  assertOneFinding(check({ "docs/rules": "" }), "docs/rules", /not a directory/);
  assert.deepEqual(check({}), []);
});

test("a pending rule links a todo that docs/todo.md has", () => {
  const pending = (text: string): string[] => check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`", { status: "pending", text })) });
  assert.deepEqual(pending("In force once [the alarm](../todo.md#wire-the-alarm) is wired."), []);
  assertOneFinding(pending("In force once the alarm is wired."), "docs/rules/topic-one.md:9", /a pending rule links its todo/);
  assertOneFinding(pending("In force once [it](../todo.md#no-such-todo) is done."), "docs/rules/topic-one.md:9", /a pending rule links its todo/);
  assertOneFinding(pending("In force once\n\n```text\n[the alarm](../todo.md#wire-the-alarm)\n```"), "docs/rules/topic-one.md:9", /a pending rule links its todo/);
});

test("each rule's lines stand in the template's order", () => {
  const lines = (...body: string[]): string[] => check({ "docs/rules/topic-one.md": topic(["## some-rule", "", ...body].join("\n")) });
  assert.deepEqual(lines("**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", "**Depends on:** [x](topic-one.md#x) (why)", "", "Text."), []);
  assert.deepEqual(lines("**Title.**", "**Status:** active", "**Check:** `npm run verify`", "", "Text."), []);
  const cases: readonly (readonly [readonly string[], string, RegExp])[] = [
    [["**Status:** active", "**Check:** `npm run verify`", "", "Text."], "7", /title/],
    [["**Title:**", "", "**Status:** active", "**Check:** `npm run verify`", "", "Text."], "7", /title/],
    [["**Title.**", "", "**Check:** `npm run verify`", "**Status:** active", "", "Text."], "9", /Status/],
    [["**Title.**", "", "**Status:** active", "", "**Check:** `npm run verify`", "", "Text."], "10", /right after/],
    [["**Title.**", "", "**Status:** draft", "**Check:** `npm run verify`", "", "Text."], "9", /Status/],
    [["**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", "Text."], "11", /a blank line follows/],
    [["**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", ""], "5", /no text/],
  ];
  for (const [body, line, why] of cases) {
    const findings = lines(...body);
    assert.ok(findings.length >= 1, body.join(" / "));
    assert.ok(findings[0]?.startsWith(`docs/rules/topic-one.md:${line}: `), `${body.join(" / ")}: ${findings.join("\n")}`);
    assert.match(findings[0] ?? "", why);
  }
  const twice = lines("**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", "", "Text.", "", "**Check:** `npm run lint`");
  assertOneFinding(twice, "docs/rules/topic-one.md:14", /out of its place/);
  const dependsFirst = lines("**Title.**", "", "**Status:** active", "**Depends on:** [x](topic-one.md#x) (why)", "**Check:** `npm run verify`", "", "Text.");
  assert.match(dependsFirst[0] ?? "", /^docs\/rules\/topic-one.md:10: `\*\*Check:\*\*` stands on the line right after/);
  const statusAbove = check({ "docs/rules/topic-one.md": `**Status:** active\n\n${topic(rule("some-rule", "`npm run verify`"))}` });
  assertOneFinding(statusAbove, "docs/rules/topic-one.md:1", /above the first rule/);
});

test("a rule's heading is its slug, and no other heading looks like a rule", () => {
  for (const heading of ["## Some rule", "## single", "## wasmtime-50", "## some-rule ##", "##\tsome-rule"]) {
    const findings = check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`").replace("## some-rule", heading)) });
    assert.ok(findings[0]?.startsWith("docs/rules/topic-one.md:5: "), `${heading}: ${findings.join("\n")}`);
    assert.match(findings[0] ?? "", /rule heading is `## <slug>`/);
  }
  const indented = check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`", { text: "Text.\n\n ## other-rule" })) });
  assertOneFinding(indented, "docs/rules/topic-one.md:14", /an indented heading/);
  const setext = check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`", { text: "Other rule\n---" })) });
  assertOneFinding(setext, "docs/rules/topic-one.md:13", /setext/);
  assert.deepEqual(check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`", { text: "Text.\n\n---\n\n### A subheading" })) }), []);
});

test("bash: only a command in command position runs what it names", () => {
  const tree = memTree(BASE);
  const reaches = (source: string, cwd = ""): { scripts: readonly string[]; files: readonly string[] } => {
    const result = commandReaches(source, cwd, tree);
    return { scripts: result.scripts, files: result.files };
  };
  const none = { scripts: [], files: [] };
  // verify.yml's own line, which names npm run verify:docs only in the text it echoes.
  const echo = (fsTree(root).file(".github/workflows/verify.yml") ?? "").split("\n").find((line) => line.includes("echo") && line.includes("npm run verify:docs"));
  assert.ok(echo !== undefined);
  assert.deepEqual(reaches(echo), none);
  assert.deepEqual(reaches('echo "npm run lint" && echo \'node scripts/lint.ts\''), none);
  assert.deepEqual(reaches("# npm run lint\necho npm run lint"), none);
  assert.deepEqual(reaches("x=$(node scripts/lint.ts --limits)"), { scripts: [], files: ["scripts/lint.ts"] });
  assert.deepEqual(reaches('echo "$(node scripts/lint.ts)"'), { scripts: [], files: ["scripts/lint.ts"] });
  assert.deepEqual(reaches('case "$MODE" in\n  docs) echo docs ;;\n  full) npm run verify ;;\nesac'), { scripts: ["verify"], files: [] });
  assert.deepEqual(reaches("if true; then npm run lint; fi\nwhile false; do npm test; done"), { scripts: ["lint", "test"], files: [] });
  assert.deepEqual(reaches("npm \\\n  run lint > out.txt 2>&1 || exit 1"), { scripts: ["lint"], files: [] });
  assert.deepEqual(reaches("node --test-isolation=none --no-warnings scripts/lint.ts arg"), { scripts: [], files: ["scripts/lint.ts"] });
  assert.deepEqual(reaches("node --test test/a.test.ts 'test/*.test.ts' test/none.ts"), { scripts: [], files: ["test/a.test.ts", "test/a.test.ts"] });
  assert.deepEqual(reaches("node tool.ts", "sub"), { scripts: [], files: ["sub/tool.ts"] });
  assert.deepEqual(reaches("gate=(--gate)\nnode scripts/lint.ts \"${gate[@]}\" $((1 + 2))"), { scripts: [], files: ["scripts/lint.ts"] });
  for (const source of [
    "cd sub && node tool.ts",
    "node -e 'x' scripts/lint.ts",
    "node --eval=x scripts/lint.ts",
    "node --unknown scripts/lint.ts",
    'node "$SCRIPT"',
    "npm run \"$NAME\"",
    "npm ci",
    "node ../scripts/lint.ts",
    "echo ${{ github.ref }} && node ${{ inputs.file }}",
  ]) {
    assert.deepEqual(reaches(source), none, source);
  }
  for (const source of ["cat <<EOF\nnpm run lint\nEOF", "echo `npm run lint`", 'echo "unclosed', "x=$(node scripts/lint.ts", "diff <(node a.ts) b"]) {
    assert.throws(() => commandReaches(source, "", tree), ReadError, source);
  }
});

test("YAML outside the subset the reader reads is a finding on its workflow", () => {
  const value = "`npm run verify`";
  assertOneFinding(checkValue(value, { ...BASE, ".github/workflows/bad.yml": "on: {push: {}}\n" }), ".github/workflows/bad.yml:1", /starts with \{/);
  assertOneFinding(checkValue(value, { ...BASE, ".github/workflows/bad.yml": "on: push\ndefaults:\n  run:\n    shell: pwsh\n" }), ".github/workflows/bad.yml", /defaults:/);
  assertOneFinding(checkValue(value, { ...BASE, ".github/workflows/bad.yml": "on: push\njobs:\n  x:\n    steps:\n      - shell: pwsh\n        run: npm run orphan\n" }), ".github/workflows/bad.yml", /shell:/);
  assertOneFinding(checkValue(value, { ...BASE, ".github/workflows/bad.yml": "on: push\njobs:\n  x:\n    steps:\n      - run: cat <<EOF\n" }), ".github/workflows/bad.yml", /a here-document/);
  assert.deepEqual(readYaml('a: |-\n  one\n\n  two\nb: [x, "y z", \'w\'] # note\nc:\n- d: 1\n  e: "q" # note\n'), new Map<string, unknown>([
    ["a", "one\n\ntwo"],
    ["b", ["x", "y z", "w"]],
    ["c", [new Map([["d", "1"], ["e", "q"]])]],
  ]));
  for (const source of ["a: >\n  x\n", "a: &x 1\n", "a: 1\na: 2\n", "a:\n  b: 1\n   c: 2\n", "---\na: 1\n", "a: b: c\n", "a:\n\t- x\n"]) {
    assert.throws(() => readYaml(source), ReadError, source);
  }
});

test("this repository's workflows are read, and CI runs what they name", () => {
  const reach = ciReach(fsTree(root));
  assert.deepEqual(reach.findings, []);
  assert.deepEqual([...reach.workflows.keys()].sort(), ["formal.yml", "mutation-gate.yml", "mutation.yml", "scheduled.yml", "verify.yml"]);
  for (const script of ["verify", "verify:docs", "test", "dev-method", "release-blockers"]) assert.ok(reach.scripts.has(script), script);
  assert.ok(!reach.scripts.has("mutation"), "npm run mutation is run by no workflow");
  for (const file of ["test/check-lines.test.ts", "scripts/docs-only.ts", "scripts/mutation/confirm.mjs", ".dev-method/1.8.0/checks/run.mjs", "test/formal/lean-wfs.ts"]) {
    assert.ok(reach.files.has(file), file);
  }
});

test("every Check line of docs/rules names checks that CI runs", () => {
  assert.deepEqual(checkLines(fsTree(root)), []);
});
