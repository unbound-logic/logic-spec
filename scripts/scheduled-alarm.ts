// The decision of the alarm of the scheduled checks (.github/workflows/scheduled.yml;
// [[weekly-mutation-run]]).
//
//   node scripts/scheduled-alarm.ts --todos <result> --mutation <result> --expect-mutation true|false
//                                   --summary <path> --runs <dir> --forge <dir> --run-url <url> --out <path>
//
// --todos and --mutation are the results GitHub gives the workflow's jobs `todos`, which runs
// dev-method's checks with its clock, and `mutation`, the full mutation run: success, failure,
// cancelled or skipped. --expect-mutation says whether the run was due, as the workflow decides it.
// --summary is the summary.json of the run's mutation report (scripts/mutation/report.mjs). --runs
// is the directory where the workflow saved GitHub's listing of its runs of the last FULL_RUN_DAYS
// days on `main`, `runs.json`, with the jobs of each, `jobs/<id>.json`. --forge is the directory,
// given as an absolute path, where it saved the answer of each call of FORGE_CALLS
// (scripts/check-lines.ts), `<call>.json`, written only when the call succeeded. The pin of each
// answer is read from this script's own checkout, scripts/forge-answers.json, and from no argument.
//
// The decision is default-deny: the scheduled checks stand only when each of these is shown, and
// anything else, a result or a summary this script cannot read included, raises the alarm:
// - todos is `success`;
// - on every run, the saved answer of each call of FORGE_CALLS equals its pin in
//   scripts/forge-answers.json at every place, whichever field it is (forgeReasons below); the pin
//   shows each forge setting that a rule's Check line names, which scripts/check-lines.ts holds;
// - when the mutation run was due, mutation is `success`, and summary.json is a well-formed
//   summary of format 2 of a full run at bound scale 1, not a gate, that stands and plans at least
//   one mutant, with no unexplained survivor (Survived or NoCoverage), no Timeout, no refuted
//   equivalence comment, no unconfirmed kill (a kill that rests on elapsed time alone and that its
//   shard's rerun did not confirm) and no mutant in error (CompileError, RuntimeError or Pending),
//   and that counts no status but those the report counts;
// - when it was not due, mutation is `skipped`, and the newest full run of the workflow on `main`
//   stood: of its runs on `main`, scheduled or started by hand, created within the last 8 days, that
//   ran the mutation run, the newest completed one had its jobs `mutation / report` and `alarm`
//   each a success. The run's own conclusion is not read: its job `issue` may fail where the checks
//   stood, and the alarm job's result is its decision alone. A full run that failed or was
//   cancelled keeps the alarm up until a newer one stands, and none within 8 days raises it. This
//   check cannot see a schedule that GitHub has switched off, since no daily run then starts, and
//   every alarm it raises says so.
//
// It writes the alarm's text, with the run's address, to --out when the checks do not stand: text
// from the run, such as a replacement or a problem, stands in code, where it neither mentions nor
// links, and the whole text is cut to fit an issue. When they stand, it writes there the comment that
// closes the alarm issue, with the run and the full run the checks stand on. It also prints
// `alarm=true` or `alarm=false` on stdout, for the workflow's GITHUB_OUTPUT, and with `alarm=false`
// the address of the full run the checks stand on, `full_run=<url>`: the newest full run on a daily
// run, the run itself on a full run. An argument it cannot read exits 2 and prints nothing on
// stdout, and the workflow takes anything but `alarm=false` as an alarm.
//
//   node scripts/scheduled-alarm.ts --alarm-issues <path>
//
// reads the open issues as `gh api --paginate --slurp` saves them and prints the number of each open
// alarm issue, oldest first, one a line (alarmIssues below); pages it cannot read exit 2 with nothing
// on stdout.
//
//   node scripts/scheduled-alarm.ts --forge-calls
//
// prints the read-only calls whose answers scripts/forge-answers.json pins, FORGE_CALLS of
// scripts/check-lines.ts, one a line as `<name> <path>`, for the workflow to save the answer of each
// as `<name>.json` (forgeReasons below compares them with their pins).

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { FORGE, FORGE_CALLS, FORGE_RULESETS, PIN_FILE, pinDifferences, readPins, restingOn, type ForgeCall, type ForgePin, type Got } from "./check-lines.ts";

/** The results GitHub gives a job that `needs` names. */
export const JOB_RESULTS = ["success", "failure", "cancelled", "skipped"] as const;
export type JobResult = (typeof JOB_RESULTS)[number];

/** The statuses scripts/mutation/lib.mjs's `tally` always counts, and the only ones a summary may count. */
export const STATUSES = ["Killed", "Unconfirmed", "Timeout", "Survived", "NoCoverage", "Ignored", "CompileError", "RuntimeError", "Pending"] as const;
/** The statuses of a mutant in error, neither caught nor survived, which the command runner never gives. */
export const ERRORS = ["CompileError", "RuntimeError", "Pending"] as const;

/** A mutant as summary.json lists it. */
export interface Mutant {
  readonly status: string;
  readonly file: string;
  readonly line: number;
  readonly column: number;
  readonly mutator: string;
  readonly replacement: string;
}

export interface Refuted extends Mutant {
  readonly comment: string;
}

export interface Unconfirmed extends Mutant {
  readonly why: string;
}

/** How a rerun of a kill that rests on elapsed time alone can end, as summary.json counts them. */
export const RERUN_OUTCOMES = ["assertion", "heap", "time", "survived", "timeouts", "errors", "unconfirmed"] as const;

/** The reruns of a run: their scale and each shard's limit, how many ran and how each ended, and the kills past a limit. */
export interface Confirmation extends Readonly<Record<(typeof RERUN_OUTCOMES)[number], number>> {
  readonly scale: number | null;
  readonly limit: number;
  readonly rerun: number;
  readonly over: number;
}

export interface Summary {
  readonly format: 2;
  readonly gate: boolean;
  readonly scope: string | null;
  readonly base: string | null;
  readonly commit: string | null;
  readonly boundScale: number | null;
  readonly stands: boolean;
  readonly problems: readonly string[];
  readonly planned: number;
  readonly outcomes: Readonly<Record<string, number>>;
  readonly unexplained: readonly Mutant[];
  readonly timeouts: readonly Mutant[];
  readonly refuted: readonly Refuted[];
  readonly unconfirmed: readonly Unconfirmed[];
  /** The kills of the first pass that stopped on an exhausted heap, counted as caught. */
  readonly heap: number;
  readonly confirmation: Confirmation;
  readonly statusDigest: string | null;
}

export type Read<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly why: string };

const isObject = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value);
const isCount = (value: unknown): value is number => typeof value === "number" && Number.isInteger(value) && value >= 0;
const isPlace = (value: unknown): value is number => typeof value === "number" && Number.isInteger(value) && value >= 1;
const isText = (value: unknown): value is string => typeof value === "string";
const isTextOrNull = (value: unknown): value is string | null => value === null || typeof value === "string";
const isScaleOrNull = (value: unknown): value is number | null => value === null || (typeof value === "number" && Number.isFinite(value) && value > 0);

function readMutant(value: unknown, where: string, extra: string | undefined): string | undefined {
  if (!isObject(value)) return `${where} is not an object`;
  for (const key of ["status", "file", "mutator", "replacement"]) {
    if (!isText(value[key])) return `${where}.${key} is not a string`;
  }
  for (const key of ["line", "column"]) {
    if (!isPlace(value[key])) return `${where}.${key} is not a whole number from 1`;
  }
  if (extra !== undefined && !isText(value[extra])) return `${where}.${extra} is not a string`;
  return undefined;
}

function readMutants(value: unknown, key: string, extra: string | undefined): string | undefined {
  if (!Array.isArray(value)) return `${key} is not an array`;
  for (const [i, each] of value.entries()) {
    const why = readMutant(each, `${key}[${i}]`, extra);
    if (why !== undefined) return why;
  }
  return undefined;
}

/**
 * Reads summary.json's text into a summary, or says why it is not one: every key report.mjs writes
 * must be there with its type, and the counts of outcomes must agree with the lists.
 */
export function parseSummary(text: string): Read<Summary> {
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    return { ok: false, why: `it is not JSON (${error instanceof Error ? error.message : String(error)})` };
  }
  if (!isObject(value)) return { ok: false, why: "it is not a JSON object" };
  if (value["format"] !== 2) return { ok: false, why: `its format is ${JSON.stringify(value["format"])}, not 2` };
  const fail = (why: string): Read<Summary> => ({ ok: false, why });
  if (typeof value["gate"] !== "boolean") return fail("gate is not a boolean");
  for (const key of ["scope", "base", "commit"]) {
    if (!isTextOrNull(value[key])) return fail(`${key} is neither a string nor null`);
  }
  if (!isScaleOrNull(value["boundScale"])) return fail("boundScale is neither a number above 0 nor null");
  if (typeof value["stands"] !== "boolean") return fail("stands is not a boolean");
  const problems = value["problems"];
  if (!Array.isArray(problems) || !problems.every(isText)) return fail("problems is not an array of strings");
  if (!isCount(value["planned"])) return fail("planned is not a whole number from 0");
  const outcomes = value["outcomes"];
  if (!isObject(outcomes)) return fail("outcomes is not an object");
  for (const [status, count] of Object.entries(outcomes)) {
    if (!isCount(count)) return fail(`outcomes.${status} is not a whole number from 0`);
  }
  for (const status of STATUSES) {
    if (!(status in outcomes)) return fail(`outcomes.${status} is missing`);
  }
  const unknown = Object.keys(outcomes).filter((status) => !(STATUSES as readonly string[]).includes(status));
  if (unknown.length > 0) return fail(`outcomes counts a status the report does not count: ${unknown.join(", ")}`);
  const lists = [
    readMutants(value["unexplained"], "unexplained", undefined),
    readMutants(value["timeouts"], "timeouts", undefined),
    readMutants(value["refuted"], "refuted", "comment"),
    readMutants(value["unconfirmed"], "unconfirmed", "why"),
  ];
  const listWhy = lists.find((why) => why !== undefined);
  if (listWhy !== undefined) return fail(listWhy);
  if (!isCount(value["heap"])) return fail("heap is not a whole number from 0");
  const confirmation = value["confirmation"];
  if (!isObject(confirmation)) return fail("confirmation is not an object");
  if (!isScaleOrNull(confirmation["scale"])) return fail("confirmation.scale is neither a number above 0 nor null");
  for (const key of ["limit", "rerun", ...RERUN_OUTCOMES, "over"]) {
    if (!isCount(confirmation[key])) return fail(`confirmation.${key} is not a whole number from 0`);
  }
  const ended = RERUN_OUTCOMES.reduce((sum, key) => sum + (confirmation[key] as number), 0);
  if (ended !== confirmation["rerun"]) return fail(`confirmation counts ${ended} rerun outcome(s), but ${confirmation["rerun"]} rerun(s)`);
  const digest = value["statusDigest"];
  if (digest !== null && !(typeof digest === "string" && /^[0-9a-f]{64}$/.test(digest))) return fail("statusDigest is neither a SHA-256 in hex nor null");
  const summary = value as unknown as Summary;
  const survived = (summary.outcomes["Survived"] ?? 0) + (summary.outcomes["NoCoverage"] ?? 0);
  if (survived !== summary.unexplained.length) {
    return fail(`outcomes count ${survived} unexplained survivor(s), but unexplained lists ${summary.unexplained.length}`);
  }
  if ((summary.outcomes["Timeout"] ?? 0) !== summary.timeouts.length) {
    return fail(`outcomes count ${summary.outcomes["Timeout"]} Timeout(s), but timeouts lists ${summary.timeouts.length}`);
  }
  if ((summary.outcomes["Unconfirmed"] ?? 0) !== summary.unconfirmed.length) {
    return fail(`outcomes count ${summary.outcomes["Unconfirmed"]} unconfirmed kill(s), but unconfirmed lists ${summary.unconfirmed.length}`);
  }
  if (summary.stands !== (summary.problems.length === 0)) {
    return fail(`stands is ${summary.stands}, but problems lists ${summary.problems.length}`);
  }
  return { ok: true, value: summary };
}

/** How many days back a daily run looks for the newest full run, which must have stood. */
export const FULL_RUN_DAYS = 8;
const DAY_MS = 24 * 60 * 60 * 1000;
/** The workflow whose runs are read. */
export const WORKFLOW_PATH = ".github/workflows/scheduled.yml";
/** The events of a full run: the weekly schedule, or a run started by hand. */
export const FULL_RUN_EVENTS = ["schedule", "workflow_dispatch"] as const;
/** The jobs of a full run that must have succeeded: the mutation run's report, and the alarm that judged it, whose result is its decision alone. */
export const FULL_RUN_JOBS = ["mutation / report", "alarm"] as const;
/** What this check cannot see, which every alarm it raises names. */
export const FULL_RUN_LIMIT =
  "This check cannot see a schedule that GitHub has switched off, as it does to the schedules of a public repository after 60 days without activity: no daily run then starts, and nothing raises this alarm.";
/** The way out when the newest full run's job `alarm` failed, as it does on a forge alarm. A re-run reads the pin of its own commit. */
export const RERUN_ALARM =
  "If its job `alarm` failed on a forge answer: once GitHub gives the pinned answers again, as after a call it left unanswered, re-run that job, since this check reads the latest attempt of each job; once a pull request has moved the pin on `main` instead, start a new full run on `main` by hand, with the mutation run, since a re-run compares with the pin of its own commit.";

/** A job of a run, as GitHub lists it. */
export interface RunJob {
  readonly name: string;
  readonly status: string;
  readonly conclusion: string | null;
}

/** A run of the workflow, as GitHub lists it, with its jobs. */
export interface WorkflowRun {
  readonly id: number;
  readonly path: string;
  readonly branch: string | null;
  readonly event: string;
  readonly status: string;
  readonly conclusion: string | null;
  /** When its event was created, in milliseconds since the epoch. */
  readonly created: number;
  readonly url: string;
  readonly jobs: readonly RunJob[];
}

const ISO_TIME = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/;
const RUN_URL = /^https:\/\/github\.com\/[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+\/actions\/runs\/(\d+)$/;

/** Reads GitHub's listing of a workflow's runs, one page, or says why it is not one. */
export function parseRunList(text: string): Read<Omit<WorkflowRun, "jobs">[]> {
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    return { ok: false, why: `the listing of runs is not JSON (${error instanceof Error ? error.message : String(error)})` };
  }
  if (!isObject(value) || !isCount(value["total_count"]) || !Array.isArray(value["workflow_runs"])) return { ok: false, why: "the listing of runs has no total_count and workflow_runs" };
  const listed = value["workflow_runs"];
  if (value["total_count"] > listed.length) return { ok: false, why: `the listing counts ${value["total_count"]} run(s) but holds ${listed.length}: it is read as one page` };
  const runs: Omit<WorkflowRun, "jobs">[] = [];
  for (const [i, run] of listed.entries()) {
    const where = `workflow_runs[${i}]`;
    if (!isObject(run)) return { ok: false, why: `${where} is not an object` };
    if (!isPlace(run["id"])) return { ok: false, why: `${where}.id is not a whole number from 1` };
    for (const key of ["path", "event", "status"]) {
      if (!isText(run[key])) return { ok: false, why: `${where}.${key} is not a string` };
    }
    for (const key of ["head_branch", "conclusion"]) {
      if (!isTextOrNull(run[key])) return { ok: false, why: `${where}.${key} is neither a string nor null` };
    }
    const created = run["created_at"];
    if (!isText(created) || !ISO_TIME.test(created) || Number.isNaN(Date.parse(created))) return { ok: false, why: `${where}.created_at is no time in UTC` };
    const url = run["html_url"];
    const match = isText(url) ? RUN_URL.exec(url) : null;
    if (match === null || match[1] !== String(run["id"])) return { ok: false, why: `${where}.html_url is not the address of run ${String(run["id"])}` };
    runs.push({
      id: run["id"],
      path: run["path"] as string,
      branch: run["head_branch"] as string | null,
      event: run["event"] as string,
      status: run["status"] as string,
      conclusion: run["conclusion"] as string | null,
      created: Date.parse(created),
      url: url as string,
    });
  }
  return { ok: true, value: runs };
}

/** Reads GitHub's listing of a run's jobs, one page, or says why it is not one. */
export function parseJobList(text: string): Read<RunJob[]> {
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    return { ok: false, why: `the listing of jobs is not JSON (${error instanceof Error ? error.message : String(error)})` };
  }
  if (!isObject(value) || !isCount(value["total_count"]) || !Array.isArray(value["jobs"])) return { ok: false, why: "the listing of jobs has no total_count and jobs" };
  const listed = value["jobs"];
  if (value["total_count"] > listed.length) return { ok: false, why: `the listing counts ${value["total_count"]} job(s) but holds ${listed.length}: it is read as one page` };
  const jobs: RunJob[] = [];
  for (const [i, job] of listed.entries()) {
    if (!isObject(job) || !isText(job["name"]) || !isText(job["status"]) || !isTextOrNull(job["conclusion"])) return { ok: false, why: `jobs[${i}] has no name, status and conclusion` };
    jobs.push({ name: job["name"], status: job["status"], conclusion: job["conclusion"] });
  }
  return { ok: true, value: jobs };
}

/** Reads the listing the workflow saved: `runs.json`, and `jobs/<id>.json` for each run it lists. */
export function readRuns(dir: string, read: (file: string) => Read<string>): Read<WorkflowRun[]> {
  const listing = read(path.join(dir, "runs.json"));
  if (!listing.ok) return listing;
  const runs = parseRunList(listing.value);
  if (!runs.ok) return runs;
  const withJobs: WorkflowRun[] = [];
  for (const run of runs.value) {
    const text = read(path.join(dir, "jobs", `${run.id}.json`));
    if (!text.ok) return text;
    const jobs = parseJobList(text.value);
    if (!jobs.ok) return { ok: false, why: `run ${run.id}: ${jobs.why}` };
    withJobs.push({ ...run, jobs: jobs.value });
  }
  return { ok: true, value: withJobs };
}

/** The calls of FORGE_CALLS (scripts/check-lines.ts), by the name of the file that holds each answer. */
export const FORGE_CALL_NAMES = Object.keys(FORGE_CALLS) as ForgeCall[];

/** The answers of the calls of FORGE_CALLS: each its text, or why it could not be read. */
export type ForgeAnswers = Readonly<Record<ForgeCall, Read<string>>>;

/** Reads the answers the workflow saved, `<call>.json` for each call, which it writes only when the call succeeds. */
export function readForge(dir: string, read: (file: string) => Read<string>): ForgeAnswers {
  const answers = {} as Record<ForgeCall, Read<string>>;
  for (const call of FORGE_CALL_NAMES) answers[call] = read(path.join(dir, `${call}.json`));
  return answers;
}

/** Where this script reads the pin of the forge's answers: scripts/forge-answers.json of its own checkout. */
export const PIN_PATH = fileURLToPath(new URL("forge-answers.json", import.meta.url));

/** How many places where an answer differs from its pin the alarm lists, for each call. */
export const PLACES_CAP = 20;

const placeOf = (at: string): string => (at === "" ? "the whole answer" : code(at));
const valueOf = (value: unknown): string => (value === undefined ? "absent" : code(JSON.stringify(value)));

/**
 * Why GitHub's answers do not stand, default-deny: for each call of FORGE_CALLS, a pin (the text of
 * scripts/forge-answers.json, `pins`) that cannot be read is one reason, and so is an answer that
 * cannot be read or is not JSON, each naming the forge settings that rest on the answer; an answer
 * that differs from its pin at any place (pinDifferences of scripts/check-lines.ts) is one reason
 * that names those settings, then one for each place, at most PLACES_CAP, and one for the rest.
 * Where the answer of a ruleset differs at its version, `updated_at`, the first of these says that
 * its bypass list must be read again. Empty exactly when the pin can be read, each of its entries
 * included, and every answer's canonical text equals its pin's.
 */
export function forgeReasons(answers: ForgeAnswers, pins: Read<string>): string[] {
  const pinned: Readonly<Record<ForgeCall, Got<ForgePin>>> = pins.ok
    ? readPins(pins.value)
    : (Object.fromEntries(FORGE_CALL_NAMES.map((call) => [call, { ok: false, why: pins.why }])) as Record<ForgeCall, Got<ForgePin>>);
  const reasons: string[] = [];
  for (const call of FORGE_CALL_NAMES) {
    const get = `\`GET ${FORGE_CALLS[call]}\``;
    const unknown = `so whether GitHub still has the forge setting(s) ${restingOn(call).map((name) => `\`${name}\``).join(", ")} is not known`;
    const pin = pinned[call];
    if (!pin.ok) {
      reasons.push(`The pin of ${get} in ${PIN_FILE} cannot be read, ${unknown}: ${code(pin.why)}.`);
      continue;
    }
    const answer = answers[call];
    let parsed: unknown;
    let why: string | undefined;
    if (!answer.ok) {
      why = answer.why;
    } else {
      try {
        parsed = JSON.parse(answer.value);
      } catch (error) {
        why = `it is not JSON: ${error instanceof Error ? error.message : String(error)}`;
      }
    }
    if (why !== undefined) {
      reasons.push(`The answer of ${get} cannot be read, ${unknown}: ${code(why)}.`);
      continue;
    }
    const differences = pinDifferences(pin.value.answer, parsed);
    if (differences.length === 0) continue;
    // An edit of a ruleset moves its version, and the pin of a new version needs a new reading of its bypass list.
    const ruleset = (Object.keys(FORGE_RULESETS) as (keyof typeof FORGE_RULESETS)[]).find((name) => FORGE_RULESETS[name] === call);
    const moved =
      ruleset !== undefined && differences.some((each) => each.at === "/updated_at")
        ? ` The version of the ruleset \`${ruleset}\`, its \`updated_at\`, moved, so its bypass list must be read again: that pull request also gives Norman's reading of the new version's list, which every Check line citing the list restates.`
        : "";
    reasons.push(`The answer of ${get} differs from its pin in ${PIN_FILE} at ${differences.length} place(s), ${unknown}. If GitHub changed on purpose, a pull request moves the pin.${moved}`);
    for (const each of differences.slice(0, PLACES_CAP)) reasons.push(`In the answer of ${get}, ${placeOf(each.at)} was ${valueOf(each.pinned)} in the pin and is ${valueOf(each.now)}.`);
    if (differences.length > PLACES_CAP) reasons.push(`In the answer of ${get}, ${differences.length - PLACES_CAP} more place(s) differ from the pin.`);
  }
  return reasons;
}

/** Whether a run ran the mutation run: a job of the call of mutation.yml that was not skipped. */
const ranMutation = (run: WorkflowRun): boolean => run.jobs.some((job) => (job.name === "mutation" || job.name.startsWith("mutation / ")) && job.conclusion !== "skipped");

const iso = (ms: number): string => new Date(ms).toISOString().replace(/\.\d{3}Z$/, "Z");

export interface FullRunCheck {
  /** Why the newest full run does not stand, or why there is none; empty when it stands. */
  readonly reasons: readonly string[];
  /** The newest completed full run, when it stood. */
  readonly run: WorkflowRun | undefined;
}

/**
 * The newest full run of the scheduled checks on `main`: of the runs of the workflow on `main`,
 * scheduled or started by hand, created within FULL_RUN_DAYS of `now`, that ran the mutation run,
 * the newest completed one must have stood, each of FULL_RUN_JOBS a success. The run's conclusion is
 * not read, since its job `issue` may fail where the checks stood. A run still in progress waits for
 * the next day; a cancelled run did not stand. A run on a tag named `main` has `main` for its branch
 * too, and would count: only a writer can push such a tag, and the job `issue` compares the full
 * ref, `refs/heads/main`.
 */
export function checkFullRuns(runs: readonly WorkflowRun[], now: number): FullRunCheck {
  const since = now - FULL_RUN_DAYS * DAY_MS;
  const full = runs
    .filter((run) => run.path === WORKFLOW_PATH && run.branch === "main" && (FULL_RUN_EVENTS as readonly string[]).includes(run.event) && run.created >= since && ranMutation(run))
    .sort((a, b) => b.created - a.created || b.id - a.id);
  const newest = full.find((run) => run.status === "completed");
  if (newest === undefined) {
    return {
      reasons: [`No full run of the scheduled checks on \`main\` has completed since ${iso(since)}, ${FULL_RUN_DAYS} days ago: the weekly run of Sunday 18:17 UTC did not start, did not finish, or did not run the mutation run. ${FULL_RUN_LIMIT}`],
      run: undefined,
    };
  }
  const failed = [
    ...FULL_RUN_JOBS.flatMap((name) => {
      const job = newest.jobs.find((each) => each.name === name);
      if (job === undefined) return [`it has no job \`${name}\``];
      return job.conclusion === "success" ? [] : [`its job \`${name}\` ended \`${job.conclusion}\``];
    }),
  ];
  if (failed.length > 0) {
    const rerun = failed.some((each) => each.startsWith("its job `alarm` ended")) ? ` ${RERUN_ALARM}` : "";
    return {
      reasons: [`The newest full run of the scheduled checks on \`main\`, ${newest.url}, created ${iso(newest.created)}, did not stand: ${failed.join(", ")}.${rerun} ${FULL_RUN_LIMIT}`],
      run: undefined,
    };
  }
  return { reasons: [], run: newest };
}

export interface Inputs {
  readonly todos: JobResult;
  readonly mutation: JobResult;
  readonly expectMutation: boolean;
  /** summary.json as read: its text, or why it could not be read. */
  readonly summary: Read<string>;
  /** The runs of the workflow on `main` of the last FULL_RUN_DAYS days, with their jobs, or why they could not be read. */
  readonly runs: Read<readonly WorkflowRun[]>;
  /** The saved answers of the calls that show the forge settings (readForge). */
  readonly forge: ForgeAnswers;
  /** The text of the pin of those answers, scripts/forge-answers.json, or why it could not be read. */
  readonly pins: Read<string>;
  /** The time of the decision, in milliseconds since the epoch. */
  readonly now: number;
}

export interface Decision {
  readonly alarm: boolean;
  readonly reasons: readonly string[];
  /** The summary, when the mutation run was due and its summary.json is well formed. */
  readonly summary: Summary | undefined;
  /** The newest full run, when the mutation run was not due and that run stood. */
  readonly fullRun: WorkflowRun | undefined;
}

/** The decision itself: an alarm unless every condition of the header is shown. */
export function decide(inputs: Inputs): Decision {
  const reasons: string[] = [];
  if (inputs.todos !== "success") {
    reasons.push(`The job \`todos\`, dev-method's checks with the dates of docs/todo.md, ended \`${inputs.todos}\`: its log says which todo's trigger has come or which check failed.`);
  }
  reasons.push(...forgeReasons(inputs.forge, inputs.pins));
  if (!inputs.expectMutation) {
    if (inputs.mutation !== "skipped") {
      reasons.push(`The full mutation run was not due, yet the job \`mutation\` ended \`${inputs.mutation}\`, not \`skipped\`.`);
    }
    if (!inputs.runs.ok) {
      reasons.push(`The runs of the scheduled checks on \`main\` cannot be read, so whether the newest full run stood is not known: ${code(inputs.runs.why)}. ${FULL_RUN_LIMIT}`);
      return { alarm: true, reasons, summary: undefined, fullRun: undefined };
    }
    const full = checkFullRuns(inputs.runs.value, inputs.now);
    reasons.push(...full.reasons);
    return { alarm: reasons.length > 0, reasons, summary: undefined, fullRun: full.run };
  }
  if (inputs.mutation !== "success") {
    reasons.push(`The full mutation run ended \`${inputs.mutation}\`: its plan, a shard or its report job failed.`);
  }
  if (!inputs.summary.ok) {
    reasons.push(`The mutation report's summary.json cannot be read: ${code(inputs.summary.why)}.`);
    return { alarm: true, reasons, summary: undefined, fullRun: undefined };
  }
  const parsed = parseSummary(inputs.summary.value);
  if (!parsed.ok) {
    reasons.push(`The mutation report's summary.json is malformed: ${code(parsed.why)}.`);
    return { alarm: true, reasons, summary: undefined, fullRun: undefined };
  }
  const summary = parsed.value;
  if (summary.scope !== "full") reasons.push(`summary.json is of a ${code(JSON.stringify(summary.scope))} run, not a full one.`);
  if (summary.gate) reasons.push("summary.json is of a gate run, not of the scheduled full run.");
  // The scheduled run takes no bound_scale, so a summary at another scale shows a fault in how the
  // run was started, though the outcomes do not depend on the scale.
  if (summary.boundScale !== 1) reasons.push(`summary.json is of a run at bound scale ${code(JSON.stringify(summary.boundScale))}, not 1, which the scheduled run always takes.`);
  if (!summary.stands) reasons.push(`The mutation run does not stand: ${summary.problems.length} problem(s), listed below.`);
  if (summary.planned === 0) reasons.push("The full mutation run planned no mutant.");
  if (summary.unexplained.length > 0) reasons.push(`${summary.unexplained.length} unexplained survivor(s), listed below.`);
  if (summary.timeouts.length > 0) reasons.push(`${summary.timeouts.length} Timeout(s), listed below.`);
  if (summary.refuted.length > 0) reasons.push(`${summary.refuted.length} refuted equivalence comment(s), listed below.`);
  if (summary.unconfirmed.length > 0) reasons.push(`${summary.unconfirmed.length} unconfirmed kill(s), each listed below with why its rerun did not confirm it.`);
  const errors = ERRORS.map((status) => summary.outcomes[status] ?? 0);
  if (errors.some((count) => count > 0)) {
    reasons.push(`${errors.reduce((a, b) => a + b, 0)} mutant(s) in error, neither caught nor survived: ${ERRORS.map((status, i) => `${status} ${errors[i]}`).join(", ")}.`);
  }
  return { alarm: reasons.length > 0, reasons, summary, fullRun: undefined };
}

/** The most entries of one list the alarm's text shows; the report artifact holds them all. */
export const LIST_CAP = 50;
/**
 * The most bytes of the alarm's text in UTF-8. No character takes fewer bytes than UTF-16 units, so
 * the text also stays below the 65,536 characters of an issue's body or comment, and it stays far
 * below the 128 KiB that Linux allows one environment string, as the job issue of scheduled.yml
 * receives it. The workflow hands that job no text over this many bytes.
 */
export const TEXT_CAP = 60_000;

/**
 * Text from the run as a code span on one line, which neither mentions nor links: its line breaks
 * are escaped, it is cut at `max` characters, and its fence is longer than any run of backticks in it.
 */
export function code(text: string, max = 300): string {
  const chars = [...text.replace(/\r?\n/g, "\\n")];
  const cut = chars.length > max ? `${chars.slice(0, max).join("")}…` : chars.join("");
  const fence = "`".repeat(Math.max(0, ...(cut.match(/`+/g) ?? []).map((run) => run.length)) + 1);
  if (cut === "") return "` `";
  const pad = cut.startsWith("`") || cut.endsWith("`") ? " " : "";
  return `${fence}${pad}${cut}${pad}${fence}`;
}

const place = (m: Mutant): string => `${code(`${m.file}:${m.line}:${m.column}`)} ${code(m.mutator)} → ${code(m.replacement, 200)}`;

function listed<T>(title: string, items: readonly T[], show: (item: T) => string): string[] {
  if (items.length === 0) return [];
  const lines = ["", `### ${title}`, "", ...items.slice(0, LIST_CAP).map((item) => `- ${show(item)}`)];
  if (items.length > LIST_CAP) lines.push(`- … and ${items.length - LIST_CAP} more, in the artifact \`mutation-report\` of the run.`);
  return lines;
}

/** The alarm's text, posted as the issue's body or as a comment on it. */
export function alarmText(decision: Decision, runUrl: string): string {
  const lines = ["The scheduled checks do not stand.", "", `Run: ${runUrl}`, "", ...decision.reasons.map((reason) => `- ${reason}`)];
  const s = decision.summary;
  if (s !== undefined) {
    lines.push(
      "",
      `Mutation run: scope ${code(String(s.scope))}, commit ${code(s.commit ?? "unknown")}, ${s.planned} mutant(s) planned; ${STATUSES.map((status) => `${status} ${s.outcomes[status]}`).join(", ")}.`,
      ...listed("Problems", s.problems, (problem) => code(problem, 500)),
      ...listed("Unexplained survivors", s.unexplained, place),
      ...listed("Timeouts", s.timeouts, place),
      ...listed("Unconfirmed kills", s.unconfirmed, (m) => `${place(m)}: ${code(m.why)}`),
      ...listed("Refuted equivalence comments", s.refuted, (m) => `${place(m)}, named at ${code(m.comment)}`),
    );
  }
  lines.push(
    "",
    "Each unexplained survivor and each Timeout is killed by a test or, where no test can tell it from the original, ignored by a comment that gives its reason ([[mutation-triage]]). An unconfirmed kill is read with its reason: one past a shard's limit or without a rerun points at the run, which runs again once that is mended; one whose rerun did not stop on an assertion or on time gets a test that catches it by an assertion. A todo whose trigger has come is done, moved to a new date with the reason, or dropped (docs/todo.md).",
  );
  return capped(lines);
}

/** The lines as one text of at most TEXT_CAP bytes in UTF-8, cut at a line with a note that says so. */
function capped(lines: readonly string[]): string {
  const bytes = (text: string): number => Buffer.byteLength(text, "utf8");
  const text = `${lines.join("\n")}\n`;
  if (bytes(text) <= TEXT_CAP) return text;
  const note = "\n… The text was cut to fit an issue: the run's summary and the artifact `mutation-report` hold all of it.\n";
  let kept = "";
  let size = bytes(note);
  for (const line of lines) {
    size += bytes(line) + 1;
    if (size > TEXT_CAP) break;
    kept += `${line}\n`;
  }
  return `${kept}${note}`;
}

/** The title of the alarm issue, which the workflow opens. */
export const ALARM_TITLE = "Scheduled checks need attention";
/** The author of an issue the workflow opens with its GITHUB_TOKEN, as GitHub's REST API gives it. */
export const ALARM_AUTHOR = { login: "github-actions[bot]", id: 41898282, type: "Bot" } as const;

/**
 * The open alarm issues, oldest first, from the pages of `GET /repos/{owner}/{repo}/issues?state=open`
 * that `gh api --paginate --slurp` gives: each issue, not a pull request, that is open, whose title
 * is exactly ALARM_TITLE and whose author is ALARM_AUTHOR by login, id and type. Anyone may open an
 * issue with that title on a public repository, and a `[bot]` login is none a person can take. Every
 * field it reads must be there with its type, or it says why the pages cannot be read.
 */
export function alarmIssues(text: string): Read<number[]> {
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    return { ok: false, why: `the issues are not JSON (${error instanceof Error ? error.message : String(error)})` };
  }
  if (!Array.isArray(value)) return { ok: false, why: "the issues are not an array of pages" };
  const found = new Set<number>();
  for (const [p, page] of value.entries()) {
    if (!Array.isArray(page)) return { ok: false, why: `page ${p} is not an array` };
    for (const [i, issue] of page.entries()) {
      const where = `page ${p}, issue ${i}`;
      if (!isObject(issue)) return { ok: false, why: `${where} is not an object` };
      if (!isPlace(issue["number"])) return { ok: false, why: `${where}: number is not a whole number from 1` };
      if (!isText(issue["title"]) || !isText(issue["state"])) return { ok: false, why: `${where}: title or state is not a string` };
      const user = issue["user"];
      if (!isObject(user) || !isText(user["login"]) || !isPlace(user["id"]) || !isText(user["type"])) return { ok: false, why: `${where}: user has no login, id and type` };
      if ("pull_request" in issue && !isObject(issue["pull_request"])) return { ok: false, why: `${where}: pull_request is not an object` };
      if (
        !("pull_request" in issue) &&
        issue["state"] === "open" &&
        issue["title"] === ALARM_TITLE &&
        user["login"] === ALARM_AUTHOR.login &&
        user["id"] === ALARM_AUTHOR.id &&
        user["type"] === ALARM_AUTHOR.type
      ) {
        found.add(issue["number"]);
      }
    }
  }
  return { ok: true, value: [...found].sort((a, b) => a - b) };
}

/** The comment that closes the alarm issue: the run whose checks stand, the full run they stand on, and the forge's answers. */
export function standText(runUrl: string, fullRunUrl: string): string {
  const lines = ["The scheduled checks stand again, so this issue is closed.", "", `Run: ${runUrl}`];
  lines.push("", fullRunUrl === runUrl ? "This run is the full run, and it stood." : `The newest full run, which stood: ${fullRunUrl}`);
  lines.push("", `GitHub's answer to each of the ${FORGE_CALL_NAMES.length} forge calls equals its pin in ${PIN_FILE}, which check-lines holds to show each of the ${FORGE.size} forge settings.`);
  return `${lines.join("\n")}\n`;
}

export interface Output {
  readonly out: (line: string) => void;
  readonly err: (line: string) => void;
}

const USAGE = "usage: node scripts/scheduled-alarm.ts --todos <result> --mutation <result> --expect-mutation true|false --summary <path> --runs <dir> --forge <dir> --run-url <url> --out <path>";
const KEYS = ["--todos", "--mutation", "--expect-mutation", "--summary", "--runs", "--forge", "--run-url", "--out"] as const;

const isJobResult = (value: string): value is JobResult => (JOB_RESULTS as readonly string[]).includes(value);

/** Reads a file's text, or says why it cannot. */
export function readText(file: string): Read<string> {
  try {
    return { ok: true, value: fs.readFileSync(file, "utf8") };
  } catch (error) {
    const code = isObject(error) && typeof error["code"] === "string" ? error["code"] : undefined;
    return { ok: false, why: code === "ENOENT" ? `${file} is missing` : `${file}: ${error instanceof Error ? error.message : String(error)}` };
  }
}

/** The command line. Returns the exit code: 0 with a decision, 2 when an argument cannot be read. */
export function main(
  argv: readonly string[],
  io: Output,
  read: (file: string) => Read<string> = readText,
  write: (file: string, text: string) => void = (file, text) => fs.writeFileSync(file, text),
  now: () => number = Date.now,
): number {
  if (argv[0] === "--forge-calls") {
    if (argv.length !== 1) {
      io.err("usage: node scripts/scheduled-alarm.ts --forge-calls");
      return 2;
    }
    for (const call of FORGE_CALL_NAMES) io.out(`${call} ${FORGE_CALLS[call]}`);
    return 0;
  }
  if (argv[0] === "--alarm-issues") {
    if (argv.length !== 2) {
      io.err("usage: node scripts/scheduled-alarm.ts --alarm-issues <path>");
      return 2;
    }
    const text = read(argv[1]!);
    const issues = text.ok ? alarmIssues(text.value) : text;
    if (!issues.ok) {
      io.err(`scheduled-alarm: the open issues cannot be read: ${issues.why}`);
      return 2;
    }
    for (const number of issues.value) io.out(String(number));
    return 0;
  }
  const given = new Map<string, string>();
  for (let i = 0; i < argv.length; i += 2) {
    const key = argv[i]!;
    const value = argv[i + 1];
    if (!(KEYS as readonly string[]).includes(key) || given.has(key) || value === undefined) {
      io.err(`scheduled-alarm: unexpected argument "${key}"`);
      io.err(USAGE);
      return 2;
    }
    given.set(key, value);
  }
  const missing = KEYS.filter((key) => !given.has(key));
  if (missing.length > 0) {
    io.err(`scheduled-alarm: missing ${missing.join(", ")}`);
    io.err(USAGE);
    return 2;
  }
  const forge = given.get("--forge")!;
  if (!path.isAbsolute(forge)) {
    io.err(`scheduled-alarm: --forge "${forge}" is not an absolute path; the workflow gives the directory it made for this run`);
    return 2;
  }
  const todos = given.get("--todos")!;
  const mutation = given.get("--mutation")!;
  const expect = given.get("--expect-mutation")!;
  for (const [key, value] of [["--todos", todos], ["--mutation", mutation]] as const) {
    if (!isJobResult(value)) {
      io.err(`scheduled-alarm: ${key} "${value}" is none of ${JOB_RESULTS.join(", ")}`);
      return 2;
    }
  }
  if (expect !== "true" && expect !== "false") {
    io.err(`scheduled-alarm: --expect-mutation "${expect}" is neither true nor false`);
    return 2;
  }
  const expectMutation = expect === "true";
  const decision = decide({
    todos: todos as JobResult,
    mutation: mutation as JobResult,
    expectMutation,
    summary: expectMutation ? read(given.get("--summary")!) : { ok: false, why: "not due" },
    runs: expectMutation ? { ok: false, why: "not read on a full run" } : readRuns(given.get("--runs")!, read),
    forge: readForge(forge, read),
    pins: read(PIN_PATH),
    now: now(),
  });
  const runUrl = given.get("--run-url")!;
  if (decision.alarm) {
    write(given.get("--out")!, alarmText(decision, runUrl));
    for (const reason of decision.reasons) io.err(`::error::${reason}`);
    io.out("alarm=true");
    return 0;
  }
  const fullRun = decision.fullRun?.url ?? runUrl;
  write(given.get("--out")!, standText(runUrl, fullRun));
  io.out("alarm=false");
  io.out(`full_run=${fullRun}`);
  return 0;
}

if (process.argv[1] !== undefined && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  process.exitCode = main(process.argv.slice(2), {
    out: (line) => console.log(line),
    err: (line) => console.error(line),
  });
}
