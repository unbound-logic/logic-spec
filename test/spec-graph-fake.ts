// A root that certifies a fake spec-graph ([[spec-graph-certified]]), for the tests of scripts/register-form.ts and
// scripts/release-gate.ts: a CRLF package-lock.json whose key of spec-graph is at line 4 and whose entry holds the keys of
// 0.30.0's, an installed package, and a record that carries the certifies line at line 5 and the version in its name.

import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import type { CertifiedSpecGraph } from "../scripts/register-form.ts";

/** The folder of the installed package under a root, as the findings name it. */
export const PACKAGE = "node_modules/@spec-family/spec-graph";
/** The version of the fake spec-graph. */
export const FAKE_VERSION = "9.8.7";

/** What a fake root may change: the version, the bin its package.json names, and the record's name. */
export interface Fake {
  readonly version?: string;
  readonly bin?: string;
  readonly record?: string;
}

/** The files of a fake package, by their paths inside it: a package.json naming `bin`, and a bin. */
export function fakeFiles(version: string = FAKE_VERSION, bin = "bin/spec-graph.js"): Record<string, string> {
  return {
    "package.json": `${JSON.stringify({ name: "@spec-family/spec-graph", version, type: "module", bin: { "spec-graph": bin } }, null, 2)}\n`,
    "bin/spec-graph.js": "#!/usr/bin/env node\nprocess.exit(0);\n",
  };
}

function sha256(bytes: string | Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

/**
 * The digest of `files` by its definition, not by a walk of a folder: the sha256 of the lines `<sha256> *<path>\n`, the paths
 * in the order of their UTF-8 bytes, which is the order of `LC_ALL=C sort`.
 */
export function oracleDigest(files: Record<string, string | Uint8Array>): string {
  const paths = Object.keys(files).sort((a, b) => Buffer.compare(Buffer.from(a, "utf8"), Buffer.from(b, "utf8")));
  return sha256(paths.map((file) => `${sha256(files[file]!)} *${file}\n`).join(""));
}

/** The lockfile entry of a fake spec-graph, with exactly the keys of 0.30.0's entry. */
export function lockEntry(version: string = FAKE_VERSION): Record<string, unknown> {
  return {
    version,
    resolved: `https://registry.npmjs.org/@spec-family/spec-graph/-/spec-graph-${version}.tgz`,
    integrity: "sha512-fake",
    dev: true,
    license: "MIT",
    bin: { "spec-graph": "bin/spec-graph.js" },
    engines: { node: ">=22" },
  };
}

/** The text of a package-lock.json holding `entry` as spec-graph's, its key at line 4, with CRLF line ends as a Windows tree has them. */
export function lockText(entry: unknown): string {
  return `${JSON.stringify({ lockfileVersion: 3, packages: { [PACKAGE]: entry } }, null, 2)}\n`.replace(/\n/g, "\r\n");
}

/** The certifies line of a version and a digest. */
export function certifiesLine(version: string, files: string): string {
  return `**Certifies:** \`@spec-family/spec-graph\` \`${version}\` \`${files}\``;
}

/** The text of a record holding `line` at line 5 and `after` at line 7. */
export function recordText(line: string, after = "Nothing else."): string {
  return `# A fake certification\n\n**Decided:** 2026-12-21 by a test.\n\n${line}\n\n${after}\n`;
}

/** Writes, under `dir`, a root that certifies a fake spec-graph, and returns its identity. */
export function certifiedRoot(dir: string, fake: Fake = {}): CertifiedSpecGraph {
  const version = fake.version ?? FAKE_VERSION;
  const record = fake.record ?? `2026-12-21-spec-graph-${version.replaceAll(".", "-")}-fake.md`;
  const files = fakeFiles(version, fake.bin);
  const put = (file: string, text: string): void => {
    fs.mkdirSync(path.dirname(path.join(dir, file)), { recursive: true });
    fs.writeFileSync(path.join(dir, file), text);
  };
  put("package-lock.json", lockText(lockEntry(version)));
  for (const [file, text] of Object.entries(files)) put(`${PACKAGE}/${file}`, text);
  const digest = oracleDigest(files);
  put(`docs/records/${record}`, recordText(certifiesLine(version, digest)));
  return { version, files: digest, record };
}
