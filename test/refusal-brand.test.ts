import assert from "node:assert/strict";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import type { M1Result } from "../src/engine.ts";
import { GuardError, guardError, guardOf, refused, relayed, relayedError } from "../src/guards.ts";

// A refusal value carries its guard only if refused or relayed built it (K8). The brand of
// src/guards.ts makes tsc reject any other construction; this file shows what tsc rejects, and
// checks, from the types src declares, the ways around tsc that the brand cannot close itself.

const ROOT = join(fileURLToPath(import.meta.url), "..", "..");
const SRC = join(ROOT, "src");

function test_tsc_rejects_a_refusal_that_no_guard_built(): void {
  const tagged: M1Result = refused("G16", { ok: false, violation: "M2-not-refuted", reason: "r" });
  // @ts-expect-error a refusal literal carries no brand, as it carries no guard
  const bare: M1Result = { ok: false, violation: "M2-not-refuted", reason: "r" };
  // @ts-expect-error a spread copy drops the brand, as it drops the guard
  const copy: M1Result = { ...tagged };
  assert.equal(guardOf(tagged), "G16");
  assert.equal(guardOf(bare), undefined);
  assert.equal(guardOf(copy), undefined);
  // A relay needs a source that carries a guard: a refusal value or a GuardError.
  assert.equal(guardOf(relayed(tagged, { ok: false })), "G16");
  // @ts-expect-error an unbranded object is no relay source
  relayed({ ok: false }, { ok: false });
  // @ts-expect-error neither is a plain Error
  relayedError(new Error("e"), "m");
  assert.equal(guardOf(relayedError(guardError("G01", "e"), "m")), "G01");
  // GuardError's constructor asks for a token that only guards.ts can name.
  // @ts-expect-error a GuardError built outside guards.ts
  assert.ok(new GuardError("G01", "m") instanceof Error);
}

type Src = { readonly checker: ts.TypeChecker; readonly files: readonly ts.SourceFile[] };

function src(): Src {
  const config = ts.readConfigFile(join(ROOT, "tsconfig.json"), ts.sys.readFile);
  const parsed = ts.parseJsonConfigFileContent(config.config, ts.sys, ROOT);
  const inSrc = (f: string): boolean => f.startsWith(SRC.replaceAll("\\", "/")) || f.startsWith(SRC);
  const program = ts.createProgram(parsed.fileNames.filter(inSrc), parsed.options);
  const files = program.getSourceFiles().filter((sf) => inSrc(sf.fileName) && !sf.fileName.endsWith("/guards.ts"));
  return { checker: program.getTypeChecker(), files };
}

const isBrand = (t: ts.Type): boolean =>
  t.symbol?.name === "RefusalBrand" && (t.symbol.declarations ?? []).some((d) => d.getSourceFile().fileName.endsWith("/guards.ts"));

/**
 * The types a type is made of: union members and type arguments, transitively, and intersection
 * members too when `intersections` holds (the inner object of a Refused<…> is not a branch of its own).
 */
function parts(checker: ts.TypeChecker, root: ts.Type, intersections = false): ts.Type[] {
  const seen = new Set<ts.Type>();
  const visit = (t: ts.Type): void => {
    if (seen.has(t)) return;
    seen.add(t);
    if (t.isUnion() || (intersections && t.isIntersection())) t.types.forEach(visit);
    if (t.flags & ts.TypeFlags.Object && (t as ts.ObjectType).objectFlags & ts.ObjectFlags.Reference) {
      checker.getTypeArguments(t as ts.TypeReference).forEach(visit);
    }
  };
  visit(root);
  return [...seen];
}

const at = (node: ts.Node): string => {
  const sf = node.getSourceFile();
  return `${sf.fileName.slice(sf.fileName.lastIndexOf("/") + 1)}:${sf.getLineAndCharacterOfPosition(node.getStart()).line + 1}`;
};

function forEachNode(files: readonly ts.SourceFile[], f: (node: ts.Node) => void): void {
  const visit = (node: ts.Node): void => {
    f(node);
    ts.forEachChild(node, visit);
  };
  files.forEach(visit);
}

function test_every_refused_branch_of_a_declared_return_type_is_branded(): void {
  // Driven by the return types src declares, not by a list: a result type whose refused branch
  // (an object with ok: false) lacks the brand would let a refusal escape its guard unseen.
  const { checker, files } = src();
  const unbranded: string[] = [];
  let branded = 0;
  forEachNode(files, (node) => {
    if (!ts.isFunctionLike(node) || !("body" in node) || node.body === undefined) return;
    const signature = checker.getSignatureFromDeclaration(node);
    if (signature === undefined) return;
    for (const t of parts(checker, checker.getReturnTypeOfSignature(signature))) {
      if (t.isUnion()) continue;
      const ok = checker.getPropertyOfType(t, "ok");
      if (ok === undefined || checker.typeToString(checker.getTypeOfSymbolAtLocation(ok, node)) !== "false") continue;
      if (t.isIntersection() && t.types.some(isBrand)) branded += 1;
      else unbranded.push(`${at(node)}: ${checker.typeToString(t)}`);
    }
  });
  assert.deepEqual(unbranded, [], "every refused branch of a return type is Refused<…>");
  assert.ok(branded > 0, "the check sees the branded result types");
}

function test_no_cast_in_src_produces_a_refusal_type(): void {
  // A cast is the one construction tsc lets through; none in src may name a type that carries the brand.
  const { checker, files } = src();
  const casts: string[] = [];
  let seen = 0;
  forEachNode(files, (node) => {
    if (!ts.isAsExpression(node) && !ts.isTypeAssertionExpression(node)) return;
    if (ts.isConstTypeReference(node.type)) return;
    seen += 1;
    if (parts(checker, checker.getTypeFromTypeNode(node.type), true).some(isBrand)) casts.push(`${at(node)}: ${node.getText()}`);
  });
  assert.deepEqual(casts, [], "no cast builds a refusal value");
  assert.ok(seen > 0, "the check sees the casts of src");
}

function test_a_reason_returned_from_a_caught_error_is_a_guard_message(): void {
  // A refusal that is not an object cannot carry the brand. theoremRefusal returns one, a string, and
  // keeps that public type; what holds it to a guard is that the string is the message of a
  // GuardError. Driven by the declared return types: every function of the public surface whose
  // return type admits a string may return the message of a caught error only from a GuardError.
  const { checker, files } = src();
  const exported = (node: ts.Node): boolean => {
    const owner = ts.isMethodDeclaration(node) ? node.parent : node;
    const modifiers = ts.canHaveModifiers(owner) ? (ts.getModifiers(owner) ?? []) : [];
    const isPublic = !ts.isMethodDeclaration(node) || (!ts.isPrivateIdentifier(node.name) && !(ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.PrivateKeyword));
    return isPublic && modifiers.some((m) => m.kind === ts.SyntaxKind.ExportKeyword);
  };
  const foreign: string[] = [];
  let checked = 0;
  forEachNode(files, (node) => {
    if (!(ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node)) || node.body === undefined || !exported(node)) return;
    const signature = checker.getSignatureFromDeclaration(node);
    if (signature === undefined) return;
    const returned = checker.getReturnTypeOfSignature(signature);
    if (!parts(checker, returned).some((t) => (t.flags & ts.TypeFlags.StringLike) !== 0)) return;
    const visit = (n: ts.Node): void => {
      if (ts.isFunctionLike(n)) return; // a nested function returns for itself
      if (ts.isReturnStatement(n) && n.expression !== undefined) {
        const reads = (e: ts.Node): void => {
          if (ts.isPropertyAccessExpression(e) && e.name.text === "message") {
            checked += 1;
            const receiver = checker.getTypeAtLocation(e.expression);
            if (receiver.symbol?.name !== "GuardError") foreign.push(`${at(e)}: ${e.getText()}`);
          }
          ts.forEachChild(e, reads);
        };
        reads(n.expression);
      }
      ts.forEachChild(n, visit);
    };
    ts.forEachChild(node.body, visit);
  });
  assert.deepEqual(foreign, [], "a returned reason read from an error is a GuardError's message");
  assert.ok(checked > 0, "the check sees theoremRefusal's reason");
}

test("tsc rejects a refusal that no guard built", test_tsc_rejects_a_refusal_that_no_guard_built);
test("every refused branch of a declared return type is branded", test_every_refused_branch_of_a_declared_return_type_is_branded);
test("no cast in src produces a refusal type", test_no_cast_in_src_produces_a_refusal_type);
test("a reason returned from a caught error is a guard's message", test_a_reason_returned_from_a_caught_error_is_a_guard_message);
