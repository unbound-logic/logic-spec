import assert from "node:assert/strict";
import { basename, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { GUARD_IDS, type GuardId } from "../src/guards.ts";
import type { TransitionKind } from "../src/transitions.ts";
import { GUARD_OUTCOMES, type Outcome } from "./guards/outcomes.ts";

// The guard inventory (design K8, §10.1). Every refusal site of src/ names one literal guard ID, every
// guard has an outcome, and a guard classified offTransitionPath has no site that a transition can
// reach. Reachability is computed on the call graph of src/ (X1–X4 below), as a least fixed point.

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const SRC = join(ROOT, "src");

/** X1: the files whose entry points are roots, and the library files, each with its reason. */
const ROOT_FILES = ["engine.ts", "boundary.ts", "deduction.ts", "governed.ts"] as const;
const LIBRARY_FILES: Record<string, string> = {
  "syntax.ts": "items and their checks, called by the root files; no transition of its own",
  "specializations.ts": "the specializations' closure checks; a client calls them, no transition does",
  "transitions.ts": "the transition alphabet and its tags; data only",
  "gate.ts": "which acts are the evidence's and which programs hold a rule instance; tables and pure functions, no refusal site",
  "guards.ts": "the guard IDs and the tagging helpers; holds no refusal site",
  "rights.ts": "the roles, the rights tables and the policy check; data and pure checks, no refusal site",
  "plain-data.ts": "the facade's entry walk: refuses anything but plain data under G66; called by governed.ts only",
};

/** The entry points of each transition kind; tsc holds the record total over TransitionKind. */
const TRANSITION_ENTRIES: Record<TransitionKind, readonly string[]> = {
  "observe-positive": ["InquiryEngine.observePositive"],
  "observe-negative": ["InquiryEngine.observeNegative"],
  retract: ["InquiryEngine.retract"],
  "refine-boundary": ["InquiryEngine.refineBoundary"],
  "constrain-incompatibility": ["InquiryEngine.addIncompatibility"],
  "constrain-collapse": ["InquiryEngine.addStructuralCollapse"],
  "witness-cover": ["InquiryEngine.witnessCover"],
  "close-domain": ["InquiryEngine.closeDomain"],
  "close-slot": ["InquiryEngine.closeSlot"],
  "withdraw-incompatibility": ["InquiryEngine.withdraw"],
  "withdraw-collapse": ["InquiryEngine.withdraw"],
  "withdraw-cover": ["InquiryEngine.withdraw", "BoundarySystem.withdrawCover"],
  "withdraw-closure": ["InquiryEngine.withdraw"],
  "declare-boundary": ["BoundarySystem.defineBoundary"],
  "declare-disjointness": ["BoundarySystem.declareDisjoint"],
  "declare-meet": ["BoundarySystem.defineMeet"],
  "declare-cover": ["BoundarySystem.registerCover"],
  "record-theorem": ["InquiryEngine.recordTheorem", "admitVerifiedDerivation"],
};

/** X4: every call through a parameter or a property in a reachable function, with its value source. */
const INDIRECT_CALLS: Record<string, string> = {
  "boundary.ts:write": "BoundarySystem#edit's writes: every value passed is an arrow of boundary.ts (checked below)",
  "boundary.ts:config.handleFilter":
    "BoundaryConfig.handleFilter: client code, or a filter governed.ts builds from handle ids, which no party function reaches; no other src file passes one (checked below)",
  "engine.ts:this.#keptOf":
    "EvaluationSnapshot#keptOf: the engine passes an arrow of engine.ts (InquiryEngine.#evaluateRecord), a client that builds a snapshot passes its own; both are address-taken or outside src",
  "engine.ts:this.#ownWordAsideOf":
    "EvaluationSnapshot#ownWordAsideOf: the engine passes an arrow of engine.ts (InquiryEngine.#evaluateRecord), a client that builds a snapshot passes its own; both are address-taken or outside src",
  "engine.ts:this.#standingOf":
    "EvaluationSnapshot#standingOf: the engine passes an arrow of engine.ts (InquiryEngine.#evaluateRecord), a client that builds a snapshot passes its own; both are address-taken or outside src",
  "engine.ts:next": "reachable's next: reachable is not exported, and every value passed is an arrow of engine.ts (checked below)",
  "governed.ts:edit": "GovernedInquiry#declare's edit: every value passed is an arrow of governed.ts (checked below)",
  "governed.ts:run": "crossed's run: every value passed is an arrow of governed.ts, or #perform's run, itself one (checked below)",
  "syntax.ts:visitor": "walkItem's visitor: walkItem is not exported, and every value passed is an arrow of syntax.ts (checked below)",
};

/** Throws that relay a refusal raised elsewhere, keyed by file, function and text. */
const RELAY_THROWS: Record<string, string> = {
  "engine.ts|InquiryEngine.refineBoundary|throw verdict.cause.error;":
    "rethrows the error an evaluation raised, which carries its own guard",
  "engine.ts|meetIn|throw error;": "rethrows what bounds.meetStatus threw, a G43 site of boundary.ts",
  "engine.ts|coversForEvidence|throw error;":
    "rethrows a kernel fault witnessedCoversOf raised; its refusals are GuardErrors and leave the identity covers",
  "engine.ts|InquiryEngine.theoremRefusal|throw error;":
    "rethrows a kernel fault #checkTheorem raised; its refusals are GuardErrors and are returned",
  "governed.ts|crossed|throw crossing(error);": "rethrows what a kernel call threw as a fresh error with its guard (relayedError)",
  "governed.ts|GovernedInquiry.#declare|throw crossing(error);":
    "rethrows what a Declare on the live registry threw, after restore, as a fresh error with its guard (relayedError)",
};

// GuardError is constructed only in guards.ts (its constructor asks for a token no other module can
// name), so a `new GuardError` anywhere else is a cast around tsc and is refused below.
const GUARD_CALLEES = new Set(["guardError", "refused"]);
const RELAY_CALLEES = new Set(["relayed", "relayedError"]);

type FnNode = ts.SignatureDeclaration | ts.SourceFile;
type FnInfo = {
  readonly node: FnNode;
  readonly enclosing: FnNode | undefined;
  readonly direct: Set<FnNode>;
  fallbackSite: boolean;
  addressTaken: boolean;
  readonly errors: string[];
  readonly indirect: string[];
};
type Site = { readonly file: string; readonly line: number; readonly fn: FnNode; readonly guard: GuardId | "relay" };
type Analysis = {
  readonly sites: readonly Site[];
  readonly reachable: ReadonlySet<FnNode>;
  readonly roots: ReadonlySet<string>;
  readonly global: readonly string[];
  readonly infos: ReadonlyMap<FnNode, FnInfo>;
  readonly program: ts.Program;
};

const isGuardId = (text: string): text is GuardId => (GUARD_IDS as readonly string[]).includes(text);
const strip = (e: ts.Expression): ts.Expression =>
  ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e)
    ? strip(e.expression)
    : e;
const hasBody = (n: ts.Node): n is ts.SignatureDeclaration =>
  ts.isFunctionLike(n) && "body" in n && (n as { body?: ts.Node }).body !== undefined;
const isFunctionValue = (n: ts.Node): n is ts.ArrowFunction | ts.FunctionExpression =>
  ts.isArrowFunction(n) || ts.isFunctionExpression(n);

function nameOf(n: ts.Node): string | undefined {
  if (ts.isSourceFile(n)) return `<module ${basename(n.fileName)}>`;
  const member = (cls: ts.Node, name: string): string =>
    (ts.isClassLike(cls) && cls.name !== undefined ? cls.name.text : "<class>") + "." + name;
  if (ts.isConstructorDeclaration(n)) return member(n.parent, "constructor");
  if ((ts.isMethodDeclaration(n) || ts.isGetAccessor(n) || ts.isSetAccessor(n)) && ts.isClassLike(n.parent)) {
    return member(n.parent, n.name.getText());
  }
  if (ts.isFunctionDeclaration(n) && n.name !== undefined) return n.name.text;
  if (isFunctionValue(n) && ts.isVariableDeclaration(n.parent)) return n.parent.name.getText();
  return undefined;
}
function namedEnclosing(n: ts.Node): string {
  for (let c: ts.Node | undefined = n; c !== undefined; c = c.parent) {
    if (hasBody(c) || ts.isSourceFile(c)) {
      const name = nameOf(c);
      if (name !== undefined) return name;
    }
  }
  return "<module>";
}

function analyze(program: ts.Program, files: readonly string[], isRootEntry: (fn: ts.Node, file: string) => boolean): Analysis {
  const checker = program.getTypeChecker();
  const inScope = (d: ts.Node): boolean => files.includes(d.getSourceFile().fileName);
  const infos = new Map<FnNode, FnInfo>();
  const methodsByName = new Map<string, ts.SignatureDeclaration[]>();
  const sites: Site[] = [];
  const global: string[] = [];
  const pendingCha: Array<{ fn: FnInfo; name: string }> = [];
  const info = (node: FnNode, enclosing: FnNode | undefined): FnInfo => {
    const created: FnInfo = { node, enclosing, direct: new Set(), fallbackSite: false, addressTaken: false, errors: [], indirect: [] };
    infos.set(node, created);
    return created;
  };
  const resolve = (id: ts.Node): ts.Symbol | undefined => {
    const s =
      ts.isShorthandPropertyAssignment(id.parent) && id.parent.name === id
        ? checker.getShorthandAssignmentValueSymbol(id.parent)
        : checker.getSymbolAtLocation(id);
    return s !== undefined && (s.flags & ts.SymbolFlags.Alias) !== 0 ? checker.getAliasedSymbol(s) : s;
  };
  const bodies = (s: ts.Symbol): ts.SignatureDeclaration[] => {
    const out: ts.SignatureDeclaration[] = [];
    for (const d of s.declarations ?? []) {
      if (!inScope(d)) continue;
      if (hasBody(d)) out.push(d);
      else if ((ts.isVariableDeclaration(d) || ts.isPropertyAssignment(d) || ts.isPropertyDeclaration(d)) && d.initializer) {
        const init = strip(d.initializer);
        if (isFunctionValue(init)) out.push(init);
      } else if (ts.isClassDeclaration(d)) {
        for (const m of d.members) if (ts.isConstructorDeclaration(m) && m.body) out.push(m);
      }
    }
    return out;
  };
  const calleeOf = (expr: ts.Node): boolean => {
    let e = expr;
    while (ts.isParenthesizedExpression(e.parent) || ts.isNonNullExpression(e.parent)) e = e.parent;
    return (ts.isCallExpression(e.parent) || ts.isNewExpression(e.parent)) && e.parent.expression === e;
  };

  const visit = (node: ts.Node, current: FnInfo, file: string): void => {
    if (ts.isTypeNode(node) || ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) return;
    if (ts.isTypeAliasDeclaration(node) || ts.isInterfaceDeclaration(node)) return;
    let here = current;
    if (hasBody(node)) {
      here = info(node, current.node);
      if (isFunctionValue(node) && !calleeOf(node)) here.addressTaken = true;
      if (isFunctionValue(node) && calleeOf(node)) current.direct.add(node);
      if (ts.isMethodDeclaration(node) || ts.isGetAccessor(node) || ts.isSetAccessor(node)) {
        const key = node.name.getText();
        methodsByName.set(key, [...(methodsByName.get(key) ?? []), node]);
      }
    }
    if ((ts.isIdentifier(node) || ts.isPrivateIdentifier(node)) && !(!ts.isPropertyAccessExpression(node.parent) && "name" in node.parent && node.parent.name === node)) {
      const s = resolve(node);
      const ref = ts.isPropertyAccessExpression(node.parent) && node.parent.name === node ? node.parent : node;
      if (s !== undefined) {
        for (const target of bodies(s)) {
          here.direct.add(target);
          if (!calleeOf(ref)) addressTakenLater.add(target);
        }
      }
    }
    if (ts.isCallExpression(node) || ts.isNewExpression(node)) classifyCall(node, here, file);
    if (ts.isVariableStatement(node) && ts.isSourceFile(node.parent) && (node.declarationList.flags & ts.NodeFlags.Const) === 0) {
      global.push(`module-scope let or var in ${file}: ${node.getText().slice(0, 60)}`);
    }
    detectSite(node, here, file);
    ts.forEachChild(node, (child) => visit(child, here, file));
  };
  const addressTakenLater = new Set<ts.SignatureDeclaration>();

  const classifyCall = (call: ts.CallExpression | ts.NewExpression, fn: FnInfo, file: string): void => {
    const e = strip(call.expression);
    const at = `${file}:${call.getSourceFile().getLineAndCharacterOfPosition(call.getStart()).line + 1}`;
    if (e.kind === ts.SyntaxKind.ImportKeyword) return void global.push(`X3: dynamic import at ${at}`);
    if (ts.isIdentifier(e) && ["require", "eval"].includes(e.text)) return void global.push(`X3: ${e.text} at ${at}`);
    if (ts.isNewExpression(call) && ts.isIdentifier(e) && e.text === "Function") return void global.push(`X3: new Function at ${at}`);
    if (e.kind === ts.SyntaxKind.SuperKeyword || isFunctionValue(e)) return;
    if (ts.isElementAccessExpression(e)) {
      const arg = e.argumentExpression;
      if (!ts.isStringLiteralLike(arg) && !ts.isNumericLiteral(arg)) fn.errors.push(`non-literal element access called at ${at}`);
      fn.fallbackSite = true;
      return;
    }
    if (!ts.isIdentifier(e) && !ts.isPropertyAccessExpression(e)) {
      fn.fallbackSite = true;
      return;
    }
    const nameNode = ts.isPropertyAccessExpression(e) ? e.name : e;
    const s = resolve(nameNode);
    if (s === undefined) return void fn.errors.push(`unresolvable callee ${e.getText()} at ${at}`);
    const decls = s.declarations ?? [];
    if (["call", "apply", "bind"].includes(nameNode.text) && decls.every((d) => !inScope(d))) {
      return void fn.errors.push(`${nameNode.text} at ${at}`);
    }
    if (bodies(s).length > 0) return;
    if (decls.some((d) => inScope(d) && (ts.isParameter(d) || ts.isPropertySignature(d) || ts.isPropertyDeclaration(d)))) {
      fn.indirect.push(`${file}:${e.getText()}`);
    }
    fn.fallbackSite = true;
    if (ts.isPropertyAccessExpression(e)) pendingCha.push({ fn, name: nameNode.text });
  };

  const detectSite = (node: ts.Node, fn: FnInfo, file: string): void => {
    if (file === "guards.ts") return; // the helpers themselves, not refusal sites
    const line = (n: ts.Node): number => n.getSourceFile().getLineAndCharacterOfPosition(n.getStart()).line + 1;
    const calleeName = (n: ts.Node): string | undefined =>
      (ts.isCallExpression(n) || ts.isNewExpression(n)) && ts.isIdentifier(n.expression) ? n.expression.text : undefined;
    const callee = calleeName(node);
    if (callee !== undefined && GUARD_CALLEES.has(callee)) {
      const arg = (node as ts.CallExpression).arguments?.[0];
      if (arg === undefined || !ts.isStringLiteral(arg) || !isGuardId(arg.text)) {
        global.push(`${file}:${line(node)}: ${callee} without a literal guard ID`);
      } else sites.push({ file, line: line(node), fn: fn.node, guard: arg.text });
    }
    if (callee !== undefined && RELAY_CALLEES.has(callee)) sites.push({ file, line: line(node), fn: fn.node, guard: "relay" });
    if (callee === "GuardError" && ts.isNewExpression(node)) global.push(`${file}:${line(node)}: new GuardError outside guards.ts`);
    if (ts.isThrowStatement(node)) {
      const thrown = calleeName(strip(node.expression));
      if (thrown === undefined || (!GUARD_CALLEES.has(thrown) && !RELAY_CALLEES.has(thrown))) {
        const key = `${file}|${namedEnclosing(node)}|${node.getText()}`;
        if (key in RELAY_THROWS) {
          relayThrowsSeen.add(key);
          sites.push({ file, line: line(node), fn: fn.node, guard: "relay" });
        } else global.push(`unguarded throw ${key} at line ${line(node)}`);
      }
    }
    if (ts.isObjectLiteralExpression(node)) {
      const refusal = node.properties.some(
        (p) => ts.isPropertyAssignment(p) && p.name.getText() === "ok" && strip(p.initializer).kind === ts.SyntaxKind.FalseKeyword,
      );
      const wrapper = calleeName(node.parent);
      const wrapped = wrapper !== undefined && (wrapper === "refused" || wrapper === "relayed") && (node.parent as ts.CallExpression).arguments[1] === node;
      if (refusal && !wrapped) global.push(`untagged refusal ${file}:${line(node)} in ${namedEnclosing(node)}`);
    }
  };
  const relayThrowsSeen = new Set<string>();

  const roots = new Set<string>();
  const rootNodes: FnNode[] = [];
  for (const fileName of files) {
    const sf = program.getSourceFile(fileName);
    assert.ok(sf, `program holds ${fileName}`);
    const moduleInfo = info(sf, undefined);
    rootNodes.push(sf);
    ts.forEachChild(sf, (child) => visit(child, moduleInfo, basename(fileName)));
  }
  for (const [node] of infos) {
    if (!ts.isSourceFile(node) && isRootEntry(node, node.getSourceFile().fileName)) {
      rootNodes.push(node);
      const name = nameOf(node);
      if (name !== undefined) roots.add(name);
    }
  }
  for (const target of addressTakenLater) {
    const target_ = infos.get(target);
    if (target_) target_.addressTaken = true;
  }
  for (const { fn, name } of pendingCha) for (const m of methodsByName.get(name) ?? []) fn.direct.add(m);

  // X2: the least fixed point. A nested function is a fallback target only once its enclosing
  // function is reachable; a top-level function (enclosed by its module, a root) always is.
  const reachable = new Set<FnNode>();
  const work: FnNode[] = [];
  let fallbackReached = false;
  const add = (n: FnNode): void => {
    if (!reachable.has(n) && infos.has(n)) {
      reachable.add(n);
      work.push(n);
    }
  };
  const eligible = (fi: FnInfo): boolean => fi.addressTaken && (fi.enclosing === undefined || reachable.has(fi.enclosing));
  for (const r of rootNodes) add(r);
  while (work.length > 0) {
    const fi = infos.get(work.shift()!)!;
    for (const d of fi.direct) add(d);
    if (fi.fallbackSite && !fallbackReached) {
      fallbackReached = true;
      for (const other of infos.values()) if (eligible(other)) add(other.node);
    }
    if (fallbackReached) for (const other of infos.values()) if (other.enclosing === fi.node && eligible(other)) add(other.node);
  }
  for (const key of Object.keys(RELAY_THROWS)) {
    if (files.some((f) => key.startsWith(basename(f) + "|")) && !relayThrowsSeen.has(key)) global.push(`stale relay entry ${key}`);
  }
  return { sites, reachable, roots, global, infos, program };
}

function srcAnalysis(): Analysis {
  const config = ts.readConfigFile(join(ROOT, "tsconfig.json"), ts.sys.readFile);
  const parsed = ts.parseJsonConfigFileContent(config.config, ts.sys, ROOT);
  const files = parsed.fileNames.filter((f) => f.startsWith(SRC.replaceAll("\\", "/")) || f.startsWith(SRC));
  const program = ts.createProgram(files, parsed.options);
  const isRoot = (fn: ts.Node, file: string): boolean => {
    if (!(ROOT_FILES as readonly string[]).includes(basename(file))) return false;
    const exported = (n: ts.Node): boolean =>
      ts.canHaveModifiers(n) && (ts.getModifiers(n) ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword);
    if (ts.isFunctionDeclaration(fn)) return exported(fn) && ts.isSourceFile(fn.parent);
    if (ts.isConstructorDeclaration(fn) || ts.isMethodDeclaration(fn) || ts.isGetAccessor(fn) || ts.isSetAccessor(fn)) {
      const hidden = (ts.getModifiers(fn) ?? []).some((m) => m.kind === ts.SyntaxKind.PrivateKeyword || m.kind === ts.SyntaxKind.ProtectedKeyword);
      const privateName = !ts.isConstructorDeclaration(fn) && ts.isPrivateIdentifier(fn.name);
      return ts.isClassDeclaration(fn.parent) && exported(fn.parent) && ts.isSourceFile(fn.parent.parent) && !hidden && !privateName;
    }
    return false;
  };
  return analyze(program, files, isRoot);
}

let cached: Analysis | undefined;
const src = (): Analysis => (cached ??= srcAnalysis());
const where = (s: Site): string => `${s.file}:${s.line} (${s.guard})`;

function test_every_src_file_is_a_root_file_or_a_library_file(): void {
  const files = src().program.getRootFileNames().map((f) => basename(f));
  for (const f of files) {
    const listed = Number((ROOT_FILES as readonly string[]).includes(f)) + Number(f in LIBRARY_FILES);
    assert.equal(listed, 1, `${f} is in exactly one of ROOT_FILES and LIBRARY_FILES`);
  }
  for (const f of [...ROOT_FILES, ...Object.keys(LIBRARY_FILES)]) assert.ok(files.includes(f), `${f} is a file of src`);
}

function test_every_refusal_site_names_a_literal_guard_and_src_passes_x3_and_x4(): void {
  const a = src();
  assert.deepEqual(a.global, []);
  const unresolved: string[] = [];
  const unlisted: string[] = [];
  const listedSeen = new Set<string>();
  for (const n of a.reachable) {
    const fi = a.infos.get(n)!;
    unresolved.push(...fi.errors);
    for (const call of fi.indirect) {
      if (call in INDIRECT_CALLS) listedSeen.add(call);
      else unlisted.push(call);
    }
  }
  assert.deepEqual(unresolved, [], "W3b: every call in a reachable function resolves");
  assert.deepEqual(unlisted, [], "X4: every call through a parameter or a property is listed");
  assert.deepEqual([...listedSeen].sort(), Object.keys(INDIRECT_CALLS).sort(), "X4: no stale entry");
}

function test_x4_value_sources_hold(): void {
  const a = src();
  const syntax = a.program.getRootFileNames().find((f) => basename(f) === "syntax.ts")!;
  for (const f of a.program.getRootFileNames()) {
    const sf = a.program.getSourceFile(f)!;
    const walk = (n: ts.Node): void => {
      if (ts.isObjectLiteralElementLike(n) && n.name !== undefined && n.name.getText() === "handleFilter") {
        // governed.ts is the one src file that passes a filter: an arrow it builds from handle ids.
        assert.equal(basename(f), "governed.ts", `${basename(f)} passes a handleFilter`);
        assert.ok(ts.isPropertyAssignment(n) && ts.isArrowFunction(n.initializer), "governed.ts's handleFilter is an arrow of governed.ts");
      }
      if (basename(f) === "boundary.ts" && ts.isCallExpression(n) && n.expression.getText() === "this.#edit") {
        const last = n.arguments[n.arguments.length - 1];
        assert.ok(last && ts.isArrowFunction(last), "this.#edit's last argument is an arrow of boundary.ts");
      }
      if (basename(f) === "governed.ts" && ts.isCallExpression(n)) {
        const callee = n.expression.getText();
        const last = n.arguments[n.arguments.length - 1];
        if (callee === "crossed") {
          assert.ok(last && (ts.isArrowFunction(last) || (ts.isIdentifier(last) && last.text === "run")), "crossed's run is an arrow of governed.ts");
        }
        if (callee === "this.#perform" || callee === "this.#declare") {
          assert.ok(last && ts.isArrowFunction(last), `${callee}'s last argument is an arrow of governed.ts`);
        }
      }
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "walkItem") {
        assert.equal(f, syntax, "walkItem is called only in syntax.ts");
        const v = n.arguments[1];
        assert.ok(v && (ts.isArrowFunction(v) || (ts.isIdentifier(v) && v.text === "visitor")), "walkItem's visitor is an arrow of syntax.ts");
      }
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "reachable") {
        assert.equal(basename(f), "engine.ts", "reachable is called only in engine.ts");
        assert.ok(n.arguments[1] && ts.isArrowFunction(n.arguments[1]), "reachable's next is an arrow of engine.ts");
      }
      if (ts.isFunctionDeclaration(n) && (n.name?.text === "walkItem" || n.name?.text === "reachable")) {
        assert.ok(!(ts.getModifiers(n) ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword), `${n.name.text} is not exported`);
      }
      ts.forEachChild(n, walk);
    };
    walk(sf);
  }
}

function test_every_field_of_a_registry_is_copied_and_restored(): void {
  const file = src().program.getSourceFiles().find((sf) => basename(sf.fileName) === "boundary.ts")!;
  const registry = file.statements.find((s) => ts.isClassDeclaration(s) && s.name?.text === "BoundarySystem") as ts.ClassDeclaration;
  const fields = registry.members.filter((m) => ts.isPropertyDeclaration(m)).map((m) => m.name.getText());
  const body = (method: string): ts.Block =>
    (registry.members.find((m) => ts.isMethodDeclaration(m) && m.name.getText() === method) as ts.MethodDeclaration).body!;
  const statements = new Set(body("restore").statements.map((s) => s.getText()));
  assert.deepEqual(fields.filter((f) => !statements.has(`this.${f} = copy.${f};`)), [], "restore puts every field of the copy in place");
  const named = new Set<string>();
  const walk = (n: ts.Node): void => {
    if (ts.isPropertyAccessExpression(n) && n.expression.getText() === "copy") named.add(n.name.getText());
    ts.forEachChild(n, walk);
  };
  walk(body("#copy"));
  assert.deepEqual(fields.filter((f) => !named.has(f)), ["#upCache", "#coverClosure"], "#copy fills every field but the up-set cache and the kept closure of the covers, which a copy starts without");
}

function test_every_guard_has_a_site_and_off_path_guards_are_unreachable(): void {
  const a = src();
  const guarded = a.sites.filter((s): s is Site & { guard: GuardId } => s.guard !== "relay");
  for (const id of GUARD_IDS) assert.ok(guarded.some((s) => s.guard === id), `${id} has a site`);
  const reached = guarded.filter((s) => GUARD_OUTCOMES[s.guard].kind === "offTransitionPath" && a.reachable.has(s.fn));
  assert.deepEqual(reached.map(where), [], "no site of an offTransitionPath guard is reachable");
  const counts = new Map<Outcome["kind"] | "relay", number>();
  for (const s of a.sites) {
    const kind = s.guard === "relay" ? "relay" : GUARD_OUTCOMES[s.guard].kind;
    counts.set(kind, (counts.get(kind) ?? 0) + 1);
  }
  const reachableSites = a.sites.filter((s) => a.reachable.has(s.fn)).length;
  console.log(`guard sites: ${a.sites.length} (${reachableSites} reachable); ` + [...counts].map(([k, n]) => `${k} ${n}`).join(", "));
}

function test_every_transition_kind_has_root_entries(): void {
  const a = src();
  for (const [kind, entries] of Object.entries(TRANSITION_ENTRIES)) {
    assert.ok(entries.length > 0, `${kind} has an entry`);
    for (const e of entries) assert.ok(a.roots.has(e), `${kind}: ${e} is a root`);
  }
}

function test_x2_reaches_a_nested_arrow_whose_enclosing_function_is_reached_after_the_fallback_site(): void {
  const dir = join(ROOT, "test", "guards", "fixture");
  const files = ["a.ts", "b.ts"].map((f) => join(dir, f).replaceAll("\\", "/"));
  const options: ts.CompilerOptions = { allowImportingTsExtensions: true, noEmit: true, module: ts.ModuleKind.NodeNext, moduleResolution: ts.ModuleResolutionKind.NodeNext, types: [] };
  const program = ts.createProgram(files, options);
  const a = analyze(program, files, (fn, file) => basename(file) === "a.ts" && ts.isFunctionDeclaration(fn));
  const fake = a.sites.filter((s) => s.file === "b.ts" && s.guard === "G54");
  assert.equal(fake.length, 1);
  assert.ok(a.reachable.has(fake[0]!.fn), "the fake site is reachable");
}

test("every src file is a root file or a library file (X1)", test_every_src_file_is_a_root_file_or_a_library_file);
test("every refusal site names a literal guard; src passes W3b, X3 and X4", test_every_refusal_site_names_a_literal_guard_and_src_passes_x3_and_x4);
test("the value sources of the X4 calls hold", test_x4_value_sources_hold);
test("every field of a registry is copied and restored", test_every_field_of_a_registry_is_copied_and_restored);
test("every guard has a site, and no offTransitionPath site is reachable", test_every_guard_has_a_site_and_off_path_guards_are_unreachable);
test("every transition kind has its entries among the roots", test_every_transition_kind_has_root_entries);
test(
  "X2 reaches a nested arrow whose enclosing function is reached after the fallback site",
  test_x2_reaches_a_nested_arrow_whose_enclosing_function_is_reached_after_the_fallback_site,
);
