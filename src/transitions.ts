/**
 * The transition alphabet of the kernel: the kinds of transition its log records (core.md §2
 * item 7, and the recorded theorem of item 12), and the modes that restrict them. Each record
 * below is total over its union, so the typecheck refuses a kind or a mode that is left out.
 */

/** Where a kind comes from: a bold transition of core.md §2 item 7, another item, or the kernel alone. */
export type TransitionSource =
  | { readonly item: 7; readonly bold: string }
  | { readonly item: 12; readonly bold: undefined }
  | { readonly kernelOnly: string };

/**
 * Every kind of transition, with its source. Declare is split by what it declares, Withdraw by what
 * it withdraws, and Constrain by what it registers. A kind's `bold` names the bold transition of
 * item 7 it splits, as the specification spells it.
 */
export const TRANSITION_SOURCES = {
  "observe-positive": { item: 7, bold: "Observe⁺(B, A, w)" },
  "observe-negative": { item: 7, bold: "Observe⁻(B, A, w)" },
  retract: { item: 7, bold: "Retract(g)" },
  "refine-boundary": { item: 7, bold: "RefineBoundary(B → B' = B ⊓ [δ])" },
  "constrain-incompatibility": { item: 7, bold: "Constrain(A ⊥_B C)" },
  "constrain-collapse": { item: 7, bold: "Constrain(A ⊥_B C)" },
  "witness-cover": { item: 7, bold: "WitnessCover({B_i} ▷ B)" },
  "close-domain": { item: 7, bold: "CloseDomain(D)" },
  "close-slot": { item: 7, bold: "CloseSlot(D, u)" },
  "withdraw-incompatibility": { item: 7, bold: "Withdraw(c)" },
  "withdraw-collapse": { item: 7, bold: "Withdraw(c)" },
  "withdraw-cover": { item: 7, bold: "Withdraw(c)" },
  "withdraw-closure": { item: 7, bold: "Withdraw(c)" },
  "declare-boundary": { item: 7, bold: "Declare" },
  "declare-disjointness": { item: 7, bold: "Declare" },
  "declare-meet": { item: 7, bold: "Declare" },
  "declare-cover": { item: 7, bold: "Declare" },
  // The specification does not name it: a meet registered for a pair that already has another
  // meet, which drops the refinements the earlier one inferred (kernel-meet-replacement).
  "declare-meet-replacement": { kernelOnly: "kernel-meet-replacement" },
  // A theorem admitted into Σ (core.md §3 item 12): the kernel logs it as a stage of its own.
  "record-theorem": { item: 12, bold: undefined },
} as const satisfies Record<string, TransitionSource>;

export type TransitionKind = keyof typeof TRANSITION_SOURCES;

/** The kinds, in the order of TRANSITION_SOURCES. */
export const TRANSITION_KINDS = Object.keys(TRANSITION_SOURCES) as readonly TransitionKind[];

/**
 * The modes that restrict the transitions (core.md §3 item 13). No transition switches a mode: the
 * kernel fixes `monotoneOnly` when an engine is built, and UL-Classical is a specialization checked
 * against a Σ, which C1 freezes. Each mode lists the kinds it forbids or restricts.
 */
export const MODE_RESTRICTIONS = {
  // UL-Minimal's monotoneOnly: Retract and Withdraw are forbidden, and a Declare only if it revokes nothing.
  "monotone-only": [
    "retract",
    "withdraw-incompatibility",
    "withdraw-collapse",
    "withdraw-cover",
    "withdraw-closure",
    "declare-boundary",
    "declare-disjointness",
    "declare-meet",
    "declare-meet-replacement",
    "declare-cover",
  ],
  // UL-Classical's C1 freeze: no vertical update at all.
  classical: Object.keys(TRANSITION_SOURCES) as readonly TransitionKind[],
} as const satisfies Record<string, readonly TransitionKind[]>;

export type Mode = keyof typeof MODE_RESTRICTIONS;

/** One entry of the alphabet a run of the generators must cover: a kind of transition, or a mode. */
export type AlphabetEntry = { readonly kind: TransitionKind } | { readonly mode: Mode };

/** The whole alphabet: every kind and every mode, each once. */
export const TRANSITION_ALPHABET: readonly AlphabetEntry[] = [
  ...TRANSITION_KINDS.map((kind) => ({ kind })),
  ...(Object.keys(MODE_RESTRICTIONS) as Mode[]).map((mode) => ({ mode })),
];

/**
 * One entry of an inquiry's transition log: the text it has always had, the kinds of the stage it
 * records, and the modes it ran under. A Declare stage can register several things at once, so
 * `kinds` is a non-empty list, in the order the edits were made, without repeats.
 */
export type TransitionLogEntry = {
  readonly text: string;
  readonly kinds: readonly [TransitionKind, ...TransitionKind[]];
  readonly modes: readonly Mode[];
};
