// A test reporter of the mutation test command's recording dry run (scripts/mutation/run-tests.mjs):
// it loads in the test file's own process, which runs its tests (--test-isolation=none), and when
// the file's events end it writes one line, {"peak": B}, the most bytes the old generation of V8's
// heap held, which --max-old-space-size caps (scripts/mutation/lib.mjs, "heap cap"). V8's GC
// profiler reads every space before each collection; between two collections the old generation
// only grows, so the largest of those readings and the one at the end is its peak, not a sample of
// it. A process that ends before its events do writes nothing, which the dry run refuses.

import v8 from "node:v8";

const profiler = new v8.GCProfiler();
profiler.start();

/** The bytes in use in the old generation: in every space but the young generation's. */
const oldGeneration = (spaces) => spaces.reduce((sum, s) => (s.spaceName.startsWith("new_") ? sum : sum + s.spaceUsedSize), 0);

export default async function* heapReporter(source) {
  for await (const event of source) void event;
  const stats = profiler.stop();
  let peak = oldGeneration(v8.getHeapSpaceStatistics().map((s) => ({ spaceName: s.space_name, spaceUsedSize: s.space_used_size })));
  for (const gc of stats?.statistics ?? []) peak = Math.max(peak, oldGeneration(gc.beforeGC.heapSpaceStatistics));
  yield `${JSON.stringify({ peak })}\n`;
}
