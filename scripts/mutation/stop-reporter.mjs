// The node:test reporter of the mutation test command (scripts/mutation/run-tests.mjs), which runs
// beside `spec`: one JSON line for each failed test, holding what the command's verdict reads
// (failureClass and classifyStop in scripts/mutation/lib.mjs). It records and judges nothing: a
// field it cannot read is written as null or false, which the verdict counts as no evidence.

export default async function* stopReporter(source) {
  for await (const event of source) {
    if (event.type !== "test:fail") continue;
    const { data } = event;
    const error = data.details?.error;
    yield `${JSON.stringify({
      name: typeof data.name === "string" ? data.name : null,
      nesting: typeof data.nesting === "number" ? data.nesting : null,
      hasError: error !== undefined && error !== null,
      code: typeof error?.code === "string" ? error.code : null,
      failureType: typeof error?.failureType === "string" ? error.failureType : null,
      // A todo test's reason may be the empty string.
      todo: data.todo !== undefined,
    })}\n`;
  }
}
