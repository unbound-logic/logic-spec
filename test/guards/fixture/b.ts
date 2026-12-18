// Fixture of test/guard-inventory.test.ts (X2): the arrow below is reachable only through the
// fallback call site of `entry` in a.ts, which the worklist reaches before `later`.
import { guardError } from "../../../src/guards.ts";

export function later(): () => void {
  return () => {
    throw guardError("G54", "fake site of the two-file fixture");
  };
}
