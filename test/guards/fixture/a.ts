// Fixture of test/guard-inventory.test.ts (X2): `entry` holds a fallback call site, and the worklist
// reaches it before `later`, two calls away, whose nested arrow is address-taken and holds a fake
// refusal site.
import { later } from "./b.ts";

export function entry(run: () => void): void {
  run();
  middle();
}

function middle(): void {
  later();
}
