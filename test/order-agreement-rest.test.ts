/**
 * The order-agreement property over the random cases that test/order-agreement.test.ts leaves
 * (`checkOrderAgreement`, test/order-agreement-cases.ts).
 */
import { test } from "node:test";
import { checkOrderAgreement } from "./order-agreement-cases.ts";

function test_both_orders_of_a_pair_agree_over_the_other_random_cases(): void {
  checkOrderAgreement("the other");
}

test("over the other random cases, both orders of a pair of steps agree, and an admitted refinement replays to its standing verdict", test_both_orders_of_a_pair_agree_over_the_other_random_cases);
