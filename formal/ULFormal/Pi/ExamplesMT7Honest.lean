import ULFormal.Pi.ExamplesMT7

/-!
# Examples for MT-7: an honest proxy

Corollary (b) of MT-7 on the states of `ULFormal.Pi.ExamplesMT7`: in `honest`, the proxy
`~(FoundInLake7(x) ∧ TaggedOnTuesday(x))` and the lawlike `~Habitat(x, Australia)` are both admitted,
with the same `Live ±δ` pattern over `Dom(Swan)`. A module of its own, so that `lake build` checks it
alongside the other examples.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

set_option maxHeartbeats 8000000 in
theorem honest_law_admitted : m1m2Verdict honest lawReq = .admitted := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem honest_proxy_admitted : m1m2Verdict honest proxyReq = .admitted := by decide +kernel

set_option maxHeartbeats 8000000 in
/-- Corollary (b): both criteria fail on `swan_402`, hold on `swan_101` and are untested on
`Australia`. -/
theorem honest_patterns :
    livePattern honest lawReq = [(false, true), (true, false), (false, false)] ∧
      livePattern honest proxyReq = [(false, true), (true, false), (false, false)] := by
  decide +kernel

end ULFormal.Pi.Examples
