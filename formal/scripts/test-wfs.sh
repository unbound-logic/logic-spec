#!/usr/bin/env bash
# Runs the `wfs` executable on every formal/test/*.json and compares what it prints with the
# matching .out file, then checks that malformed input fails. Run from anywhere after `lake build`.
set -euo pipefail
cd "$(dirname "$0")/.."

exe=.lake/build/bin/wfs
if [ ! -x "$exe" ]; then exe="$exe.exe"; fi

fail=0
count=0
for input in test/*.json; do
  expected=$(tr -d '\r' < "${input%.json}.out")
  actual=$("$exe" < "$input" | tr -d '\r')
  count=$((count + 1))
  if [ "$actual" = "$expected" ]; then
    echo "ok   $input"
  else
    echo "FAIL $input"
    echo "  expected: $expected"
    echo "  actual:   $actual"
    fail=1
  fi
done

for bad in '{"rules": [{"pos": ["a"]}]}' '{"rules": [{"head": 1}]}' '{"rules": [{"head": "a", "neg": "b"}]}' '[]' 'not json'; do
  count=$((count + 1))
  if printf '%s' "$bad" | "$exe" > /dev/null 2>&1; then
    echo "FAIL malformed input accepted: $bad"
    fail=1
  else
    echo "ok   malformed input refused: $bad"
  fi
done

echo "$count cases"
exit "$fail"
