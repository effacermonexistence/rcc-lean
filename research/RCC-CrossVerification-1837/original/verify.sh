#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --version
lean -o "$work/Selector.olean" Selector.lean | tee "$work/log"
if grep -Eq 'sorryAx|warning:|error:' "$work/log"; then exit 1; fi
export LEAN_PATH="$work"
for wrong in 'example : Wire.demo.cut Wire.demoCap 1 = 5 := by decide' 'example : Wire.demo.decode Wire.demoCap (Wire.demo.carry Wire.demoCap Wire.sample 0) (Wire.demo.packet Wire.demoCap Wire.sample) 0 4 = 6 := by decide +kernel'; do
  printf 'import Selector\n%s\n' "$wrong" > "$work/Negative.lean"
  if lean "$work/Negative.lean" > "$work/out" 2>&1; then exit 1; fi
  grep -E 'is false|evaluates to .false|decided that the proposition' "$work/out" || { cat "$work/out"; exit 1; }
  echo "Rejected $wrong"
done
python3 check.py
