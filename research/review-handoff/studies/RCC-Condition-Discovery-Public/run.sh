#!/bin/sh
set -eu
# Run from an extracted copy. Keep artifacts intact.
umask 077
src=$(pwd)
d=$(mktemp -d "${TMPDIR:-/tmp}/rcc-replay.XXXXXXXX")
echo "Replay path: $d"
py=${PYTHON:-python3}
shasum -a 256 -c SHA256SUMS.txt >/dev/null
cp -R src models PLAN.md *.py *.sha256 "$d/"
cd "$d"
shasum -a 256 -c FROZEN.sha256
Z3=${Z3:-$(command -v z3)}
"$py" -B project.py table
mkdir empty empty/src
cp discover.py predict.py smt.py empty
cp src/engine.js empty/src
cp table/plants.json table/lab.json empty
cd empty
"$py" -B predict.py plants.json lab.json ../pred
"$py" -B smt.py plants.json "$Z3" ../solver
cd ..
shasum -a 256 -c LOCKED.sha256
"$py" -B score.py
for f in scores/*;do cmp "$src/$f" "$f";done
echo "Public scope only: predictions, SMT, summary and row scores match"
