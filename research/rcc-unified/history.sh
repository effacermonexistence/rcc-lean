#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p log
python3 -B hist.py >log/history.txt
grep -c '^OK ' log/history.txt
test -f out/UCB.olean
LEAN_PATH="$PWD/out/hist:$PWD/out" lean -DwarningAsError=true historical/LayoutUCB.lean > log/layout.txt
cat log/layout.txt
