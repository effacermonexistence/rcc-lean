#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.19.0,'
python3 --version
mkdir -p log
test ! -e out || { echo 'Run in fresh folder without out/'; exit 1; }
export LEAN_PATH="$PWD/out"
python3 -B compile.py > log/build.txt
grep -c '^OK ' log/build.txt
python3 -B audit.py > out/Audit.lean
lean out/Audit.lean > log/axioms.txt
python3 -B audit.py log/axioms.txt
if lean negative.lean > log/negative.txt;then exit 1;fi
test "$(grep -c 'error: type mismatch' log/negative.txt)" = 6
test "$(grep -c 'error:' log/negative.txt)" = 6
echo 'PASS 6 negative controls'
python3 -B check.py |tee log/finite.txt
echo 'REPLAY PASS'
