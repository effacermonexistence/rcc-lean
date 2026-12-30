#!/usr/bin/env bash
# From extracted directory on Apple Silicon with CPython 3.12 and Node on PATH.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
study=$PWD
py=$(command -v "${PYTHON:-python3}")
case "$py" in /*) ;; *) echo "Use an absolute Python path";exit 1;; esac
"$py" -B verify.py
tmp=$(mktemp -d)
echo "Temporary directory for tools and output: $tmp"
cd "$tmp"
"$py" -B "$study/tools_macos.py"
"$py" -B "$study/supplement_macos.py"
java=("$tmp"/jre/*/Contents/Home/bin/java)
export PYTHONPATH="$tmp/libs"
"$py" -B "$study/study.py" "$tmp/z3" "$java" "$tmp/tla2tools.jar" "$tmp/results"
"$py" -B "$study/compare_mdp.py" "$java" "$tmp/prism/prism-4.12-mac64-arm" "$tmp/results" "$tmp/supplement"
"$py" -B "$study/verify.py" "$tmp"
echo "Compared outputs saved under: $tmp/results and $tmp/supplement"
