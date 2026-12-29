#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
lean -o Causal.olean Causal.lean
lean -o Gate.olean Gate.lean
python3 check.py
