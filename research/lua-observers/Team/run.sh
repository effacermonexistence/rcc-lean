#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for m in Team Growth Examples Coalition; do lean -o "$m.olean" "$m.lean"; done
python3 check.py
