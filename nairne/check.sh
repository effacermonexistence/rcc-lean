#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
rev=75e0bc940574298e3fdd1cf77934328d544fe1ee
if [ -n "${MATVEEV_DIR:-}" ]; then
  root="$(cd "$MATVEEV_DIR" && pwd)"
else
  root="$here/.deps/matveev"
  if [ ! -d "$root/.git" ]; then
    mkdir -p "$here/.deps"
    git clone https://github.com/jcobosmeta/lean-matveev-theorem.git "$root"
  fi
  if [ "$(git -C "$root" rev-parse HEAD)" != "$rev" ]; then
    git -C "$root" checkout --detach "$rev"
  fi
fi
cd "$root"
if [ ! -f .lake/build/lib/lean/Matveev/StatementCheck.olean ]; then
  lake exe cache get
fi
lake build Matveev.StatementCheck
# Lake's printed LEAN_PATH normally uses absolute paths. Resolve any relative entries.
lp="$(lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(q) for q in os.environ["LEAN_PATH"].split(os.pathsep)))')"
bin="$(lake env which lean)"
cd "$here"
export LEAN_PATH="$here:$lp"
"$bin" --version
for s in Base Density Orbit Growth Linear Nairne Deadline Transfer Jumps Gap Result; do
  echo "Checking $s"
  "$bin" -o "$s.olean" "$s.lean"
done
python3 test.py

# The 1.7 companion shares the same pinned formal library. In a standalone
# copy the original supplement remains independently runnable.
if [[ "${RCC17_JOINT:-0}" == 1 || ( "${GITHUB_ACTIONS:-}" == true && "${GITHUB_REPOSITORY:-}" == effacermonexistence/rcc-lean ) ]]; then
  test "$(git -C "$root" rev-parse HEAD)" = "$rev"
  python3 -I -B "$here/../endogenous/joint.py" "$bin"
fi

# Companion 1.8: keep the 1.7 run above and independently check the
# actual calendar bridge, both p-series thresholds and risk bounds.
if [[ "${RCC18_JOINT:-0}" == 1 || ( "${GITHUB_ACTIONS:-}" == true && "${GITHUB_REPOSITORY:-}" == effacermonexistence/rcc-lean ) ]]; then
  test "$(git -C "$root" rev-parse HEAD)" = "$rev"
  (cd "$root" && lake build Mathlib.Analysis.PSeries Mathlib.Analysis.SpecialFunctions.Log.Base)
  python3 -I -B "$here/../sustainable/transport.py" "$bin"
fi
