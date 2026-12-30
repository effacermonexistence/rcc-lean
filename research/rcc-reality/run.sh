#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version |grep 'version 4.19.0,'
python3 --version
for m in Reality Coverage Boundary Rotation; do
 lean -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean"
 echo "PASS $m"
 echo "import $m" >> "$tmp/Audit.lean"
done
for m in Reality Coverage Boundary Rotation; do
 awk -v m="$m" '/^theorem /{print "#print axioms "m"."$2}' "$m.lean" >> "$tmp/Audit.lean"
done
lean "$tmp/Audit.lean" |tee "$tmp/audit"
python3 - "$tmp/audit" <<'PY'
import sys
lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==26
for line in lines:
 if 'does not depend on any axioms' in line: continue
 assert 'depends on axioms: [' in line and set(line.split('[')[1].strip(']').split(', '))<={'propext','Classical.choice','Quot.sound'}
PY
if lean Reject.lean > "$tmp/errors";then exit 1;fi
cat "$tmp/errors"
test "$(grep -c 'error: type mismatch' "$tmp/errors")" = 4
test "$(grep -c 'error:' "$tmp/errors")" = 4
python3 -B check.py
echo 'PASS'
