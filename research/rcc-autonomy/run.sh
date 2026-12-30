#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version | grep -F 'version 4.19.0'
for f in Moving Unbounded Core Agency Versions Joint Evidence Consent; do
 lean -DwarningAsError=true -o "$tmp/$f.olean" "$f.lean" >"$tmp/$f.log" || { cat "$tmp/$f.log";exit 1; }
 cat "$tmp/$f.log"
 if grep -Eq 'sorryAx|error:' "$tmp/$f.log";then exit 1;fi
done
if lean Reject.lean >"$tmp/negative";then exit 1;fi
cat "$tmp/negative"
test "$(grep -c 'error: type mismatch' "$tmp/negative")" = 5
python3 -B check.py
echo 'CLEAN BUILD PASS'
