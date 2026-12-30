#!/bin/bash
set -eu
root=$(realpath "$1")
dir=$(realpath -m "$2")
cd "$(dirname "$0")"
mkdir "$dir"
python -B "$root/replay.py" "$dir/replay" >"$dir/replay.log" 2>&1
export LEAN_PATH="$dir:$dir/replay/build"
for f in Local Moving Unbounded Adaptive BridgeLive; do
 lean -DwarningAsError=true -o "$dir/$f.olean" "$f.lean" >"$dir/$f.log"
 if grep -Eq 'sorryAx|error:' "$dir/$f.log";then exit 1;fi
done
if lean Reject.lean >"$dir/reject.log"; then exit 1;fi
test "$(grep -c 'error: type mismatch' "$dir/reject.log")" = 2
python -B check.py "$root" >"$dir/finite.log"
echo PASS
