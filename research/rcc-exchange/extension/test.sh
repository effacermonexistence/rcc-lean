set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../source/Hybrid.lean Continuity.lean "$tmp/"
export LEAN_PATH="$tmp"
( cd "$tmp"; lean --version; lean -DwarningAsError=true --trust=0 -o Hybrid.olean Hybrid.lean; lean -DwarningAsError=true --trust=0 Continuity.lean )
python3 design.py --test
python3 design.py example.json
