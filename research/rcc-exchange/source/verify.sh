set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cp *.lean *.zip *.sh optimizer.py "$t/"
cd "$t"
python3 -m zipfile -e RCC-Force.zip force
python3 -m zipfile -e RCC-All-Budgets.zip .
bash read.sh > read.log
bash build.sh > force.log
bash check.sh
