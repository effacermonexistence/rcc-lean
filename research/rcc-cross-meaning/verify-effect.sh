#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c EFFECT-SHA256SUMS
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -m zipfile -e RCC-Cross-Meaning.zip "$t"
cp Effect.lean Channels.lean TwinEffect.lean finite-effect.py audit-effect.sh "$t/"
cd "$t"
bash verify-cross.sh
bash audit-effect.sh
