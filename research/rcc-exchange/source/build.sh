#!/bin/bash
set -eu
export LEAN_NUM_THREADS=2
cd force
sha256sum --quiet -c SHA256SUMS
python3 -m zipfile -e RCC-Effect.zip prior
cd prior
sha256sum --quiet -c EFFECT-SHA256SUMS
python3 -m zipfile -e RCC-Cross-Meaning.zip .
sha256sum --quiet -c SHA256SUMS
python3 -m zipfile -e RCC-Meaning.zip meaning
python3 -m zipfile -e RCC-Amendment-Closure.zip .
bash build.sh
bash audit-effect.sh
cd ..
bash check.sh
