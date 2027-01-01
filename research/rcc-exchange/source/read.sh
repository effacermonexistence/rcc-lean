#!/bin/bash
set -eu
export LEAN_NUM_THREADS=2
mkdir -p reads
export LEAN_PATH=$PWD/reads
cd RCC-All-Budgets
sha256sum --quiet -c SHA256SUMS.txt
for m in $(sed -n "s/^order='\([^']*\)'.*/\1/p" verify.py); do
 lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "proof/$m.lean"
 echo "$m"
done
test -f "$LEAN_PATH/PriceThree.olean"
