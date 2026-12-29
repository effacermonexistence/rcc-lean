# Standalone checks

Each proof uses the Lean 4.19.0 distribution and the explicitly named project imports. No Mathlib. See [audit boundaries](../verification/README.md) and [all statements](../verification/INDEX.md).

For a direct proof check without the Python harness, run this from the repository root:

~~~sh
set -eu
d=$(mktemp -d)
export LEAN_PATH="$d"
for f in audit/RCCAdoption audit/RCCChannels audit/RCCFutureEvidence study/RCCBattery study/RCCRounds \
 independent-proofs/Cells independent-proofs/Reduction independent-proofs/Antichains \
 independent-proofs/Binary independent-proofs/Families independent-proofs/Trials \
 independent-proofs/Certification independent-proofs/Service independent-proofs/QueryCost \
 independent-proofs/Deadline independent-proofs/Slots independent-proofs/Band
do
  lean -DwarningAsError=true -o "$d/${f##*/}.olean" "$f.lean"
done
~~~

Deadline and Band can be checked together without any historical imports; Slots additionally uses the elementary Fin-size lemma. Reduction uses historical definitions so that the equivalences are about the actual meanings rather than look-alike definitions. Dependencies are independently inspected by the full checker.
