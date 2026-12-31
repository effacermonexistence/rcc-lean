#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD/out"
lean --version
for m in Bridge Effect Channels TwinEffect; do
 lean --trust=0 -DwarningAsError=true -o "out/$m.olean" "$m.lean"
done
echo 'import TwinEffect' > Inspect.lean
awk '/^namespace /{s=$2} /^theorem /{print "#print axioms "s"."$2}' Effect.lean Channels.lean TwinEffect.lean >> Inspect.lean
lean -DwarningAsError=true Inspect.lean |tee effect-axioms.txt
python3 - <<'PY'
rows=open('effect-axioms.txt').read().splitlines()
assert len(set(rows))==len(rows)==19
for s in rows:
 if 'does not depend on any axioms' in s: continue
 assert 'depends on axioms: [' in s and set(s.split('[')[1].strip(']').split(', ')) <= {'propext','Quot.sound','Classical.choice'}
print(len(rows),'new theorem declarations audited')
PY
python3 finite-effect.py
