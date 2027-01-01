set -euo pipefail
export LEAN_PATH="$PWD/reads:$PWD/force/prior/out"
lean --version
for m in Hybrid Combine Split Prices; do lean -DwarningAsError=true --trust=0 -o "reads/$m.olean" "$m.lean";done
printf 'import Prices\n' > Inspect.lean
awk '/^namespace /{s=$2} /^theorem /{print "#print axioms "s"."$2}' Hybrid.lean Combine.lean Split.lean Prices.lean >> Inspect.lean
lean -DwarningAsError=true Inspect.lean | tee ax.log
python3 - <<'PY'
rows=open("ax.log").read().strip().splitlines()
assert len(rows)==len(set(rows))==19
for r in rows:
 if "does not depend on any axioms" not in r:
  assert "[" in r and set(r.split("[")[1].rstrip("]").split(", ")) <= {"propext","Classical.choice","Quot.sound"},r
PY
python3 optimizer.py --test
