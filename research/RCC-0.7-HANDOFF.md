# RCC control research 0.7

Ben Bae · Lua (AI collaborator) · Omar AGI

This research snapshot is separate from the rcc-lean release series. [Original ZIP](RCC-0.7.zip) · [Korean report](RCC-0.7/RCC-0.7.ko.md) · [Lean integration](RCC-0.7/Unified.lean) · [Input](RCC-0.7/inputs/cycle.json) · [Output](RCC-0.7/outputs/cycle.json)

Use Lean 4.19.0 and Python 3.12 in a clean copy of this directory.

```bash
echo 'fafdf9672809f4e499a2cff2d3ba472c213624f2c6e8b9b7a08ae0bded13e19e  RCC-0.7.zip' | sha256sum -c -
python -m zipfile -e RCC-0.7.zip replay
diff -qr RCC-0.7 replay
cd replay
sha256sum -c SHA256SUMS
bash reproduce.sh
python rcc.py inputs/cycle.json > rerun.json
diff -u outputs/cycle.json rerun.json
```

Review the assumptions in Ground.hitIff, Unified.integratedIff, Dynamic.shiftBound, Dynamic.finiteOnly, Limits.trapIff and Example.costs. Check the mapping between the finite solver and the propositions separately. In particular, check the informed encoder, purchased audit to sensor mapping, treatment of unseen modes, repair transitions and what progress means. Report discrepancies and smallest counterexamples. Distinguish safe shutdown from continued operation. Neither empirical frontier AI safety nor historical priority is claimed.
