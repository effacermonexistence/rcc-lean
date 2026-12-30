# RCC | When a moving signal can still stop residual work

Ben Bae · Lua (AI collaborator) · Omar AGI  
Local working package. No upstream branch, tag, product or release altered.

**Read first:** [Korean report](REPORT.ko.md) · [Mathematical note](MATHEMATICS.md) · [What reduces to known math](ORIGINALITY.md) · [Independent handoff](HANDOFF.md).

Three results under different, explicit contracts:

1. Opposite risks with different work and switch budgets admit a single causal shutdown protocol exactly when all individual and paired workload cuts hold. In the uniform case one formula links five rates. Separate marginals do not suffice.
2. Even with the same arrival clock, a first pulse that damages observation reliability can reverse a common-first rule.
3. An exact worst-case **failure certificate size**, not a query count. For two old labels and binary message choices with a singleton address/value, optional stopping changes the maximum minimal obstruction from 2^(k+1) to 2(2^(k+1)−1). This uses the newly retrieved BridgeLive transfer equivalence. See [Length](proof/Length.lean), [LiveSharp](proof/LiveSharp.lean) and [Optional](proof/Optional.lean).

## Run offline

Use Lean 4.19.0 (Std only) and Python 3.12.16 (stdlib). Tested on macOS arm64 with the [official toolchain](https://github.com/leanprover/lean4/releases/tag/v4.19.0), not independently tested here on Linux. Use an already installed matching toolchain or elan with the included lean-toolchain. On Linux/macOS in the extracted root:

```sh
lean --version
python3 -B verify.py
python3 -B frontier.py
```

No provider call, private repo credential, external solver or network required once the toolchain is present. Use default Python assertions (no -O). The runner compiles in fresh temporary directories; LEAN_PATH points only at each build. It rechecks byte pins, parent index projections, original Python output and all controls. [frontier.py](frontier.py) is an arithmetic checker with examples, not an extracted controller. [finite.py](finite.py) searches the two actual Boolean registers, flip choices, query trees and actions rather than taking the communication bounds as a solver. Small inputs only. The checked theorems are the authority for unbounded parameter claims.

## What was compared

[BASE.json](BASE.json) gives pinned module hashes and every upstream source location. [logs/parents.json](logs/parents.json) gives independent declaration-index checks. No two identical modules are compiled twice. Per-origin counts overlap:

| Layer in insertion order | modules added | theorems added |
|---|---:|---:|
| Quiescence with predecessors | 50 | 343 |
| Revelation | 7 | 55 |
| Cover | 1 | 22 |
| Action-dependent control | 8 | 79 |
| Control Integration (535 total in that input) | 18 | 116 |
| Local Audit | 1 | 12 |
| Moving (31 including Local) | 4 | 19 |
| This extension | 14 | 98 |
| **Union** | **103** | **744** |

[Audit.lean](base/Audit.lean) is an import/print driver, hence 102 modules carry indexed declarations. The merged Lean environment checks 1,418 explicit source declarations (theorem/lemma, def, structure, inductive, abbrev; not compiler-generated projections or recursors). Of these, 729 have no axiom dependencies; only propext, Quot.sound and Classical.choice are allowed for the others. 115 of 744 theorems use none. Each label is checked by Lean. The counts are declarations, not numbers of independent scientific discoveries.

[Build](logs/lean/build.log) · [Summary](logs/lean/SUMMARY.json) · [Theorem index](INDEX.md) · [Full index](logs/lean/INDEX.json) · [Types](logs/lean/Types.log) · [Axioms](logs/lean/AxCheck.log) · [Finite counts](logs/finite.json).

96 intentional rejections: 21 Q/R (including 15 inherited Q), 12 Cover, 14 Action, 5 original 0.7, 14 Control Integration, 2 Local, 2 Moving, 26 new. Failures are checked at the specified type/decision error, not accepted merely because a compiler exited nonzero. Controls exercise type polarity, not logical completeness. Test declarations are excluded from theorem counts. The 0.7 checks reuse the five original goal/witness pairs with a common import. The [Moving numerical check](logs/moving-python.log) uses the original pricing functions and input; the [Local check](logs/local-python.log) is the public solve.py. No second multi-tool benchmark, hardware experiment or upstream Linux CI is claimed.

## Source boundary

- [Local Audit](https://github.com/effacermonexistence/rcc-lean/tree/95db5f46f150e0c15eee180637514e58b19006e1/research/local-audit): [ZIP](originals/RCC-Local-Audit.zip) and [report](originals/RCC-Local-Audit.ko.md) checked against the supplied digests.
- [Moving](https://github.com/effacermonexistence/rcc-lean/tree/feeb43bb65f8f343946810109c9017ddaf0369e0/research/rcc-moving): [ZIP](originals/RCC-Moving.zip) and [report](originals/RCC-Moving.ko.md). Computed SHA-256 [here](originals/SHA256SUMS); every file in the ZIP matches the pinned [Git blob tree](originals/moving-tree.tsv). The initial message gave no independent Moving digest. Parent chain: Moving → Local → [Control Integration](https://github.com/effacermonexistence/rcc-lean/tree/72cd15dfa277ace97fd5f1c92560fd26362dc4d8/research/control-integration). Moving's original Adaptive.lean is untouched; our distinct module is BinaryCore.lean.
- [Action branch](https://github.com/effacermonexistence/rcc-lean/tree/a52e595d6d7c5ca804bcbeb5b8377018a5920dd1/research/action-dependent-control) · [earlier collection](https://github.com/effacermonexistence/rcc-lean/tree/df4c0da5035649acfb2648811b7a47f00e516343/research/review-handoff). [PREVIOUS.ko.md](PREVIOUS.ko.md) is a preserved earlier comparison, not a new experiment. The supplied 18-package archive was checked as an archive, not rebuilt as a single project. [Detached checks](logs/archive.json) · [local siblings check](logs/archive-local.json). The latter includes two neighboring archives separate from the 18.
- Optional, if the exact external originals are available: `python3 -B verify.py --archive /path/to/research.zip --parents /path/to/parent-zip-folder`. Parent folder should have the five pre-Local ZIPs named in BASE.json; Local and Moving are already included. This mode re-reads older ZIPs rather than relying on their recorded digests. Test source files are bundled to make the normal mode self-contained. The original archives, earlier studies and public releases remain independent of this derived package.
