# Replication and falsification

[English paper](README.md) · [Korean report](REPORT.ko.md) · [Scope](SCOPE.md) · [Index](INDEX.md)

## Offline verification

Verify the sibling digest of the ZIP before extracting it. In a fresh extraction enter RCC-Hidden-Version and use Lean 4.19.0 and Python 3.12 (recorded on macOS arm64 using Python 3.12.16). No external libraries or services are needed for the core replay. Keep temporary files and the previous archive outside the study root.

```sh
lean --version
python3 --version
python3 -B verify.py
```

[verify.py](verify.py) checks the inventory before and after, builds modular sources in an empty directory, audits dependency reports, and repeats the check as a single unit with `--trust=0`. The single unit retains Std, removes local import lines and replaces three inherited modules' separate print commands with the combined audit. This is a fresh same-host check, not independent third-party replication. [Build](evidence/build.log) · [Formal summary](evidence/proof/formal.json) · [All indexed declarations](evidence/proof/index.json) · [Axiom report](evidence/proof/axioms.log) · [Added theorem signatures](evidence/proof/types.log).

The scanner indexes explicit named source declarations, not generated declarations or diagnostic helpers. Warnings are errors. No placeholders or new custom axioms are permitted. Only Classical.choice, Quot.sound and propext are allowed in the dependency reports. The expected false examples in [Reject.lean](Reject.lean) must fail on the intended lines with the false-decision diagnostic; an unrelated compilation failure cannot pass. [Rejections](evidence/proof/negative.log). The authoring path `--record` is not the verification path and requires an absent proof evidence directory.

All 65 parent modules were retained byte for byte, including 529 proof statements and their earlier verified interfaces. Nine modules add 65 theorems. The 124 negative examples comprise 100 inherited and 24 additional tests. Only this dependency closure is counted. For the optional source check, download the [parent ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/5f4d74f7924f0095a96a798d65809efed341059a/research/rcc-split-effect/archives/RCC-Split-Effect.zip) outside this directory, then run `python3 -B check-origin.py /path/to/RCC-Split-Effect.zip`. [Hashes](basis.json) · [Receipt](evidence/origin.log). The parent manifest applies to that archive alone. Parent experiments need not be added to this study's totals.

## Three separate numerical checks

[Grid.lean](Grid.lean) generates headerless CSVs. [explore.py](explore.py) checks their row identities, outcomes and counts. [Summary](evidence/proof/summary.json).

1. [Ordered pairs](evidence/proof/pairs.csv): 16,384 rows, columns i,j,directed gap,depth,price,two-mode acceptance at T=6. Decode the low five bits of each index (0–127, least significant first) as D,V,a,b,e. Gain is 1+floor(index/32); drift is 1 for gains 3 or 4, 0 otherwise. Sample cost alternates between 1 and 2 every five indices. Retry reserve is floor(index/3) mod 3. The Python reference enumerates intersecting numeric levels for both hypothetical transmitted bits and uses a dynamic program over allowed onsets, both error counts and common erasures. Reference 1 permits full intervals in this grid; larger references translate them, and a lower one cannot create a new overlap. For the finite-price cases the first empty intersection occurs by six slots. For a failed gap the numeric depth and price columns are placeholders from the expression, **not** valid costs. Those cases are checked by an explicit constant-level intersection and rejection, not extrapolation from a short search. There are 2,048 directed permanent overlaps and 2,206 ordered rows where both diagonal tests pass at six ticks but the combined roster fails. The grid is designed, not a frequency estimate.
2. [Decisions](evidence/proof/read.csv): 19,530 rows, columns roster, length, code, decision (0 suppress, 1 retry, 2 wait). Each of five rosters uses reference zero and all words of length 0–5 over 0,1,2,3,erasure, with earliest digit least significant. Rosters are the four examples in the paper, then the one-negative-error reset example. The deterministic output is checked on the full grid. Actual language membership is checked separately by enumerating onsets and physical level sets. Only **214** words fall in the sampled legal languages: 177 resolved, 37 waiting. No correctness guarantee attaches to the 19,316 out-of-contract inputs. The conservative positive band test may include impossible readings when the reference is smaller than the drift. A deployment needs a separate validity gate.
3. [Cycles](evidence/proof/cycles.csv): 40 rows, columns h, schedule-state count, upper bound, required single-sample blocks. For h=1…40 a separate Python graph walk tests all four ordered initial pairs using numeric level intersections and a repeated-pair stop rule. It checks both the Lean output and the h(h+1) result. This is not a test of arbitrary transition systems.

Development checks exposed two harness issues: an initial Python reference used actual nonnegative backgrounds where the reader intentionally uses a larger positive band, and a binder spelling collided with the placeholder scanner. The reference now tests implementation and legal-language behavior separately; the binder was renamed without relaxing the scanner. The [recorded build](evidence/build.log) concerns the resulting sources.

Replay compares the generated evidence directory byte for byte and checks that [Sandbox.html](Sandbox.html) renders from the recorded cyclic rows. The four case presets are fixed illustrations of the proved instances. Optional UI check: use Node with Playwright and run `CHROME=/path/to/chromium node check-viewer.cjs`. [Viewport checks](evidence/viewer.log). No physical timing, grant enforcement or external device was tested.
