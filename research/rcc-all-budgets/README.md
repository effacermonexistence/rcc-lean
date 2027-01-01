# How many checks are necessary if any number can lie?

**RCC research · exact worst-case decisions from single-use tests**  
Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어 보고서](packages/RCC-All-Budgets/REPORT.ko.md) · [Mathematical paper](packages/RCC-All-Budgets/README.md) · [Prior art](packages/RCC-All-Budgets/REDUCTIONS.md) · [RSI application](packages/RCC-All-Budgets/RSI.md) · [ZIP](archives/RCC-All-Budgets.zip?raw=true) · [SHA-256](archives/RCC-All-Budgets.zip.sha256)

A reader needs one binary decision from a fixed menu. Each position can be read once. Up to **b** ordinary replies may be wrong and up to **h** others may be marked missing. We prove a static necessary-and-sufficient condition for every depth under a structural restriction: any honest symbol shared across opposite labels belongs to exactly that pair. Same-label groups may be large.

## An example you can run

Take the first 12 observation sites on a ring of 27 cells. Decide the direction of a stable train of waves from aligned full-circuit records. With one possible omission:

| Lies allowed | 0 | 1 | 2 | 3 | 4 or more |
|---|---:|---:|---:|---:|---|
| Exact worst-case reads | 3 | 5 | **8** | **10** | Impossible |

[Full formula](packages/RCC-All-Budgets/proof/PriceThree.lean#L103) · [Specific optima](packages/RCC-All-Budgets/proof/PriceThree.lean#L130). For the interactive six-world subproblem, download the ZIP, extract it and open **Lab.html** locally. Or run the [Python reader](packages/RCC-All-Budgets/TOOL.md).

## What changed

- The earlier three-world and single-lie candidates are special cases of one [all-budget law](packages/RCC-All-Budgets/proof/Price.lean#L90). After distance feasibility, the read count is $2b+h+1$ plus the larger of a rival-family charge and a one-read opening surcharge. No tree search occurs in the formula.
- [Which site to read next](packages/RCC-All-Budgets/proof/Statistics.lean#L74) · [Compressed matching case](packages/RCC-All-Budgets/proof/MatchingDepth.lean#L44) · [Limits on other tables](packages/RCC-All-Budgets/proof/LimitsAll.lean#L43). Without the structural condition, the fee is a lower bound, and a decision search can still be necessary.
- For recursive upgrades, [configuration-indexed reader and effect preservation](packages/RCC-All-Budgets/proof/Rounds.lean#L115) are distinct requirements. A [hidden version](packages/RCC-All-Budgets/proof/Version.lean#L51) or an [ignored veto](packages/RCC-All-Budgets/proof/Version.lean#L90) breaks the intended guarantee. This is mathematical design evidence, not deployment certification.

## Verification

[Replay instructions](packages/RCC-All-Budgets/VERIFY.md) · [Theorem index](packages/RCC-All-Budgets/INDEX.md) · [Dependencies](packages/RCC-All-Budgets/evidence/axioms.log) · [New finite comparisons](packages/RCC-All-Budgets/evidence/cost.json) · [macOS and Linux logs](recorded/RCC-All-Budgets.replay.txt) · [Linux console](recorded/RCC-All-Budgets.linux.log) · [Publication inventory](PUBLICATION.sha256)

Lean 4.19.0 · 77 modules · 430 inherited + 86 new theorem/lemma commands · 60 expected rejections. The new finite study compares static depth to direct minimax on 267,771 instances. Replays use separate extractions on one physical host. Mathematical priority remains unresolved. This research branch does not replace a release.
