# RCC Autonomy Frontier

Ben Bae · Lua (AI collaborator) · Omar AGI  
Independent reproduction and integration, 2026-12-30 UTC. Local research snapshot, not a public release.

[한국어 연구 보고서](REPORT.ko.md) · [원본 정리별 감사](AUDIT.ko.md) · [Mathematics](MATHEMATICS.md) · [Reductions](PRIOR.md) · [Theorem index](INDEX.md) · [Independent reviewer handoff](HANDOFF.md)

**What changed.** A hidden counterfactual human is not an online oracle in the original. But fitting a reference after seeing the outputs is only a consistency test. We separate actual enforcement, exact matching against all admissible profiles, and a set of protected choices. We then ask which evidence really has to be trusted when selecting an indefinite policy. A critical family in the previous physical shutdown game is reduced to the survivor version of the Rényi–Ulam game. This is a reduction, not a priority claim.

## Run

Requires Lean 4.19.0 (Std only) on PATH and Python 3.12 (only standard library). Tested on macOS arm64, CPython 3.12.16. The source's first-line platform was Linux. A fresh independent Linux replay of the merged package would be useful. No network or account required after toolchain setup.

After checking the separately provided ZIP digest, extract into a fresh directory. From this root:

```sh
lean --version
python3 --version
# macOS alternative: shasum -a 256 -c SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
python3 -B verify.py
# For a second, isolated replay of the entire earlier Five-Rate ZIP:
python3 -B verify.py --prior
```

The last command includes the preceding default replay. Do not run Python in optimized mode. The verification driver uses temporary build paths, checks source pins and the 22-file Git tree projection, executes an untouched copy of the original driver, recompiles all 125 modules in one environment, generates the declaration index, audits dependencies, checks expected type mismatches, and compares finite results. The original execution log is checked after excluding its host-identification line. The earlier checker's optional external 18-archive and parent comparisons are outside this bundle. No software, model weights or prior source files are updated.

To run only the unmodified upstream verification:

```sh
(cd upstream && sha256sum -c SHA256SUMS && bash run.sh)
```

The original SHA256SUMS lists 14 items. Six other log files and the manifest itself are also accounted for by ZIP and Git checks. Reject.lean is expected to produce exactly five type mismatches. Do not treat any unrelated compiler failure as a negative-control pass.

## Evidence

| Source | Snapshot | Role |
|---|---|---|
| [RCC-Autonomy](https://github.com/effacermonexistence/rcc-lean/tree/609579a469f4c1cd04c240cc445c500731dc0c8b/research/rcc-autonomy) | [Original ZIP](originals/RCC-Autonomy.zip), [external Korean report](originals/RCC-Autonomy.ko.md), [pins](originals/SHA256SUMS), [commit projection](originals/commit.json) | 43 incl. 12 inherited; [upstream/](upstream/) is the unmodified expanded copy |
| [Five-Rate Frontier](https://github.com/effacermonexistence/rcc-lean/tree/86bd16778b6c789fbebc3248dd279f1bc24f004e/research/five-rate-frontier) | [Original ZIP](originals/RCC-Five-Rate-Frontier.zip), SHA-256 d76c2f5a97db6e80be44805b6dcc2b5782bb2a0adaddcbd7014f7912ab499b8f | 744. Of its 103 modules, 101 are in prior/, Moving and Unbounded are identical in upstream/ |
| [New source](proof/) | 16 additional modules; 108 theorems/lemmas | No edits to old declarations; use the merged build, not concatenated packages |

Union: 744 + (43 − 8) + 108 = **887 named theorems**. Of the 12 called inherited by Autonomy, Core's four are new to the Five-Rate environment. The 8 Moving + Unbounded theorems overlap. The count is by source declarations, not distinct conceptual breakthroughs.

- [Original raw replay](logs/original.log) · [original source hashes](logs/source.sha.log) · [isolated previous replay](logs/Previous.log) · [merged build](logs/lean/Build.log)
- [Summary](logs/lean/SUMMARY.json) · [all 1,700 explicit declarations](logs/lean/INDEX.json) · [axioms](logs/lean/AxiomScan.log) · [types, original and additions](logs/lean/Types.log). The index covers named theorem/lemma, def, structure, inductive and abbrev heads, not all compiler-generated declarations. 895 explicit declarations and 158 theorems need no axioms. The only other dependencies allowed are propext, Quot.sound and Classical.choice. All 1,418 prior entries match by qualified name, source hash, line, kind and axiom set.
- [5 upstream errors](logs/lean/Reject.log) · [26 additional deliberate rejections](logs/lean/Invert.log) following [positive witnesses](checks/Valid.lean). These check signs and types, not independence of mathematical assumptions. The prior 96 checks were run separately. No controls inflate the research counts.
- [Finite oracle](differential.py) · [counts](logs/differential.json). 98,696 comparisons incl. 7,915 from the original scope, no mismatches. They are not 98,696 independent real observations. The script separately checks paired errors, corrupted veto reports, physical action games and dual survivor constraints. It exercises a different algorithm on small cases, not a Lean proof of Python correctness.

## Formal dependency map

1. [HistoryLaw](proof/HistoryLaw.lean) → [Identification](proof/Identification.lean) → [Apparent](proof/Apparent.lean) → [Rights](proof/Rights.lean): compare the actual-command system, candidate history profiles, physical and procedural obligations. [Unroll](proof/Unroll.lean) returns to arbitrary original human state types.
2. [Certificates](proof/Certificates.lean) → [WidthRate](proof/WidthRate.lean) → [Budget](proof/Budget.lean): masks, evidence fibers, critical widths and integer error budgets. [Changing](proof/Changing.lean) explicitly implements a model with rotating faults.
3. [AdaptiveEvidence](proof/AdaptiveEvidence.lean) → [MenuGap](proof/MenuGap.lean) → [ThresholdMenu](proof/ThresholdMenu.lean) → [QueryBound](proof/QueryBound.lean): when adaptive sensing differs from a fixed battery. [Frontiers](proof/Frontiers.lean) covers minimax risk, authorization and common-mode failures.
4. [TimeScope](proof/TimeScope.lean) → [Dual](proof/Dual.lean): the post-experiment policy condition, switching counterexample and the exact mirrored-survival reduction.

This is a proof package, not a verified implementation of a causal sensor, a model of human utility, or evidence of physical safety under unrestricted recursive change.
