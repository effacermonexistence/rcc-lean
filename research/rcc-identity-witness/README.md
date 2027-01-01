# RCC × ISEI · How many possible pasts disprove recovery?

**Ben Bae · Lua (AI collaborator) · Omar AGI**

[한국어 연구 보고서](packages/RCC-Identity-Witness/REPORT.ko.md) · [English paper](packages/RCC-Identity-Witness/README.md) · [Prior-art audit](packages/RCC-Identity-Witness/ORIGINALITY.md) · [Download ZIP](archives/RCC-Identity-Witness.zip?raw=true)

**둘씩 비교하면 모두 풀리는 문제도, 전체를 한 번에 처리하는 복원 절차는 없을 수 있다.** 이번 연구는 실패를 증명하기 위해 최악의 경우 몇 가지 과거를 함께 봐야 하는지 계산한다. 과거의 행동을 복원하는 것과 주관적 경험이 같다고 판단하는 것은 별개의 문제다.

## One copy, one question

Which behavior should be restored, 0 or 1? Only the reply to the one chosen question is visible to the controller.

Possible past | Reply I | Reply II | Original behavior
---|---:|---:|---:
A | 1 | 1 | 1
B | 1 | 0 | 0
C | 0 | 1 | 0

For A and B choose II. For A and C choose I. For B and C just answer 0. But on all three pasts, question I loses the distinction between A and B; II loses it between A and C. Every pair works and the whole set fails.

## Exact worst case

For an immutable bit and a single adaptive run of D ≥ 1 questions with r choices per round, the largest minimal impossibility witness over all causal response tables has size:

Replies available | Exact size | Example: r=2, D=3
---|---:|---:
One | 2 | 2
Two | $(r+1)r^{D-1}$ | 12
Three or more | $2r^D$ | 16

[Exact theorem in Lean](packages/RCC-Identity-Witness/proof/Alphabet.lean#L99) · [Two-reply witness](packages/RCC-Identity-Witness/proof/TwoReply.lean#L158) · [Three-reply witness](packages/RCC-Identity-Witness/proof/Size.lean#L106)

These are sizes of minimal counterexamples, not sampling advice or probabilities. A reply can depend on previous questions. Even two replies can attain the larger bound if the target itself changes and only the post-probe bit must be reported after exactly D questions. [Changed-target separation](packages/RCC-Identity-Witness/proof/Mutation.lean#L90).

## What this establishes

- [Behavioral recovery](packages/RCC-Identity-Witness/proof/Profiles.lean#L105) uses the inherited criterion of agreement after every future input word.
- [One trajectory vs two copies](packages/RCC-Identity-Witness/proof/Continuity.lean#L65) separates interactive access from counterfactual evidence.
- [Interior-state boundary](packages/RCC-Identity-Witness/proof/Identity.lean#L13) identifies what behavioral evidence can determine, without claiming to detect experience.
- The dual Helly framework and the qualitative pairwise failure have prior art. Priority for the exact response-alphabet formula is unresolved.

## Reproduce

Download the [ZIP](archives/RCC-Identity-Witness.zip?raw=true) and [checksum](archives/RCC-Identity-Witness.zip.sha256). Extract into an empty directory. Open **Lab.html** locally to experiment in Korean. Run `LEAN_NUM_THREADS=2 python3 -B verify.py` inside RCC-Identity-Witness with Lean 4.19.0 and Python 3.12.

114 theorem statements (82 added, 32 retained) · 14 expected rejections · 9,930 Lean/Python comparisons · a separate 26,325-sample one-round census.

[Proof index](packages/RCC-Identity-Witness/INDEX.md) · [Verification guide](packages/RCC-Identity-Witness/VERIFY.md) · [Clean extraction replay](recorded/RCC-Identity-Witness.replay.txt) · [Axiom audit](packages/RCC-Identity-Witness/evidence/axioms.log) · [Catalog](CATALOG.json) · [Manifest](PUBLICATION.sha256)
