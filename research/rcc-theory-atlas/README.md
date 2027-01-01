# RCC Theory Atlas

**Ben Bae · Lua (AI collaborator) · Omar AGI**

[한국어로 읽기](packages/RCC-Theory-Atlas/REPORT.ko.md) · [English paper](packages/RCC-Theory-Atlas/README.md) · [Source map](packages/RCC-Theory-Atlas/SOURCES.md) · [General criterion / 일반 판정식](packages/RCC-Residence/REPORT.ko.md) · [Atlas ZIP](archives/RCC-Theory-Atlas.zip?raw=true)

**Each version can shrink errors on its own and still amplify them when versions alternate.** For the two specific positive matrices below we can do more than show a bad trajectory: we can prove the exact minimum number of steps a version must stay in place to guarantee bounded amplification, even if the observer checks in the middle of an update block.

$$
A=\frac14\begin{pmatrix}2&3\\1&2\end{pmatrix},\qquad B=A^{\mathsf T}.
$$

| How long each version runs | Length after 48 steps relative to start | What the proof says |
|---|---:|---|
| One step | 15.671 × | A growing path exists. |
| Two steps | 1.096 × | Growth can still be unbounded. |
| Three steps | 0.357 × | All schedules with minimum residence ≥ 3 have squared length at most twice the initial squared length. |

The examples alternate from (2,3), holding each version for exactly the stated duration. The all-schedules result is a theorem, not an extrapolation from these traces. [Exact threshold](packages/RCC-Theory-Atlas/proof/BoundedSwitch.lean#L97) · [Lower witness](packages/RCC-Theory-Atlas/proof/Dwell.lean#L135)

**Does waiting to switch also mean waiting to stop?** Not necessarily. In a separate interruption model sharing the same residence setting, the least feasible deadline with two exposure units is R+3 ticks if the stop signal queues, versus R+1 with priority. R counts other blank ticks. The two queue disciplines are assumptions, not physical measurements. [Joint result](packages/RCC-Theory-Atlas/proof/Atlas.lean#L23)

## Beyond this pair: decide infinitely many schedules with a finite test

**한 가지 예에서 끝나지 않는다.** 비음수 2×2 행렬에 공통 분모가 있고 전치 버전도 모두 허용한다면, 최소 유지 시간 k에서 버전마다 k부터 2k−1까지의 길이만 검사해도 모든 교체 순서의 유계성을 정확히 판정할 수 있다. k 한 길이만 보면 틀릴 수 있다. [한국어 해설](packages/RCC-Residence/REPORT.ko.md) · [판정기 ZIP](archives/RCC-Residence.zip?raw=true)

The [standalone supplement](packages/RCC-Residence/README.md) proves a [finite Boolean decision theorem](packages/RCC-Residence/Adjoint.lean#L331) for a finite family of nonnegative integer 2×2 updates at a common scale, closed under transpose. It also gives [a counterexample without closure](packages/RCC-Residence/Adjoint.lean#L364) and [an example where no finite minimum residence suffices](packages/RCC-Residence/Adjoint.lean#L413) for merely bounded versions. The supplement identifies the prior mathematical reductions. It neither imports nor duplicates the original proof texts.

## Other ways into the study

- [Can the sign of a growth coefficient be unknowable even with the entire curve?](packages/RCC-Theory-Atlas/proof/Ambiguity.lean#L64) Two different time-varying UCT decompositions produce identical samples at every integer time from 2 onward.
- [Can one cue restore a behavioral identity?](packages/RCC-Theory-Atlas/proof/Mind.lean#L189) The answer depends on whether states sharing that cue behave identically on every future input word.
- [Which theories and equations were checked?](packages/RCC-Theory-Atlas/SOURCES.md) Nine main texts, fifteen linked texts, four navigation pages and one index. The Korean notes distinguish original premises from added assumptions and counterexamples.

## Verify

1. Download [the archive](archives/RCC-Theory-Atlas.zip?raw=true) and [its SHA-256](archives/RCC-Theory-Atlas.zip.sha256). Extract into an empty directory.
2. Inside **RCC-Theory-Atlas**, open **Sandbox.html** locally to explore the switch schedules, STOP timing, coefficient ambiguity and phase cancellation.
3. Run `LEAN_NUM_THREADS=2 python3 -B verify.py` using Lean 4.19.0 and Python 3.12. [Protocol](packages/RCC-Theory-Atlas/DATA.md) · [Extracted replay log](recorded/RCC-Theory-Atlas.replay.txt).

**Atlas:** 111 proof modules · 948 theorems and lemmas (755 retained, **193 added**) · 226 expected rejections · 13,963 finite comparisons with zero disagreements.

**Residence supplement:** [separate archive](archives/RCC-Residence.zip?raw=true) · [SHA-256](archives/RCC-Residence.zip.sha256) · [34 theorems and lemmas](packages/RCC-Residence/INDEX.md) · 8 expected rejections · 6,144 finite comparisons with zero disagreements. Run the same command from this separate extraction. [Replay](recorded/RCC-Residence.replay.txt).

Across the two packages there are 227 added proof statements, including lemmas and alternate proofs, not 227 independent discoveries. The results are conditional mathematics, not evidence of physical control, universal cognitive laws or priority.

[Proof index](packages/RCC-Theory-Atlas/INDEX.md) · [New signatures](packages/RCC-Theory-Atlas/evidence/proof/types.log) · [Dependencies](packages/RCC-Theory-Atlas/evidence/proof/axioms.log) · [Catalog](CATALOG.json) · [Publication manifest](PUBLICATION.sha256)
