# A direction that emerges between observers

**RCC research · Ben Bae · Lua (AI collaborator) · Omar AGI**

[한국어 보고서](packages/RCC-Emergent-Observer/REPORT.ko.md) · [English paper](packages/RCC-Emergent-Observer/README.md) · [ZIP](archives/RCC-Emergent-Observer.zip?raw=true) · [SHA-256](archives/RCC-Emergent-Observer.zip.sha256)

On a ring of 60 cells, a pulse train can turn either way. The detectors sit at 6, 10 and 15. Choose any two in advance: some opposite trains will look identical forever. Read all three: one circuit suffices. Now let the first reading choose the second detector. **Two readings suffice, even on installed panels where every one of arbitrarily many fixed detectors is indispensable.** The sequential protocol uses a second circuit. It saves record reads, not installed hardware.

## What changes when the ring can shift between observations?

On the same three addresses on a 1,001-cell ring, consider regular trains of spacing 7, 11 or 13. The direction and spacing stay fixed. Each serial read covers a whole circuit at a single site.

| Between-circuit phase change | Worst-case serial reads |
|---|---:|
| None | 2 |
| Up to one cell either way per boundary | 3 |
| Arbitrary | No guarantee, even with an infinite history |

The [normalized classification](packages/RCC-Emergent-Observer/proof/Drift.lean#L105) and [one-cell witness](packages/RCC-Emergent-Observer/proof/Thousand.lean#L31) are machine checked. The paper explains the hand reduction from arrivals to relative displacements. A separate [reset countermodel](packages/RCC-Emergent-Observer/proof/Reset.lean#L48) operates directly on single-pulse observations.

## Read or reproduce

- [Download the experiment](archives/RCC-Emergent-Observer.zip?raw=true), extract and open Lab.html locally. It compares directions, removes detectors, tries adaptive readout and changes bit-error budgets.
- [Fixed panels](packages/RCC-Emergent-Observer/proof/Coalition.lean#L128) · [arbitrary order](packages/RCC-Emergent-Observer/proof/Orders.lean#L88) · [adaptive readout](packages/RCC-Emergent-Observer/proof/Adaptive.lean#L102) · [noise reverses the optimum](packages/RCC-Emergent-Observer/proof/Design.lean#L71)
- [Lean index](packages/RCC-Emergent-Observer/INDEX.md) · [Reproduction guide](packages/RCC-Emergent-Observer/VERIFY.md) · [Prior art and scope](packages/RCC-Emergent-Observer/SCOPE.md)
- [macOS + Linux](recorded/RCC-Emergent-Observer.replay.txt) · [Linux console](recorded/RCC-Emergent-Observer.linux.log) · [File hashes](PUBLICATION.sha256)

Lean 4.19.0 · 27 modules · 117 new + 123 inherited statements · 25 expected rejections. The macOS host and Linux guest ran on the same physical host. This is a conditional result on collective observation, not an assertion of priority, subjective consciousness or physical safety. Existing releases are unchanged.
