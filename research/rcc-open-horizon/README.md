# RCC · Can an infinite observation be turned into a timely action?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 보고서](packages/RCC-Open-Horizon/REPORT.ko.md) · [English paper](packages/RCC-Open-Horizon/README.md) · [674 proof statements](packages/RCC-Open-Horizon/INDEX.md) · [Study ZIP](archives/RCC-Open-Horizon.zip?raw=true)

An unrepeated signal could mean either “the old attempt was lost” or “it will become visible later.” If every finite prefix of the lost case also occurs in a paid case, **no zero-error gate can ever authorize the retry on that lost case**. This holds even if the entire infinite record would settle the question.

## The boundary without a finite-state assumption

- [PromiseGap](packages/RCC-Open-Horizon/proof/PromiseGap.lean) proves the stronger obstruction on the original [Hidden Version](../rcc-hidden-version/README.md) example.
- [Horizon](packages/RCC-Open-Horizon/proof/Horizon.lean) and [ConeTree](packages/RCC-Open-Horizon/proof/ConeTree.lean) separate full-log, per-execution and uniform decisions. Finite branching of one side's observable prefixes suffices for a closure test for the existence of a common observation bound. No finite state space is assumed.
- [DecisionSignal](packages/RCC-Open-Horizon/proof/DecisionSignal.lean) and [GrowingHistory](packages/RCC-Open-Horizon/proof/GrowingHistory.lean) separate finite decisions, uniform delay and fixed memory.
- [SandboxBridge.transfer](packages/RCC-Open-Horizon/proof/SandboxBridge.lean) gives an exact coverage condition for transferring **all safe retry gates**. Actual effects also require a separate enforcement condition.

## The sandbox

The [virtual rail](packages/RCC-Open-Horizon/proof/VirtualRail.lean) models old work, a stop, a residual energy window, independent reporting and delayed new work. A separate [event simulator](packages/RCC-Open-Horizon/rail.py) runs 3,240 parameter points in seven configurations. In one adverse configuration the control panel matches in all 3,240 trials even though all full traces violate the contract. [TwinLab](packages/RCC-Open-Horizon/proof/TwinLab.lean) gives the general counterexample to panel-only certification.

This is verification against an explicit simulation, not field certification. It separates the information required to transfer a result from evidence that a particular installation actually supplies it.

**83 modules · 674 theorems/lemmas (80 additions) · 1,278 explicit declarations audited · 148 intended rejections · 22,680 virtual plant records · 612 delay cases.**

Extract into an empty directory. Run `python3 -B verify.py` inside RCC-Open-Horizon with Lean 4.19.0 and Python 3.12. Open `Sandbox.html` locally to compare the panel with the event tap. No services or devices are contacted.

[Run details](packages/RCC-Open-Horizon/DATA.md) · [Results](packages/RCC-Open-Horizon/evidence/proof/summary.json) · [Archive replay](recorded/RCC-Open-Horizon.replay.txt) · [Digest](archives/RCC-Open-Horizon.zip.sha256) · [Catalog](CATALOG.json) · [Checksums](PUBLICATION.sha256)
