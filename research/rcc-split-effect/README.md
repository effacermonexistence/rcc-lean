# RCC · What if the device acted but the writer died?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 보고서](packages/RCC-Split-Effect/REPORT.ko.md) · [English paper](packages/RCC-Split-Effect/README.md) · [Proof index](packages/RCC-Split-Effect/INDEX.md) · [Download the study](archives/RCC-Split-Effect.zip?raw=true)

A writer may disappear just before a command reaches a device or just after it takes effect. **The same blank journal can require opposite actions.** We ask what can replace a transaction shared by that journal and the physical effect.

[Commit Recovery](../rcc-commit-recovery/README.md) assumed a serialized receiver with an atomic consumption mark. This study instead uses an actual limit on old work, exclusive authority for a single replacement, and evidence of the effect itself. These assumptions must be established separately for any real installation.

## Exact limits in the single-replacement model

For a trustworthy pre-request reference, an effect of size G, background drift bounded by ±J and a deadline T, the necessary and sufficient conditions for the specified recovery task are:

> **G > 2J** and **T ≥ D + V + a + b + e + 1 + δ**.

D bounds old-work resolution, V bounds observation lag, a and b bound bit errors in the two possible outcomes, e bounds visible erasures and δ is the required reserve for one successful replacement. One sample costs one tick. If the intervals overlap, waiting longer cannot resolve every case.

- [Calibrated.exactCost](packages/RCC-Split-Effect/proof/Calibrated.lean) · [FinishCut.sharp](packages/RCC-Split-Effect/proof/FinishCut.lean) — necessity includes prefix-dependent early decisions.
- [Interrogate.noTotalSearch](packages/RCC-Split-Effect/proof/Interrogate.lean) — separating every pair of worlds does not suffice for a terminating passive search.
- [SplitLab.throughChanges](packages/RCC-Split-Effect/proof/SplitLab.lean) — repeated recovery can tolerate changing readers and lost deliveries, with at-most-once safety separated from progress. No unconditional delivery claim.
- [Restart.lastEffect](packages/RCC-Split-Effect/proof/Restart.lean) — disabling new sends can still leave one round of outstanding work.

## Reproduce it

Extract the ZIP into an empty folder. Inside RCC-Split-Effect run `python3 -B verify.py` with Lean 4.19.0 and Python 3.12 with SQLite. Open `Sandbox.html` locally to inspect recorded experiments and try different bounds.

**529 theorem/lemma statements including 79 additions · 65 modules · 994 explicit declarations audited · 100 negative controls · 35,451 finite comparison rows · 32 interrupted local writers.**

The trial uses separate disposable databases, a simulated meter and process exits at defined cut points. It does not demonstrate physical independence or certify a deployed system.

[Data, scope and falsifiers](packages/RCC-Split-Effect/DATA.md) · [Recorded trials](packages/RCC-Split-Effect/evidence/proof/interruptions.json) · [Archive replay](recorded/RCC-Split-Effect.replay.txt) · [Digest](archives/RCC-Split-Effect.zip.sha256) · [Catalog](CATALOG.json) · [Checksums](PUBLICATION.sha256)
