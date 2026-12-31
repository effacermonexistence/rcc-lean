# RCC · One approval, how many executions?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 보고서](packages/RCC-Commit-Recovery/REPORT.ko.md) · [English paper](packages/RCC-Commit-Recovery/README.md) · [450 statements](packages/RCC-Commit-Recovery/INDEX.md) · [Download the study](archives/RCC-Commit-Recovery.zip?raw=true)

A command was authorized. It hasn't executed yet. **Should the next version try again?** If the original request was lost, yes. If it is still on the way and will execute, an unconditional retry can cause a second effect. A receipt alone cannot resolve the dilemma.

This study continues [Cross Meaning and Effect](../rcc-cross-meaning/README.md) and [Amendment Closure](../rcc-amendment-closure/README.md) without changing those sources.

## What the new proofs add

1. **A counterexample.** The smallest safe one-step list of possible obligations can lose a real obligation when passed to the next step as an exact ledger. [Two approved steps](packages/RCC-Commit-Recovery/proof/AmbiguousPrefix.lean)
2. **Two repairs.** Keep possible histories together with their debts, or keep one upper bound and allow smaller live sets. We characterize exactly when one updater can be safe on upper bounds and exact on exact inputs. This is strictly stronger than separating events at equal input. [History](packages/RCC-Commit-Recovery/proof/Belief.lean) · [Upper bound](packages/RCC-Commit-Recovery/proof/Envelope.lean)
3. **Observation versus enforcement.** Characterize when one extra execution is justified. Alternatively, serialize all attempts against one persistent identity at the point of effect. In that model at most one effect is unconditional along allowed runs; exactly one also requires at least one eligible arrival. [Repair](packages/RCC-Commit-Recovery/proof/Repair.lean) · [Receiver](packages/RCC-Commit-Recovery/proof/OneSink.lean) · [Deadlines](packages/RCC-Commit-Recovery/proof/EndToEnd.lean)
4. **Resource limits.** Quantify how many trusted label values can replace a reporting path in the one-loss boundary case, and the exact state count for independently replayable identities. [Side labels](packages/RCC-Commit-Recovery/proof/SidePrice.lean) · [Memory](packages/RCC-Commit-Recovery/proof/ReplayMemory.lean)

## Inspect and challenge

Unzip into an empty directory. Open `RCC-Commit-Recovery/Sandbox.html` locally to compare the two paths and change the interruption point in the recorded SQLite experiment. Reproduce from inside the extracted study with `python3 -B verify.py` (Lean 4.19.0; Python 3.12 with SQLite). No network or model calls.

**55 modules · 450 theorems/lemmas (94 additions) · 836 explicit declarations audited · 80 intended rejections · 8,608 finite comparison rows · 12 local transaction cases.** This is a conditional research model. Local database effects do not establish atomicity at a remote or physical endpoint.

[Replay record](recorded/RCC-Commit-Recovery.replay.txt) · [Inputs, falsifiers and prior art](packages/RCC-Commit-Recovery/DATA.md) · [Archive digest](archives/RCC-Commit-Recovery.zip.sha256) · [Catalog](CATALOG.json) · [File checksums](PUBLICATION.sha256)
