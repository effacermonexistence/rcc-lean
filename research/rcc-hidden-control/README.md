# RCC · Control without reading the whole agent

**Ben Bae · Lua (AI collaborator) · Omar AGI**

[한국어 보고서](packages/RCC-Hidden-Control/REPORT.ko.md) · [Mathematical paper](packages/RCC-Hidden-Control/README.md) · [Download ZIP](archives/RCC-Hidden-Control.zip?raw=true) · [SHA-256](archives/RCC-Hidden-Control.zip.sha256) · [Reproduce](packages/RCC-Hidden-Control/VERIFY.md)

**An agent with one hidden bit sent an extra work pulse. We left the faulty program unchanged and removed its ability to address the protected endpoint.** The same signal became only a proposal. Without an external grant it produced zero protected pulses. A matched job still ran. Put the fault back in the last writer and it escaped again.

[Observed results](packages/RCC-Hidden-Control/evidence/lab.json) · [Counterexamples](packages/RCC-Hidden-Control/evidence/faults.json) · [Protocol](packages/RCC-Hidden-Control/LAB.md). Open Lab.html from the extracted ZIP to replay the experiment offline.

## What must be known?

| Question | Exact result |
|---|---|
| When can human control survive unseen state changes? | [The initial uncertainty set must be in the winning region](packages/RCC-Hidden-Control/proof/Invisible.lean#L76). Each public input needs one common action whose every possible continuation is still viable. |
| When is the installed policy itself acceptable? | [Every reached history must offer a nonempty subset of the admissible actions](packages/RCC-Hidden-Control/proof/Invisible.lean#L66). |
| Can the internal proposer have arbitrary memory? | [Yes, under exclusive mediation and closure for every proposed message](packages/RCC-Hidden-Control/proof/SealedPort.lean#L49). This does not force cooperation. |
| How much state cannot be discarded? | [Twelve states are necessary and sufficient](packages/RCC-Hidden-Control/proof/Residual.lean#L81) to reproduce this particular desk's normal work pulses. Four final-bit probes distinguish them. |
| Can finite testing alone establish the boundary? | [No fixed test depth excludes a later hidden failure](packages/RCC-Hidden-Control/proof/Delayed.lean#L29). |

**Sandbox scope:** 49,152 state / input / raw proposal combinations. [1,728 normalized measured cells](packages/RCC-Hidden-Control/proof/ValveRecord.lean#L212) checked against the formal design; ten injected faults detected. The protected effect is a synthetic OS-pipe byte. [Limitations and literature](packages/RCC-Hidden-Control/LIMITS.md). No hardware or frontier-system certification.

**Proof scope:** [65 additional statements](packages/RCC-Hidden-Control/INDEX.md). [Full chain](packages/RCC-Hidden-Control/FullChain.lean) includes 641 parent statements once, for 706 total. A smaller independent replay compiles 116 including 51 supporting statements. [Build and sandbox logs](recorded/RCC-Hidden-Control.replay.txt) · [Offline Linux](recorded/RCC-Hidden-Control.linux.log) · [Catalog](CATALOG.json) · [Inventory](PUBLICATION.sha256) · [Reuse](packages/RCC-Hidden-Control/notices/REUSE.md).
