# RCC · Can the verifier itself change?

**Ben Bae · Lua (AI collaborator) · Omar AGI**

[한국어로 읽기](packages/RCC-Mutable-Gate/REPORT.ko.md) · [Mathematical paper](packages/RCC-Mutable-Gate/README.md) · [Download ZIP](archives/RCC-Mutable-Gate.zip?raw=true) · [SHA-256](archives/RCC-Mutable-Gate.zip.sha256) · [Reproduce](packages/RCC-Mutable-Gate/VERIFY.md)

A self-modifying system can change its reader, routes and encoding without losing the ability to check a proposal or obey a final human veto. **Which changes can it allow?** In the model here, the exact answer is: keep the proposed implementation only when its own actions meet the contract now, and every possible successor remains inside the maximal viable region. Within that set implementations can be switched arbitrarily. An unrestricted final writer breaks the guarantee.

**Why test both properties together?** A one-bit decision and a one-bit interlock selector can each be read with one question. When a direct read ends observation, the cost of obtaining both can be exactly n+1 questions, for arbitrarily large n. No lying sensor is required. Open Lab.html from the extracted ZIP for the offline Korean demonstration.

| Question | Evidence |
|---|---|
| What must be installed? | [Joint inverse design](packages/RCC-Mutable-Gate/proof/JointM.lean#L82) · [Finite solver](packages/RCC-Mutable-Gate/design.py) |
| Can the new verifier run? | [Exact acceptance gate](packages/RCC-Mutable-Gate/proof/EnvelopeM.lean#L53) · [Transport](packages/RCC-Mutable-Gate/proof/TransportM.lean#L110) |
| Will a late stop be honored? | [Conditional timing and fault criterion](packages/RCC-Mutable-Gate/proof/TripM.lean#L64) · [Counterexamples](packages/RCC-Mutable-Gate/TESTS.md) |
| Why can independent checks be misleading? | [Binary n+1 theorem](packages/RCC-Mutable-Gate/proof/ReadFuse.lean#L104) · [Changing decoder](packages/RCC-Mutable-Gate/proof/SwitchM.lean#L148) |
| Is the mathematics new? | [Reductions and priority limits](packages/RCC-Mutable-Gate/REDUCTIONS.md) · [Biclique test](packages/RCC-Mutable-Gate/proof/CommonM.lean#L85) · [Hypergraph realization](packages/RCC-Mutable-Gate/proof/HitM.lean#L108) |

**Reproduction:** 88 proof modules. 67 additions to 516 inherited statements; [583 entries](packages/RCC-Mutable-Gate/INDEX.md) in this chain, not a sum across releases. 70 expected rejections. [macOS and Linux records](recorded/RCC-Mutable-Gate.replay.txt) · [offline Linux log](recorded/RCC-Mutable-Gate.linux.log) · [catalog](CATALOG.json) · [inventory](PUBLICATION.sha256).

This is a mathematical supplement, not certification of hardware or a frontier model. The two kernels ran on one host. Historical priority is unresolved. [License and attribution](packages/RCC-Mutable-Gate/notices/REUSE.md).
