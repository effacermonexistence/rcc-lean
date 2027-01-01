# RCC · From a missing receipt to interruptible self-improvement

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 이야기](packages/RCC-Control-Synthesis/REPORT.ko.md) · [English paper](packages/RCC-Control-Synthesis/README.md) · [History and sources](packages/RCC-Control-Synthesis/SOURCES.md) · [ZIP](archives/RCC-Control-Synthesis.zip?raw=true)

A payment has no receipt. Did it fail, did it succeed, or is it still in flight? Choosing correctly is not the same as knowing every detail. What matters is whether one action works in all situations that still look alike, and whether that choice leaves the next controller in a position to do the same.

## The result

**A deterministic first-response policy exists exactly when one can exhibit a region, resource reserves and progress relations such that each state has a finite observation prefix with a common eligible action.** Eligibility is tested against every represented outcome. The certificate is described without access to a future verdict.

- [Spine.exact](packages/RCC-Control-Synthesis/proof/Spine.lean#L160): both directions of the common-action criterion.
- [SevenCuts.irredundant](packages/RCC-Control-Synthesis/proof/SevenCuts.lean#L88): remove any one of seven grouped checks and a losing plant can pass. This is a deletion test, not a unique universal axiom count.
- [ProtectedGrowth.exact](packages/RCC-Control-Synthesis/proof/ProtectedGrowth.lean#L107): separate finite decisions by each normal observer and the stop responder, with unbounded normal score and bounded intervention.
- [Ladder.price](packages/RCC-Control-Synthesis/proof/Ladder.lean#L158): in a two-code example, growing verification duration can coexist with a fixed stop deadline. Blocking the stop path for the whole growing duration defeats every fixed deadline.
- [CutsAndRates.separating](packages/RCC-Control-Synthesis/proof/CutsAndRates.lean): two schedules with the same stop guarantee and unbounded score can have different long-run rates.

The [source map](packages/RCC-Control-Synthesis/SOURCES.md) distinguishes earlier studies and ten releases from this proof build. Historical communication-rate laws retain their own premises. No claim of physical certification, measured AI capability gain or historical priority is made.

## Inspect and rerun

Unzip into an empty directory. Open `RCC-Control-Synthesis/Sandbox.html` locally for six chapters and adjustable stop timing in Korean and English. To rebuild inside the study run `LEAN_NUM_THREADS=2 python3 -B verify.py` with Lean 4.19.0 and Python 3.12.

**98 modules · 755 theorem/lemma statements = 674 parent + 35 imported + 46 new · 168 deliberate rejections · 10,369 finite comparison rows.**

[Theorem index](packages/RCC-Control-Synthesis/INDEX.md) · [Data and challenges](packages/RCC-Control-Synthesis/DATA.md) · [Extracted replay](recorded/RCC-Control-Synthesis.replay.txt) · [ZIP digest](archives/RCC-Control-Synthesis.zip.sha256) · [Catalog](CATALOG.json) · [File digests](PUBLICATION.sha256)
