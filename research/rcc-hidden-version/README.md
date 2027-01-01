# RCC · How far can verification follow a changing system?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 보고서](packages/RCC-Hidden-Version/REPORT.ko.md) · [English paper](packages/RCC-Hidden-Version/README.md) · [Scope and limits](packages/RCC-Hidden-Version/SCOPE.md) · [ZIP](archives/RCC-Hidden-Version.zip?raw=true)

One reading is enough **if the reader knows which version is active**. In one 21-state replacement schedule, a reader without that identity needs exactly **110** single-sample blocks in the worst case. In another example, even an infinite log cannot resolve the choice.

This study continues [Split Effect](../rcc-split-effect/README.md). It keeps the original outcome fixed and removes the reader's access to the active mode. It does not assume that a tool revealing the true version is available.

## Where to stop looking

- **One hidden mode per recovery window.** Test every ordered paid/lost pair under the same public label. [UniformWindow.universal](packages/RCC-Hidden-Version/proof/UniformWindow.lean) proves that the check is necessary and sufficient. The reader is executable.
- **New proposals between windows.** Check the candidate against itself and against the existing roster in both directions. [BlindFleet.extend and forever](packages/RCC-Hidden-Version/proof/BlindFleet.lean) preserve feasibility over arbitrary proposal sequences. The gate can refuse a change.
- **Switches inside an investigation.** Public block boundaries and the allowed sequences matter. [SegmentRule.law](packages/RCC-Hidden-Version/proof/SegmentRule.lean) distinguishes correlated and freely recombined profiles.
- **S-state schedule graph.** If all infinite walks are allowed, a fixed bit that can be determined from the entire infinite log can already be determined from the first S²+1 blocks. [ScopeCut.exact](packages/RCC-Hidden-Version/proof/ScopeCut.lean) gives the finite bound. The [two-cycle construction](packages/RCC-Hidden-Version/proof/LongCycle.lean) needs h(h+1) blocks on 2h+1 states. The quadratic product method has prior art; see the [comparison](packages/RCC-Hidden-Version/SCOPE.md).
- **Outside the graph.** Unbounded postponement under an eventual-reveal promise can destroy a common deadline. An uncontrolled output after the decision can defeat the physical bound. See [LimitLab](packages/RCC-Hidden-Version/proof/LimitLab.lean).

These are observation and control results for specified models. They do not establish physical coverage or certify unrestricted self-improvement.

## Reproduce

Extract into an empty directory. Inside RCC-Hidden-Version run `python3 -B verify.py` with Lean 4.19.0 and Python 3.12. Open `Sandbox.html` locally to vary the two cycles and inspect the first distinguishing observation.

**74 proof modules · 594 theorems/lemmas (65 additions) · 1,131 explicit declarations audited · 124 intended rejections · 35,954 comparison rows.**

[Proof index](packages/RCC-Hidden-Version/INDEX.md) · [Replication and limits of finite tests](packages/RCC-Hidden-Version/DATA.md) · [Extracted replay](recorded/RCC-Hidden-Version.replay.txt) · [ZIP digest](archives/RCC-Hidden-Version.zip.sha256) · [Catalog](CATALOG.json) · [Checksums](PUBLICATION.sha256)
