# RCC · Independent cross-verification

Private review, not a release. Research context: Ben Bae · Lua (AI collaborator) · Omar AGI.

**[한국어 판정서 A–J](REPORT.ko.md) · [English paper](Paper.pdf) · [Paper source](Paper.tex) · [Priority grades](ORIGINALITY.md) · [Reproduce](REPRODUCE.md)**

| Target | Evidence |
|---|---|
| Pinned inputs | [GPT archive](original/RCC-Selector-Lean.zip) · [Korean original](original/RCC-Independent-Audit.ko.md) · [SHA-256](evidence/frozen.txt) · [RCC v1.8](reference/rcc-lean-1.8.0.zip) · [earlier private audit](reference/earlier/README.md) |
| Original 4.19 reproduction | [Untouched Selector.lean](original/Selector.lean) · [verifier log](evidence/verifiedB.log) · [all named declarations](evidence/lean419/theorems.json) |
| Comparison at the same initial alphabet | [Separation.lean](lean/Separation.lean) · [kernel report](evidence/lean419/Separation.log) · [negative controls](evidence/lean419/counter.log) |
| Weighted converse | [Arithmetic and counterexamples](A-ATTACK.md) · [local charges](lean/RunBound.lean) · [real inequality](lean/Weighted.lean) |
| Direct address | [Algebra and costs](B-ADDRESS.md) · [rank and packet bridge](lean/Bridge.lean) · [finite data](lean/FiniteTables.lean) · [real reserve](lean/Reserve.lean) |
| Main 4.37.1 declarations | [EndToEnd.lean](lean/EndToEnd.lean) · [statements](evidence/lean437/EndToEnd.log) · [successful build](evidence/lean437/build.txt) |
| Computability and resource limits | [Literature and counterexamples](B-PRIOR.md) · [memory and lookahead](RESOURCES.md) · [stretch proof](lean/Stretch.lean) |
| Full index and physical checks | [Toolchain-specific JSON](evidence/INDEX.json) · [finite checks](evidence/literal.json) · [additional computations](evidence/extensions.txt) · [file checksums](SHA256SUMS.txt) |

The historical material inside reference/earlier retains its own dated verification scope. For this cross-check use the new receipts directly under evidence. No public change was made.
