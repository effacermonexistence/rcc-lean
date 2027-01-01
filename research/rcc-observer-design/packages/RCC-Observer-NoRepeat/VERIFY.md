# Verify the no-repeat extension

With [Lean 4.19.0](lean-toolchain) and Python 3.12.16 on PATH, use a fresh directory and the ZIP with the matching digest:

```sh
shasum -a 256 -c RCC-Observer-NoRepeat.zip.sha256
unzip -q RCC-Observer-NoRepeat.zip
cd RCC-Observer-NoRepeat
LEAN_NUM_THREADS=2 python3 -Bu verify.py
```

Linux: use `sha256sum -c` as appropriate. No Mathlib, network, account or existing checkout needed once the tools are installed. The verifier checks the [inventory](SHA256SUMS.txt) before and after, compiles all 42 modules and a concatenation with `--trust=0`, compares the axiom outputs, checks parent fingerprints, requires 38 specified false kernel checks to fail for their intended reason, and regenerates the eleven evidence files byte for byte. The internal `--record` flag is not for replay. Build products use a fresh temporary directory. Do not put extra files in the package.

[Origins](ORIGINS.json) · [All explicit declarations](evidence/index.json) · [Added types](evidence/types.log) · [Axioms](evidence/axioms.log) · [Negative controls](evidence/negative.log) · [Build](build.log)

Forty proof files (307 statements) are byte-identical to the [design parent](https://github.com/effacermonexistence/rcc-lean/tree/4412220623395f123de04a8f6a8f8bce23d858f5/research/rcc-observer-design/packages/RCC-Observer-Design). The same checks and two independent Python implementations are retained. Their counts are not new trials of the addendum. The three new negative tests reject the wrong six-coordinate order, a proposed discrepancy on a matched opposite pair and an incorrect phase alias. For the inherited grids and oracle scope see [parent verification guide](https://github.com/effacermonexistence/rcc-lean/blob/4412220623395f123de04a8f6a8f8bce23d858f5/research/rcc-observer-design/packages/RCC-Observer-Design/VERIFY.md). The viewer and distance twins are separate artifacts, not dependencies here.

The 536 explicit source declarations are audited under the same source convention as the parent. Only Classical.choice, propext and Quot.sound are admitted by the audit. The 9 new statements are not axiom-free. Two kernel/platform replays on one physical machine do not establish independent authorship, priority, or physical validity. Code MIT and original text CC BY 4.0 per [project notices](notices/REUSE.md).
