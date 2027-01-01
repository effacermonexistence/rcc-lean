# Reproduce the nine-model audit

[Paper](README.md) · [한국어](REPORT.ko.md) · [Lean index](INDEX.md) · [Limitations](SCOPE.md)

Verify the ZIP's SHA-256 against the sibling digest. Unpack into an empty directory. From RCC-Nine-Repairs use Lean 4.19.0 with its standard library and Python 3.12.16:

```sh
uname -sm
lean --version
python3 --version
LEAN_NUM_THREADS=2 python3 -Bu verify.py
```

Keep extra files out of this directory. No model API, credentials, network or Mathlib is needed for replay. Do not use the authoring flag `--record`: it refuses to overwrite existing evidence. The verifier rebuilds in a fresh temporary directory. A byte difference in a compiler log, even a formatting change, fails replay. The same archive is checked on a macOS ARM64 host and Linux ARM64 guest, not on independent hardware. The guest uses the same [input digests](guest-inputs.json) as the previous offline guest. Linux console output is outside the archive, so the transcript can name the digest of the entire archive.

## Source reading

Each of the nine primary English bodies plus the [Theory index](https://www.effacermonexistence.com/talek-1) was independently fetched over HTTPS in this task. [SOURCES.json](SOURCES.json) contains original and new raw digests plus the shared normalized digest. All ten normalized bodies matched. Original comparison source: [Theory Atlas page map](https://github.com/effacermonexistence/rcc-lean/blob/3944432a6a984530d07928f164a381c1be5abfe6/research/rcc-theory-atlas/packages/RCC-Theory-Atlas/SOURCES.md). The earlier 15 auxiliary essays were not counted again as nine new texts. To compare a later reading use the first main element, drop script/style/noscript/svg, join whitespace within each remaining text node, omit blanks, and prepend one-based three-digit numbers, a space and append LF to each node. Compare UTF-8 SHA-256. Mutable HTML hashes can change without a body-text change. No full website mirror is published.

## Evidence

- [ORIGINS.json](ORIGINS.json) pins the repository parent and earlier Lean modules. The four reused modules are byte-identical to the prior Atlas. Inherited named declarations are compared to a normalized index digest, including declaration names, files, lines, kinds and axiom dependencies. [Initial log](build.log) · [New statements](evidence/types.log) · [Axiom log](evidence/axioms.log) · [Index](evidence/index.json).
- [verify.py](verify.py) verifies the inventory before and after, compiles all modules with warnings fatal, repeats the combined proof under `--trust=0` and compares modular and combined axiom reports. Only propext, Classical.choice and Quot.sound are permitted. Of the added 124 statements, 17 report no axioms. There are 349 explicitly indexed declarations including 208 theorem statements. Counts exclude compiler-generated auxiliaries and tests. Noncomputable choices in the proofs are not fast decoders. The classical principle of selection is not a sensor.
- [Reject.lean](Reject.lean) must fail with a decision proving each of 21 false cases false, no other errors. [Negative log](evidence/negative.log). These deliberately false propositions are distinct from true theorems that construct counterexamples.
- [Grid.lean](Grid.lean) generates keyed CSV files; [check.py](check.py) independently checks every key and result. [Finite report](evidence/finite.json). This tests implementations, not the validity of the scientific premises.
- Open [Lab.html](Lab.html) locally after extraction. Optional offline browser check with Node, Playwright and a Chromium executable: `CHROME=/path/to/chromium node check-viewer.cjs`. The display is checked against the 2,916 ordered cases at widths 375 and 1090. [Browser receipt](viewer.log).

## Finite domains

| Records | Keys and checks |
|---|---|
| [128 single windows](evidence/windows.csv) | P=1…8, e,s=0…3; minimum common length. Python enumerates all distinct periodic continuations, calculates the position of the required mismatch for every different pair, and maximizes. |
| [2,916 ordered regime pairs](evidence/regimes.csv) | Two triples, P=1…6, e,s=0…2. The last column is the full two-regime requirement, not just the off-diagonal term. The Python comparator reuses explicit distance scans, not the length formula. |
| [1,280 channels](evidence/channels.csv) | Power 0…3, p,q=1…4, n=1…5, phase index 0…3. Raw scaled sample, recovered numerator, outer and middle products and modulated example. Python uses rationals and rounds sine only at exact quarter turns. |
| [2,048 states](evidence/state.csv) | 256 masks × 8 ticks. Diagonal complement and prediction; two nonlinear updates; renewal clock; local alignment and a rhythm. |
| [4,096 grids](evidence/density.csv) | Six counts in 0…3, least significant digit first. Total, coarse and fine integrated squares, refinement loss, delayed cohort numerator, absolute spatial differences with zero endpoints. |

For the distance scans, 640 positions suffice: all periods are at most 8, any pair has a common period at most 64, and the scan needs at most ten disagreements. Separately, all feasible received tapes for the P=5 clean and P=1 one-error example are generated directly at every length 1…15, grouping by record and counting different *streams*, not regime names. The counts above do not include the illustrative tape checks or browser repeats.

## Challenge protocol

A common-decoder refutation must exhibit distinct streams sharing one record beyond the bound or a uniformly correct decoder below it. Preserve the time origin, marked erasures, fixed budgets and lack of a branch label. A claim of behavioral recovery must also address equal observed signatures with distinct future responses. An unrestricted time-varying carrier is not the constant-parameter contrast experiment. Do not use measured count alone as a phase observation. All transcendental, physical and psychological interpretations are separate from the checked arithmetic unless explicitly specified.

Credit: Ben Bae (research direction), Lua (AI collaborator: formalization, testing and drafting), Omar AGI (project). [Historical notices](notices/REUSE.md) and upstream citation files are retained as historical material, not as the citation of this study.
