# Replay protocol

[Paper](README.md) · [Claims ledger](REDUCTIONS.md) · [한국어](REPORT.ko.md) · [Interactive + CLI](TOOL.md)

Use Lean 4.19.0 with Std and Python 3.12.16. From a directory containing the archive and companion checksum:

```sh
shasum -a 256 -c RCC-Inverse-Design.zip.sha256
unzip -q RCC-Inverse-Design.zip
cd RCC-Inverse-Design
lean --version
python3 --version
LEAN_NUM_THREADS=2 python3 -Bu verify.py
```

Linux: use `sha256sum -c` if needed. Put the tools on PATH or have the [pinned Lean toolchain](lean-toolchain) available via elan before offline replay. Do not write into the extracted package. The maintainer-only mode `--record` cannot overwrite archived evidence. Reproduction without that flag checks the [payload inventory](SHA256SUMS.txt) before and after, compiles in a new temporary directory, regenerates evidence and compares it byte for byte. The ZIP hash is external by design.

## Formal scope

- [Parent](https://github.com/effacermonexistence/rcc-lean/tree/fe268c4103477447d944567f0212ed66f4866779/research/rcc-observer-design/packages/RCC-Observer-NoRepeat) · [origin hashes](ORIGINS.json). The 42 parent proof modules are byte-identical. The 316-statement parent includes the former 307. The separate five-statement twins study is **not** counted or imported. Its fixtures are tested via new unrolled queries.
- [Verifier](verify.py) builds 61 proof modules with warnings as errors, queries 706 explicit declarations and compares dependency output from imported modules against a combined source compilation at `--trust=0`. Only propext, Classical.choice and Quot.sound are allowed. The indexer is specific to this source style; it is not a census of Lean-generated internal declarations. [Statement index](INDEX.md) · [declaration data](evidence/index.json) · [new types](evidence/types.log) · [axioms](evidence/axioms.log). Of 114 additions, 5 have no axiom dependencies.
- [Negative controls](Reject.lean) require [48 failures](evidence/negative.log) at the specified lines for the intended reason: kernel evaluation refutes the concrete statement. The ten new cases cover the length and residue counts on nine cells, a central disagreement and three-way counts, a marked hole and its zero substitution charge. A syntax error cannot satisfy this check.
- [Build](build.log) is the initial record pass. The macOS and Linux transcripts are external so the Linux transcript can include the whole ZIP digest. The two ARM64 environments use separate extractions on one host, not independent people or independent hardware. [Guest component fingerprints](guest-inputs.json). Proof checking does not certify the novelty of a statement, performance of a physical system, or correctness of unverified software.

## Separately implemented checks

[New census](census.py) · [results](evidence/inverse.json). With three or four labeled worlds and an inventory of set partitions, a reply identifies one cell, marks an erasure, or matches nothing. The direct recursion minimizes over remaining tests and maximizes over replies. It uses neither the formulas nor the inverse-support code to set its answers. It computes exact depth by backward induction, with pruning only when a candidate cannot improve the best already found. A repeated partition means a **distinct** physical coordinate. Test order and renamings of a column's symbols are normalized.

| Worlds / labels | Test types | Inventory sizes | (b,h) | Games |
|---|---:|---|---|---:|
| 4 / 2+2 | all 15 partitions | 1–6 | (0,0),(0,1),(1,0),(1,1),(1,2),(2,0) | 325,578 |
| 3 / 1+2 | 4 without a mixed triple | 1–8 | (2,0),(2,1),(2,2),(3,0) | 1,976 |
| 4 / 2+2 | 10 without a mixed triple | 1–7 | (2,1) | 19,447 |

347,001 bounded games; 140,284 feasible. The static criterion is checked on all, the mixed-triple upper bound on feasible ones, and specialized formulas **only** under their stated hypotheses. The penultimate deadline was tested on 13,100 eligible cases. In 489 of those, replacing the disjunction by just E>h would give a false positive. The exact condition had zero disagreements. These are enumerated games, not a sample of deployed agents. Negative examples of a weaker rule are retained.

The nine-cell table uses [adversary.py](adversary.py) on responses derived from [local-rule evolution](check.py) and all 512 subsets. Searching depths through seven suffices because of the independent distance check and the proved universal upper bound for this family. The 15,020 earlier rows, 1,992 earlier games and other parent checks are retained for regression, not additional discoveries.

[Policy audit](evidence/policies.json): the support solver and a separate deterministic damaged-sheet expansion are compared on all 11 examples, 273 subset checks and 802 complete sheets across fixtures. The checker validates the antichain and cheapest selection; where a policy exists it follows every admissible full sheet and verifies the hardware, no-repeat rule, depth and action. An intentionally corrupted leaf must be rejected. Exact formal semantics and implementation testing are separate.

Optional browser replay: install Node, Playwright and Chromium separately, then `CHROME=/path/to/chromium node check-viewer.cjs`. The viewer uses an independently coded forward recursion. [Viewer log](viewer.log) covers widths 375 and 1090, every fixture and 286 feasible terminal paths at each width. The browser is offline. Browser repeats are not new experimental instances.

Credit: Ben Bae (research direction) · Lua (AI collaborator: derivation, formalization, testing, writing) · Omar AGI (project). [Reuse terms](notices/REUSE.md): code MIT; original research text and illustrations CC BY 4.0. Retained citation materials refer to prior work, not a new tagged release.
