# Replay the all-budget study

[Paper](README.md) · [한국어](REPORT.ko.md) · [Scope](REDUCTIONS.md) · [Lab and reader](TOOL.md)

Use a new directory containing the ZIP and its checksum. Use Lean 4.19.0 and Python 3.12.16 on PATH; an existing elan cache for [the pin](lean-toolchain) suffices.

```sh
shasum -a 256 -c RCC-All-Budgets.zip.sha256
unzip -q RCC-All-Budgets.zip
cd RCC-All-Budgets
LEAN_NUM_THREADS=2 python3 -Bu verify.py
python3 -B witness.py --check
```

On Linux substitute `sha256sum -c` if needed. No Mathlib, external model, network or credentials are required after installation. Avoid writing any files inside the extraction. The maintainer flag `--record` is not for replay; it refuses existing evidence. [verify.py](verify.py) checks the [inventory](SHA256SUMS.txt) before and after, works in a new temporary directory and compares the regenerated evidence byte for byte. The ZIP digest is deliberately external.

## Formal checks

- 77 modules. [Origins](ORIGINS.json) pins all 61 unchanged parent proof files and the normalized inherited declaration index. [Prior revision](https://github.com/effacermonexistence/rcc-lean/tree/50daaa504c4886213258b4baf5a3afcf666e6df9/research/rcc-inverse-design/packages/RCC-Inverse-Design). The release chain is not repeatedly summed.
- 516 theorem/lemma commands: 430 inherited and 86 added. [Index](INDEX.md) · [types](evidence/types.log) · [machine-readable data](evidence/index.json). Direct source-style declaration audit includes 833 names, not all Lean-generated projections or auxiliaries. One new statement has no reported axiom dependencies. Others may use the standard propext, Classical.choice or Quot.sound. No unverified custom axiom is allowed. Inspect the [audit](evidence/axioms.log). Separate compilation with warnings as errors and a combined `--trust=0` replay must agree.
- 60 [negative controls](Reject.lean) including 12 additions covering rounding, erasure accounting, 27-cell occupancy, hidden versions and opposite dispositions. Each must fail at the intended source line because kernel reduction shows the proposition false. [Actual diagnostics](evidence/negative.log). A generic failure is not counted.
- [Original record log](build.log). ZIP-based logs outside the archive record macOS and Linux ARM64 from separate extractions. Linux is an offline guest on the same Mac, not independent hardware or a second lab. [Guest component digests](guest-inputs.json). Compilation proves the formal statements, not the Python or HTML implementation or the historical novelty of a proof.

## New independent game comparisons

[Reference recursion and grids](verify_cost.py) · [numerical report](evidence/cost.json). The minimax oracle works from remaining per-world lie allowances, unused tests and the remaining number of erasures. It minimizes over tests and maximizes over ordinary replies, an out-of-image symbol and an available erasure. It stops at a uniform label or an exhausted menu. It does not use the cut formulas for solving or pruning. The sentinel 99 is safe only for these short finite cases. Columns with the same partition have separate coordinates; their order and independent symbol relabelings are quotiented for counting inventories.

| Worlds / split | Allowed column partitions | Inventory sizes | (b,h) | Cases |
|---|---:|---:|---|---:|
| 3 / 1+2 | 4 | 1…10 | (0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0) | 7,000 |
| 4 / 2+2 | 10 | 1…7 | (0,1),(1,0),(2,0),(2,1) | 77,788 |
| 4 / 2+2 | 10 | 1…8 | (3,0),(3,1) | 87,514 |
| 4 / 1+3 | 11 | 1…7 | (1,1),(2,0),(3,0) | 95,469 |

267,771 comparisons, 83,309 feasible. The histogram implementation also runs on 29,574 applicable cases. The rectangle alone forces the surcharge on 1,132 cases. All formula comparisons are on H-admissible tables. [One explicit outside example](proof/LimitsAll.lean#L57) and a direct solver check guard against extrapolation. These bounded counts overlap conceptually with prior studies; they are not added to inherited cases.

[8,232 rows](evidence/fees.csv): k, mixed count, outside count, b, h, fee. Compare Lean's formula to direct scanning of the integer slack constraint. [90 rows](evidence/ring27.csv): b,h,optimal count, zero means infeasible. Check against all residue cuts for modulus three. This latter check is arithmetic, not exhaustive enumeration of the full pulse population. The separate six-world exercise uses an exact tree recursion. For h=1 and b=1,2,3 a memoized enumeration of first-permitted-policy transcripts yields 276, 4,686 and 57,480 terminal paths with worst depths 5, 8, 10. A symbol absent from a column's image is one reply class. These path counts do not count hidden worlds.

[Earlier experiments](https://github.com/effacermonexistence/rcc-lean/blob/50daaa504c4886213258b4baf5a3afcf666e6df9/research/rcc-inverse-design/packages/RCC-Inverse-Design/VERIFY.md) are repeated unchanged: 15,020 old grid rows, earlier decision games, 11 inverse-design fixtures and control examples. All existing parent evidence not dependent on a new module or the extended negative log can be compared directly.

Optional browser test: install Node and Playwright separately. Use `CHROME=/path/to/chromium node check-viewer.cjs`. [Viewer log](viewer.log) covers two widths, 90 budget cells, 20 valid worst transcripts and 138 query choices per width. The viewer does not run Lean or control real devices.

Ben Bae (research direction) · Lua (AI collaborator: derivations, formalization, testing, drafting) · Omar AGI (project). [Repository terms](notices/REUSE.md): code MIT, original research text CC BY 4.0. Prior citation materials are retained as historical references, not as a tagged release of this study.
