# Reproduce the mutable-gate study

[Paper](README.md) · [한국어](REPORT.ko.md) · [Index](INDEX.md) · [Challenges](TESTS.md)

Start from the ZIP and adjacent SHA-256 file in the same clean directory. Put [Lean 4.19.0](lean-toolchain) and Python 3.12.16 on PATH. On Linux use sha256sum in place of shasum if preferred.

```sh
shasum -a 256 -c RCC-Mutable-Gate.zip.sha256
unzip -q RCC-Mutable-Gate.zip
cd RCC-Mutable-Gate
LEAN_NUM_THREADS=2 python3 -Bu verify.py
python3 -B design.py normal
python3 -B design.py veto-escape
```

No network, external libraries, device interfaces, API keys or Mathlib are needed for the checks once tools are installed. Do not place extra files in the extraction. [Verifier](verify.py) compares [the inventory](SHA256SUMS.txt) before and after replay, builds in a temporary directory, and requires byte-identical regenerated evidence. The optional maintainer flag `--record` creates a new evidence directory and is not the replay procedure. The ZIP checksum is external.

## What the verifier checks

- 88 Lean proof modules including 77 unchanged parent modules, [pinned by digest](ORIGINS.json). The parent index is normalized by marking every prior entry inherited. [Prior publication](https://github.com/effacermonexistence/rcc-lean/tree/66366c66545478c8b0421470ef40756bbdd4dcae/research/rcc-all-budgets).
- 583 theorem/lemma declarations, including 516 inherited and 67 added here. The source scanner and Lean audit cover 980 explicitly named declarations, not every compiler-generated auxiliary or projection. Warnings are errors. Inspect [new types](evidence/types.log), [dependencies](evidence/axioms.log), [index](evidence/index.json). No nonstandard axioms are accepted; the allowlist is propext, Classical.choice and Quot.sound. The final imported module and separately concatenated sources under `--trust=0` must agree on dependencies.
- [70 false statements](Reject.lean), 60 inherited and 10 new. Require all to be rejected by kernel decision at their intended lines with no other errors. Inspect [diagnostics](evidence/negative.log). No pass is awarded for a missing import or a parse error.
- [Build log](build.log), [Linux component fingerprints](guest-inputs.json). The enclosing publication records replays from the frozen ZIP under macOS ARM64 and an offline Linux ARM64 VM on the same physical machine. Those are separate builds, not independent hardware measurements or third-party review.

## New numerical checks

[Code](audit_mutation.py) · [raw numerical results](evidence/mutation.json) · [plans](evidence/design.json)

| Exercise | Comparison |
|---|---|
| Two-state menus | 256 transition systems × 4 resource sets × 2 starts. Minimal resource unions by backward recursion versus enumeration of stationary implementations and concrete reachability. A dead successor set loses. |
| Two effect paths | 1,593 pairs of masks and fault budgets on 0 through 4 domains, budget 0 through domain count. Compare every allowed loss mask with the minimum timely cardinality. Masks represent timely domains, not a measured device. |
| Frozen-channel reductions | 768 seeded H tables, 2,688 threshold comparisons. The new solver sorts rows for each chosen column set and explicitly allocates neutralization slots at zero slack. Compare with the previous arithmetic test. These are not 2,688 fresh minimax searches. |
| Terminal-read model | 11 values n=0…10 × 2 read regimes × 3 objectives (verdict, selector, joint). Exhaustive minimax on finite beliefs, not formula-based pruning. |
| Moving two-state designs | 9 synthetic plants × 128 installations. Witnesses for viable starts are replayed forward on individual worlds, including both human inputs. Wrong decoder and hidden unannounced switch tested separately. [Modes](TESTS.md). |

The full prior Python and Lean grid checks also run. Keep these counts separate: they are not independent experimental samples of an AI system. The Lean kernel checks theorem statements. It does not verify the Python solvers or browser JavaScript.

## Optional offline viewer

Unzip and open [Lab.html](Lab.html) next to [fixtures.js](fixtures.js). The viewer renders saved outputs. [UI test](check-viewer.cjs) compares its data to the two evidence JSON files and checks all modes, probe sizes and layout at widths 375 and 1090. Run `node check-viewer.cjs` separately with Playwright available and Chromium installed (CHROME can specify an executable). [Recorded UI check](viewer.log). The browser is not needed for theorem verification.
