# What is actually checked?

[Build](../REPRODUCE.md) · [Complete index](INDEX.md) · [Per-declaration types](../prior-art/classification.json) · [Output](evidence/verification.txt)

Start in a fresh copy with Lean 4.19.0 and Python 3.9 or newer. Verify the root SHA256SUMS.txt (on macOS use `shasum -a 256 -c SHA256SUMS.txt`). Run `python3 -B verify.py --export-audit ../new-audit-directory`. The output folder must not exist. The harness builds in an empty temporary directory; no Mathlib or downloaded project-specific compiled proof is used. Under a release, the joint checks still run if you omit the export flag.

* [v1.3.0 census](evidence/v130-inventory.json), [rebuild](evidence/v130-replay.txt) and [original dependencies](../boundary/evidence/kernel.json). [v1.3.1 parent rebuild](evidence/v131-replay.txt). Historical artifacts are preserved in their original tags.
* [Module imports](evidence/imports.json) and [kernel dependencies](evidence/graph.json). Keys are constants, arrows point to dependencies. Includes direct in-project uses (types and bodies), recursively includes auxiliaries in the source/proof closure. Library implementation nodes are not expanded here. [Axioms](evidence/axioms.json) are transitive. The full reader output including unused compiler artifacts is exported as final-kernel.json. Definitions are N0, not additional discoveries. Inductive types and constructors can refer to each other; no theorem may reach itself. The pinned kernel is the trust boundary.
* 443 distinct public theorem declarations, 109 without axiom dependencies, others limited to propext, Quot.sound and Classical.choice. No custom axioms, placeholders, native decisions or proof import cycles. Besides earlier guards, the new pass requires every new source theorem to have a public location and an axiom report. Independently re-import all 62 modules and compare types, dependency graph, source digests and axiom records.
* The [reader](../boundary/inspect.txt) runs outside all proof sources. For Cells and Reduction the only old theorem-kind constant allowed is the compiler-generated definitional equation RCC.REVAS.deliver.eq_1. No old result on retention or batteries may occur. In other new proofs only the elementary injection bound RCC.Battery.injectionSize and its generated subproofs are additionally allowed. The reduction is independent of prior conclusions, not a claim to independent authorship.
* 62 rejection checks across all stages: one historical false inequality and 4 + 33 + 12 + 12 paired checks. Compiler rejection alone is not a disproof. The new pass verifies the positive term first, then checks that the typed witness fails against the opposite statement. See [new controls](controls.json) and [errors](evidence/controls.json).
* [Finite replay](../experiments/verify14.py) uses a standard-library exact solver; it does not invoke Lean or rely on the conclusions as pruning rules. Selected theoretical formulas are compared **after** solution. The exported witness tests use a different representation. Deterministic runs inspect synthetic objects only. The older model pilot is offline replay.

## Status by result

| Claim | Evidence |
|---|---|
| Gate criterion, loss interval, Boolean consistency, endpoint criterion, arbitrary-H reduction, exact-cell criterion | Lean: Cells, Reduction |
| Batch assignment, quotient, all-pass lower path | Lean: Families. Hypergraph corollaries, dynamic and expected-cost readings by hand |
| Unlimited and binary saturated costs, d=0 | Lean: RCCRounds, Binary, Cells. Small exceptions and intermediate k by hand and finite checks |
| Anchored antichain and numerical Sperner bound | Lean: Antichains, including Pascal recursion, chain labels and injection |
| Random binary upper bound, growing d and k | Lean: Trials finite counting lemma. Model substitution, external lower bounds, rates and conditional expectation by hand |
| 19–30, numerical witnesses, small minima | Combinatorial derivations plus executable checks; no exact 1,000-word optimum |
| S1, S3 and S5 | Lean: Certification, QueryCost, Service. Graph, entropy, distributional, randomized and capacity interpretations as specified in the paper |
| S4, S6, S7 | Lean: integer threshold implication, binary slot allocation iff, general band path criterion, finite obstruction. Real limits, encoding maps, infinite compactness, asymptotic estimates and historical comparisons by hand |
| AI applications and originality | Proposed tests, not empirical or priority findings |

The [RSI paper](../paper/rsi.pdf) and [RCC paper](../paper/rcc.pdf) separate operational premises from formal implications. Rebuilding code does not automatically establish these bridges.
