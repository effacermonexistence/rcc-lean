# Assumptions, deductions and verification

[Source receipt](evidence/source.json) · [Statement inventory](evidence/declarations.json) · [Classifications](evidence/classification.json) · [Imports](evidence/imports.json) · [Compiler dependency inventory](evidence/kernel.json) · [Manuscript map](paper-map.json) · [Controls](evidence/negative-controls.json)

## Semantic dependency graph

```mermaid
flowchart TD
    H[One feature hidden at a fixed view] --> N[No left inverse for the full state]
    H --> Q{All Boolean questions at that view?}
    Q -->|yes| C[Answer conflict on some question]
    Q -->|no| D[Check the admitted tasks and terminal protocols]
    D -->|opposite requirements, identical transcript| C
    D -->|class-constant answers| E[An exact local function exists]
    C --> M{Must commit here?}
    M -->|yes| W[At least one incorrect committed twin]
    M -->|no| U[Holding may be sound with no coverage]
    W -->|binary exact target| I[Opposite twin is a witness]
    I -->|author inclusion, definitional| O[Operational Collapse on that member]
    O -->|all policies have such a witness| B[I2 equivalent to I1]
    O -->|requires extra detector coverage| T[Tagged witness]
    W -->|same controller correct on refined pair| K[But-for contrast under evidence intervention]
    F[Recurring forks within a nonempty closed core] --> R[One recurrent run per policy: I4]
    R --> L[Arbitrarily late failures: I3]
    L --> B
    A[Admissible stochastic run law and divergent conditional risk] --> S[Almost sure recurrence: I6]
    S --> R
```

The I6 probability arrow for general measures is an external analytical result, not compiled here. No arrow leads from a specific mismatch to a population rate. No arrow asserts that non-injectivity is itself a failure or that A1 supplies a causal intervention. The process-loss branch also permits correct final answers; it is separate from the wrong-twin path in this diagram.

## How to read the records

- The original written source is v27.1, not a reconstruction based on a prior answer. The locally supplied clarification is subsequent and interpretive. Line ranges and fingerprints identify the private reference. No raw prompt was uploaded. The tagging and scope assessment can be challenged; Lean certifies no historical intent.
- The original ledger enumerates **explicit source declarations**, including private proof helpers, definitions and structures. Repeated byte-identical modules have multiple locations. Compiler-generated declarations (constructors, eliminators, projections, equations and implementation artifacts) are not new conceptual claims. Their environment-level entries and dependency edges are listed separately. A definition's counterexample status is not itself a disproof.
- The source hashes in the ledger compare against the historic tag's [manifest](baseline/v1.0.0-SHA256SUMS.txt). The v1.0.0 [original](baseline/v1.0.0-joint.txt) and [recompiled](evidence/v1.0.0-replay.txt) verifier stdout were byte-identical in this Mac run. The [v1.1.0 output](baseline/v1.1.0-joint.txt) additionally contains the later offline model replay.
- The new code is under [lean](lean/). None of these modules imports a proof of the claim under test. Module imports are checked against a forward build order. Stock Lean is used for the independent **post-build environment reader** only; no external proof package or custom axiom was added. The theorem checker examines declarations in the imported environment, not just a source regex. The automated paper map checks section and theorem identity, not semantic equivalence. The arguments and countermodel tables are the human-readable correspondence review.
- The only proof dependencies allowed are the original standard axioms `propext`, `Classical.choice` and `Quot.sound`, or a subset. The first all-environment audit flagged compiler-generated intermediate artifacts. They are not hidden: the graph records post-compilation names, kind, intra-project references, transitive axiom lists, source/theorem reachability, and any unresolved *compiler-only* references. Lean's compiler emits intermediate names for lambda lifting and proof erasure. A synthetic intermediate is never allowed as an extra logical premise. Discovery of any unapproved dependency reachable from **any source declaration or theorem**, or a missing edge in that closure, is fatal. Inspect [Lean's versioned compiler sources](https://github.com/leanprover/lean4/tree/v4.19.0/src/Lean/Compiler) and [axiom collector](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectAxioms.lean).
- The arithmetic negative control remains. Four additional paired controls compile a witness, then offer the same term at the negated type and require a type rejection; these test the rejection path, not novelty or empirical validity. Substantive negative conclusions use actual Lean countermodels, not failure to compile.
- The primary receipt contains every public theorem's axiom list. The environment export may include generated names that vary across platforms. Recreate it with `python3 verify.py --export-audit /path/to/new-directory`; the target must not exist. No production changes, new model generation or score selection are part of this verification.

## Research boundary

The audit borrows the discipline of external feedback: a second reading alone is not a verifier. See [Huang et al.](https://arxiv.org/abs/2310.01798). This is methodological context, not proof of the RCC proposition. Independent reproduction of the compiler check does not amount to an independent review of the private theory. The appropriate next tests are new histories, explicit interventions, and alternative faithful detector definitions.
