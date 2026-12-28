# Reproduction contract · 1.2.0

**Goal.** Audit semantic correspondence; do not maximize the number of accepted claims.

**Source of truth.** Locally checked v27.1 Part 1C, subsequent author definitions, git tag v1.0.0. v1.1.0 is the release parent, not the original proof target.

**Target.** `research/rcc-semantic-fidelity-v1.2.0` and public release `v1.2.0`.

**Allowed changes.** Add a separate fidelity package and its receipts; update wrapper, paper, public navigation and citation pointers.

**Excluded.** No changes to any old Lean module, license, model capture, historical release, private systems or production service. No raw private source, personal data, tokens or private prompts.

**Issue.** Outcome-error witnesses were being read as if they tested the author's structural category directly.

**Expected result.** Typed event, explicit assumptions, quantified statements, both positive and negative results, independently runnable formal layer.

**Validation.** Frozen tag recompile and checksum comparison; 77 prior declarations plus the new modules; clean joint import, allowlist and dependency checks; paired controls; historical enumerations and offline re-scoring only.

**Stop rule.** No release on source drift, unaccounted declarations, unexpected proof dependencies, false negative-control acceptance or failed clean checks. Preserve unresolved semantic mappings as such.

**Receipts.** [Run](evidence/verification.txt), [historical replay](evidence/v1.0.0-replay.txt), [controls](evidence/negative-controls.json), [root manifest](../SHA256SUMS.txt), [CI](https://github.com/effacermonexistence/rcc-lean/actions/workflows/verify.yml).

**Proof mode.** Formal artifact audit with deterministic verification, not a new live benchmark. Gold/scorer visibility before a new answer lock: not applicable; no new answers generated. Historical pilot data are public and replayed, never treated as fresh evidence.

**Fallback.** Preserve both earlier versions and their verified scopes.

**Adoption.** Conditional proofs support only their stated domains; failed conjectures, counterexamples and unformalized meanings remain visible.

**Public claim.** Machine-checked model results and countermodels. No blanket claim of proof or refutation of RCC, no priority or deployment guarantee.
