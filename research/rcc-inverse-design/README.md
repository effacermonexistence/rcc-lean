# Inverse design of reliable collective decisions

**RCC research · Ben Bae · Lua (AI collaborator) · Omar AGI**

[한국어 보고서](packages/RCC-Inverse-Design/REPORT.ko.md) · [English paper](packages/RCC-Inverse-Design/README.md) · [Prior-art reductions](packages/RCC-Inverse-Design/REDUCTIONS.md) · [Download ZIP](archives/RCC-Inverse-Design.zip?raw=true) · [SHA-256](archives/RCC-Inverse-Design.zip.sha256)

**Specify the decision first.** Which sensors must be installed, which should be read, and in what order, if some replies are wrong and others never arrive? Each installed sensor can be read only once.

## One sensor buys one fewer read

On a nine-cell ring, determine the direction of a stable train of waves despite **one possible fabricated record and two marked missing records**. The fixed phase relationship across reads is part of the model.

| Worst-case deadline | Minimum installed sites |
|---|---:|
| At most 5 reads | Impossible |
| 6 reads | **9** |
| 7 or more reads | **8** |

[Lean: necessary and sufficient for every pair of caps](packages/RCC-Inverse-Design/proof/Trade.lean#L71). A separate solver checked all 512 subsets. One read is a full circuit at one position, not one bit or a unit of physical time.

## What reduced, and what remains?

- The full non-repeating game reduces exactly to ordinary deterministic lookup on the admissible damaged sheets at **every** depth. [Formal reduction](packages/RCC-Inverse-Design/proof/Reduction.lean#L154)
- The repeatable-query constant and basic lower argument have clear prior art. The [updated audit](packages/RCC-Inverse-Design/REDUCTIONS.md) distinguishes a problem representation from an exact bound for that problem.
- The narrow priority candidates are tests on the original undamaged table: [exact one-read saving for positive lie budgets](packages/RCC-Inverse-Design/proof/ExactCost.lean#L69), [its distance-only form](packages/RCC-Inverse-Design/proof/Distances.lean#L47), and [the complete one-lie table under conditional injectivity](packages/RCC-Inverse-Design/proof/OneFault.lean#L145). Historical priority is unresolved.
- [General inverse design](packages/RCC-Inverse-Design/proof/InverseTree.lean#L142) supports overlapping acceptable actions and one installation shared across branches. A budget can be impossible even when every pair has a common action.

## Try a target

Download, extract and open **Lab.html** locally, or use the [CLI and input schema](packages/RCC-Inverse-Design/TOOL.md). Choose an example or edit its world list, actions, normal replies and budget. The tool returns the minimal support family, chooses a least-cost feasible set and lets you follow the observation policy.

[Inverse solver](packages/RCC-Inverse-Design/forge.py) · [Independent sheet checker](packages/RCC-Inverse-Design/audit_design.py) · [11 checked designs](packages/RCC-Inverse-Design/evidence/policies.json) · [Finite census](packages/RCC-Inverse-Design/evidence/inverse.json)

## Verification

[Rebuild](packages/RCC-Inverse-Design/VERIFY.md) · [Theorem index](packages/RCC-Inverse-Design/INDEX.md) · [Axiom audit](packages/RCC-Inverse-Design/evidence/axioms.log) · [macOS and Linux transcripts](recorded/RCC-Inverse-Design.replay.txt) · [Linux console](recorded/RCC-Inverse-Design.linux.log) · [Publication manifest](PUBLICATION.sha256)

Lean 4.19.0 · 61 proof modules · 114 new + 316 inherited theorem/lemma commands · 48 expected rejections. Linux replay is in a separate offline guest on the same physical host. The implementations are independently tested, not extracted certified code. This is a research branch, not a tagged release.
