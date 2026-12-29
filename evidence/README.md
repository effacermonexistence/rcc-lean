# Evidence and provenance

**Current build:** [v1.3.1 scope pass](../scope/evidence/verification.txt) · [all declarations](../scope/theorems.json) · [witness register](../scope/countermodels.json). Older receipts below retain their own historical coverage.

This directory connects the versioned research note to the source packages. The [v1.1.0 transcript](joint-verification.txt) is the output of the root verifier. GitHub Actions provides a separate Linux run on the uploaded revision. Ben Bae (OmarAGI) is the credited human author. Lua is credited separately as an AI collaborator. [Roles and reuse terms](../REUSE.md). No peer review or external endorsement is implied.

## v1.3.0

The [integrated build](../boundary/evidence/verification.txt) checks all 331 declarations in one import. See the [lineage manifest](../boundary/SOURCES.json), [source map](../boundary/theorems.json), [axiom report](../boundary/evidence/axioms.json) and [environment record](../boundary/evidence/kernel.json). The earlier receipts below keep their own original coverage.

## v1.2.0

The new [joint log](../fidelity/evidence/verification.txt) and [dependency audit](../fidelity/DEPENDENCIES.md) are separate from this directory’s retained historical outputs. The existing records were not rewritten.

## v1.1.0

All Lean sources are unchanged relative to v1.0.0. The joint checker now also scores the [frozen empirical pilot](../experiments/route-memory/README.md) without inference. [Historical joint receipt](https://github.com/effacermonexistence/rcc-lean/blob/v1.0.0/evidence/joint-verification.txt). The two expanded source directories remain aligned with their original archives below.

## Archive ledger

| Stage | Archive SHA-256 | Location |
|---|---|---|
| First proof package | `7a67ccfc2a4f4220a491be71cff777c9d4ad0eb469bfce48db69bb4d813793a2` | [ZIP in the audit](../audit/original/RCC-Lean-4.19.0.zip) |
| Assumption audit | `610fad90cf4c1fef346c0404052cb3e1aa4275315a76678be1040c119ad20233` | [Original ZIP](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.0.0/RCC-Lean-Assumption-Audit.zip) · [unpacked](../audit/) |
| Contribution study | `2d7d855614340daea7198aa67172293ad3ccf97fc22161ee4545dd613b06c45d` | [Original ZIP](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.0.0/RCC-Contribution-Study.zip) · [unpacked](../study/) |

The first archive is contained in the audit. Both expanded directories are copied from their frozen packages; their names at the repository root differ from the top-level names in the two ZIPs. Identical copies of RCCAdoption, RCCChannels and RCCFutureEvidence are compiled only once by the joint checker. The [theorem map](../THEOREMS.md) distinguishes declarations from file counts.

The historical records in the two packages are preserved. Mathematical challenges can target the operational statements without access to private material. A separate claim of full fidelity to an unpublished policy would require access to that policy. No such certification is made.

## Reading the result

- A successful build means the checked propositions follow in the pinned Lean environment, with the axiom lists printed in the transcript.
- The explicit bad theorem tests rejection, not the absence of all possible mistakes in a formalization.
- Two finite enumeration programs and the editable JSON checker exercise models independently of Lean. They are not independent peer reviews.
- SHA-256 is used for byte comparison. The release checksum file lists the distributed assets; the root manifest covers the checked-in contents apart from the manifest itself.
- The source archives, first verification times, release commit and any subsequent CI times are different events.
