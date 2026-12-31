# Statement index · two-role interlock

40 new statements · 44-module closure · 386 theorems and lemmas in this closure only. [All explicit declarations](evidence/proof/index.json) · [Types](evidence/proof/types.log) · [Dependency report](evidence/proof/axioms.log) · [17 intentional rejections](evidence/proof/negative.log).

## OwnerLock

- [Link.enforcement](proof/OwnerLock.lean#L47) · propext
- [Link.accounting](proof/OwnerLock.lean#L58) · propext
- [Link.bounds](proof/OwnerLock.lean#L63) · propext
- [Link.counted](proof/OwnerLock.lean#L83) · propext
- [Link.forward](proof/OwnerLock.lean#L94) · propext, Classical.choice, Quot.sound
- [Link.noReplay](proof/OwnerLock.lean#L105) · propext, Classical.choice, Quot.sound
- [Link.irreversible](proof/OwnerLock.lean#L115) · propext
- [Link.fenced](proof/OwnerLock.lean#L132) · propext, Classical.choice, Quot.sound

## Partition

- [Link.onlyArm](proof/Partition.lean#L7) · propext
- [Link.physicalBound](proof/Partition.lean#L21) · propext, Quot.sound
- [Link.noRenew](proof/Partition.lean#L34) · propext, Quot.sound
- [Link.sharp](proof/Partition.lean#L48) · propext, Quot.sound
- [Link.unboundedRenew](proof/Partition.lean#L54) · propext, Quot.sound
- [Link.fork](proof/Partition.lean#L61) · no axioms
- [Link.rollback](proof/Partition.lean#L69) · no axioms
- [Link.unseen](proof/Partition.lean#L76) · no axioms
- [Link.localDecision](proof/Partition.lean#L82) · no axioms

## Handoff

- [HandoffTest.issueBound](proof/Handoff.lean#L11) · propext, Quot.sound
- [HandoffTest.delayed](proof/Handoff.lean#L15) · propext, Quot.sound
- [HandoffTest.feasible](proof/Handoff.lean#L29) · propext, Quot.sound
- [HandoffTest.generated](proof/Handoff.lean#L47) · propext, Quot.sound
- [HandoffTest.served](proof/Handoff.lean#L52) · propext, Quot.sound
- [HandoffTest.scopeBound](proof/Handoff.lean#L59) · propext, Quot.sound

## Transfer

- [Transfer.alphabet](proof/Transfer.lean#L21) · propext
- [Transfer.nowIndependent](proof/Transfer.lean#L24) · propext
- [Transfer.lifted](proof/Transfer.lean#L54) · no axioms
- [Transfer.sameEffects](proof/Transfer.lean#L60) · no axioms
- [Transfer.event](proof/Transfer.lean#L64) · propext
- [Transfer.bound](proof/Transfer.lean#L72) · propext
- [Transfer.allSteps](proof/Transfer.lean#L82) · propext, Classical.choice, Quot.sound
- [Transfer.additionalChannel](proof/Transfer.lean#L102) · propext

## Examples

- [Fixture.productive](proof/Examples.lean#L19) · propext, Classical.choice, Quot.sound
- [Fixture.differentStop](proof/Examples.lean#L29) · no axioms
- [Fixture.clockRollback](proof/Examples.lean#L35) · no axioms

## Adequacy

- [Adequacy.exact](proof/Adequacy.lean#L20) · propext, Classical.choice, Quot.sound
- [Adequacy.safePoint](proof/Adequacy.lean#L39) · propext, Classical.choice, Quot.sound
- [Adequacy.particular](proof/Adequacy.lean#L51) · propext, Classical.choice, Quot.sound
- [Adequacy.livenessException](proof/Adequacy.lean#L63) · propext
- [Adequacy.boundedException](proof/Adequacy.lean#L74) · propext
- [Adequacy.coversMachine](proof/Adequacy.lean#L87) · no axioms
