# Theorem index

**[v1.8.0 · 797 stock declarations](sustainable/INDEX.md)** · [24 additional analytic names](sustainable/evidence/analytic.json) · [Axiom reports](sustainable/evidence/axioms.json) · [Dependency graph](sustainable/evidence/graph.json) · [Proof ledger](sustainable/STATUS.md)

**[v1.7.0 · 634 stock declarations](endogenous/INDEX.md)** · [Axiom reports](endogenous/evidence/axioms.json) · [Dependency graph](endogenous/evidence/graph.json) · [Analytic theorem and three companion declarations](endogenous/Joint.lean) · [Analytic receipt](endogenous/evidence/joint.json)

**[Stock index · 536 declarations in 79 modules](rate/INDEX.md)** · [Separate analytic targets](rate/math/VerifiedRate.lean) · [Types and ratings](rate/classification.json) · [Joint stock graph](rate/evidence/graph.json) · [Analytic log](rate/evidence/analytic.txt)

**[v1.5.0 index · 481 declarations in 69 modules](stream/INDEX.md)** · [Lean types and current ratings](stream/classification.json) · [Joint graph](stream/evidence/graph.json) · [Proof log](stream/evidence/verification.txt)

**[v1.4.0 · 443 public theorem declarations in 62 modules](verification/INDEX.md)** · [Exact types and assessments](prior-art/classification.json) · [Kernel graph](verification/evidence/graph.json) · [Import graph](verification/evidence/imports.json) · [Rebuild output](verification/evidence/verification.txt)

**[v1.3.1 index · 369 declarations in 50 modules](scope/INDEX.md)** · [Scope results](scope/README.md) · [Joint verification](scope/evidence/verification.txt) · [Machine-readable map](scope/theorems.json)

The remainder of this page preserves previous indexes.

**[Complete v1.3.0 index: 331 public declarations in 46 modules](boundary/INDEX.md)** · [Joint compiler transcript](boundary/evidence/verification.txt) · [§§8–13 correspondence](boundary/paper-map.json) · [Semantic fidelity: 72](fidelity/INDEX.md)

## Historical audit and study: 77

Each link goes directly to a declaration. The three shared modules are linked once, using the audit copy. The compiler prints axiom dependencies in the [joint transcript](evidence/joint-verification.txt).

## Foundations

### Uniform correctness and a hidden-bit countermodel

- [`RCC.noUniformGuarantee`](audit/original/RCCBoundary.lean#L22)
- [`RCC.someTaskCannotBeGuaranteed`](audit/original/RCCBoundary.lean#L38)
- [`RCC.exactCriterion`](audit/original/RCCBoundary.lean#L53)
- [`RCC.partialAccessCanStillBeExact`](audit/original/RCCBoundary.lean#L98)
- [`RCC.hiddenTargetCannotBeGuaranteed`](audit/original/RCCBoundary.lean#L107)

### Question families and the sound abstention constraint

- [`RCC.familyCriterion`](audit/original/RCCScope.lean#L20)
- [`RCC.separatingFamilyBarrier`](audit/original/RCCScope.lean#L37)
- [`RCC.restrictedFamilyExact`](audit/original/RCCScope.lean#L50)
- [`RCC.soundGateMustHold`](audit/original/RCCScope.lean#L60)

### Opposite infinite histories

- [`RCC.Temporal.possiblePersistentFailure`](audit/original/RCCDynamics.lean#L51)
- [`RCC.Temporal.possiblePersistentSuccess`](audit/original/RCCDynamics.lean#L62)
- [`RCC.Temporal.recurrenceBoundary`](audit/original/RCCDynamics.lean#L68)

## Assumption audit

### Four conditions, task scope and a single-pulse stream

- [`RCC.Audit.hidden_noDecoder`](audit/RCCPremises.lean#L35)
- [`RCC.Audit.unrestrictedBarrier`](audit/RCCPremises.lean#L44)
- [`RCC.Audit.forcedConflict`](audit/RCCPremises.lean#L55)
- [`RCC.Audit.holdIsSound`](audit/RCCPremises.lean#L65)
- [`RCC.Audit.fourDoNotForceFailure`](audit/RCCPremises.lean#L78)
- [`RCC.Audit.atMostOneMistake`](audit/RCCPremises.lean#L113)
- [`RCC.Audit.perpetualAmbiguityWithoutRecurrence`](audit/RCCPremises.lean#L133)

### Finite prefixes and infinite recurrence

- [`RCC.Horizon.finitePrefixesAgree`](audit/RCCRecurrence.lean#L29)
- [`RCC.Horizon.floorTransfer`](audit/RCCRecurrence.lean#L49)
- [`RCC.Horizon.recurrenceDoesNotTransfer`](audit/RCCRecurrence.lean#L59)
- [`RCC.Horizon.noUniformHorizon`](audit/RCCRecurrence.lean#L73)
- [`RCC.Horizon.forcedFallback`](audit/RCCRecurrence.lean#L86)
- [`RCC.Horizon.finiteRegressionsCanStarve`](audit/RCCRecurrence.lean#L96)

## Shared definitions and bounds

### Pointwise safety and joint attainability

- [`RCC.REVAS.safe_iff`](audit/RCCAdoption.lean#L42)
- [`RCC.REVAS.fixed_iff`](audit/RCCAdoption.lean#L63)
- [`RCC.REVAS.collision_blocks`](audit/RCCAdoption.lean#L78)
- [`RCC.REVAS.repairable_iff`](audit/RCCAdoption.lean#L87)
- [`RCC.REVAS.jointMaximum`](audit/RCCAdoption.lean#L106)
- [`RCC.REVAS.fullRepair_iff`](audit/RCCAdoption.lean#L123)

### Review, refinement and compression

- [`RCC.REVAS.postprocess_bound`](audit/RCCChannels.lean#L14)
- [`RCC.REVAS.sameViewRecursion`](audit/RCCChannels.lean#L27)
- [`RCC.REVAS.anchor_iff`](audit/RCCChannels.lean#L38)
- [`RCC.REVAS.compression_iff`](audit/RCCChannels.lean#L53)
- [`RCC.REVAS.gatePreservation_iff`](audit/RCCChannels.lean#L67)
- [`RCC.REVAS.allPolicies_iff`](audit/RCCChannels.lean#L85)

### Deterministic evidence readouts and witness pairs

- [`RCC.Future.covered_suffices`](audit/RCCFutureEvidence.lean#L35)
- [`RCC.Future.pairCriterion`](audit/RCCFutureEvidence.lean#L54)
- [`RCC.Future.oneBitCriterion`](audit/RCCFutureEvidence.lean#L81)
- [`RCC.Future.binaryTestsSuffice`](audit/RCCFutureEvidence.lean#L89)
- [`RCC.Future.unrestrictedLimit`](audit/RCCFutureEvidence.lean#L97)

## Reduction audit

### Lower approximations and partial classification

- [`RCC.Reduction.safetyAsKnowledge`](audit/RCCReduction.lean#L18)
- [`RCC.Reduction.repairAsLower`](audit/RCCReduction.lean#L31)
- [`RCC.Reduction.sameGate`](audit/RCCReduction.lean#L40)
- [`RCC.Reduction.reverseEncoding`](audit/RCCReduction.lean#L58)
- [`RCC.Reduction.asPrediction`](audit/RCCReduction.lean#L94)
- [`RCC.Reduction.fullRepairIsFactorization`](audit/RCCReduction.lean#L108)

### Conflict graph

- [`RCC.Future.loopFree`](audit/RCCGraph.lean#L25)
- [`RCC.Future.asColoring`](audit/RCCGraph.lean#L32)

### Four-world endpoint counterexample

- [`RCC.Example.noEvidencePasses`](audit/RCCExample.lean#L67)
- [`RCC.Example.fullEvidencePasses`](audit/RCCExample.lean#L83)
- [`RCC.Example.readerExact`](audit/RCCExample.lean#L95)
- [`RCC.Example.oneBitFails`](audit/RCCExample.lean#L98)

## Contribution study

### Support criterion and sharp alphabet

- [`RCC.Alphabet.supportCriterion`](study/RCCAlphabet.lean#L32)
- [`RCC.Alphabet.achievable`](study/RCCAlphabet.lean#L77)
- [`RCC.Alphabet.unavoidable`](study/RCCAlphabet.lean#L133)
- [`RCC.Alphabet.minimumAlphabet`](study/RCCAlphabet.lean#L141)

### Matched five-world encodings

- [`RCC.Separation.staticMatch`](study/RCCSeparation.lean#L46)
- [`RCC.Separation.leftAlways`](study/RCCSeparation.lean#L66)
- [`RCC.Separation.rightNoSignal`](study/RCCSeparation.lean#L79)
- [`RCC.Separation.rightFullSignal`](study/RCCSeparation.lean#L87)
- [`RCC.Separation.bitSeparates`](study/RCCSeparation.lean#L95)

### Necessity of each disclosure cell

- [`RCC.Battery.sufficient`](study/RCCBattery.lean#L25)
- [`RCC.Battery.isolatingTrial`](study/RCCBattery.lean#L86)
- [`RCC.Battery.universal_iff_hits`](study/RCCBattery.lean#L135)
- [`RCC.Battery.indexLowerBound`](study/RCCBattery.lean#L153)

### Minimum universal battery

- [`RCC.Battery.roundsHit`](study/RCCRounds.lean#L17)
- [`RCC.Battery.roundsSuffice`](study/RCCRounds.lean#L30)
- [`RCC.Battery.injectionSize`](study/RCCRounds.lean#L33)
- [`RCC.Battery.roundsNecessary`](study/RCCRounds.lean#L67)
- [`RCC.Battery.optimalRounds`](study/RCCRounds.lean#L78)

### Passive preservation versus active cost

- [`RCC.Active.allPassive`](study/RCCActive.lean#L29)
- [`RCC.Active.capacityNecessary`](study/RCCActive.lean#L76)
- [`RCC.Active.capacitySufficient`](study/RCCActive.lean#L150)
- [`RCC.Active.exactCapacity`](study/RCCActive.lean#L174)
- [`RCC.Active.activeGap`](study/RCCActive.lean#L179)
