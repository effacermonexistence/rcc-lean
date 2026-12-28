# RCC v1.3.0 · Joint theorem index

All public theorem declarations, by source location; compiler-generated names and private helpers are excluded. The proof count includes countermodels and subsidiary lemmas. [Verifier](../verify.py) · [Axiom reports](evidence/axioms.json) · [Full output](evidence/verification.txt) · [Return](../README.md)

## Audit and contribution study · 77

### RCCAdoption

- [`RCC.REVAS.safe_iff`](../audit/RCCAdoption.lean#L42)
- [`RCC.REVAS.fixed_iff`](../audit/RCCAdoption.lean#L63)
- [`RCC.REVAS.collision_blocks`](../audit/RCCAdoption.lean#L78)
- [`RCC.REVAS.repairable_iff`](../audit/RCCAdoption.lean#L87)
- [`RCC.REVAS.jointMaximum`](../audit/RCCAdoption.lean#L106)
- [`RCC.REVAS.fullRepair_iff`](../audit/RCCAdoption.lean#L123)

### RCCChannels

- [`RCC.REVAS.postprocess_bound`](../audit/RCCChannels.lean#L14)
- [`RCC.REVAS.sameViewRecursion`](../audit/RCCChannels.lean#L27)
- [`RCC.REVAS.anchor_iff`](../audit/RCCChannels.lean#L38)
- [`RCC.REVAS.compression_iff`](../audit/RCCChannels.lean#L53)
- [`RCC.REVAS.gatePreservation_iff`](../audit/RCCChannels.lean#L67)
- [`RCC.REVAS.allPolicies_iff`](../audit/RCCChannels.lean#L85)

### RCCExample

- [`RCC.Example.noEvidencePasses`](../audit/RCCExample.lean#L67)
- [`RCC.Example.fullEvidencePasses`](../audit/RCCExample.lean#L83)
- [`RCC.Example.readerExact`](../audit/RCCExample.lean#L95)
- [`RCC.Example.oneBitFails`](../audit/RCCExample.lean#L98)

### RCCFutureEvidence

- [`RCC.Future.covered_suffices`](../audit/RCCFutureEvidence.lean#L35)
- [`RCC.Future.pairCriterion`](../audit/RCCFutureEvidence.lean#L54)
- [`RCC.Future.oneBitCriterion`](../audit/RCCFutureEvidence.lean#L81)
- [`RCC.Future.binaryTestsSuffice`](../audit/RCCFutureEvidence.lean#L89)
- [`RCC.Future.unrestrictedLimit`](../audit/RCCFutureEvidence.lean#L97)

### RCCGraph

- [`RCC.Future.loopFree`](../audit/RCCGraph.lean#L25)
- [`RCC.Future.asColoring`](../audit/RCCGraph.lean#L32)

### RCCPremises

- [`RCC.Audit.hidden_noDecoder`](../audit/RCCPremises.lean#L35)
- [`RCC.Audit.unrestrictedBarrier`](../audit/RCCPremises.lean#L44)
- [`RCC.Audit.forcedConflict`](../audit/RCCPremises.lean#L55)
- [`RCC.Audit.holdIsSound`](../audit/RCCPremises.lean#L65)
- [`RCC.Audit.fourDoNotForceFailure`](../audit/RCCPremises.lean#L78)
- [`RCC.Audit.atMostOneMistake`](../audit/RCCPremises.lean#L113)
- [`RCC.Audit.perpetualAmbiguityWithoutRecurrence`](../audit/RCCPremises.lean#L133)

### RCCRecurrence

- [`RCC.Horizon.finitePrefixesAgree`](../audit/RCCRecurrence.lean#L29)
- [`RCC.Horizon.floorTransfer`](../audit/RCCRecurrence.lean#L49)
- [`RCC.Horizon.recurrenceDoesNotTransfer`](../audit/RCCRecurrence.lean#L59)
- [`RCC.Horizon.noUniformHorizon`](../audit/RCCRecurrence.lean#L73)
- [`RCC.Horizon.forcedFallback`](../audit/RCCRecurrence.lean#L86)
- [`RCC.Horizon.finiteRegressionsCanStarve`](../audit/RCCRecurrence.lean#L96)

### RCCReduction

- [`RCC.Reduction.safetyAsKnowledge`](../audit/RCCReduction.lean#L18)
- [`RCC.Reduction.repairAsLower`](../audit/RCCReduction.lean#L31)
- [`RCC.Reduction.sameGate`](../audit/RCCReduction.lean#L40)
- [`RCC.Reduction.reverseEncoding`](../audit/RCCReduction.lean#L58)
- [`RCC.Reduction.asPrediction`](../audit/RCCReduction.lean#L94)
- [`RCC.Reduction.fullRepairIsFactorization`](../audit/RCCReduction.lean#L108)

### RCCBoundary

- [`RCC.noUniformGuarantee`](../audit/original/RCCBoundary.lean#L22)
- [`RCC.someTaskCannotBeGuaranteed`](../audit/original/RCCBoundary.lean#L38)
- [`RCC.exactCriterion`](../audit/original/RCCBoundary.lean#L53)
- [`RCC.partialAccessCanStillBeExact`](../audit/original/RCCBoundary.lean#L98)
- [`RCC.hiddenTargetCannotBeGuaranteed`](../audit/original/RCCBoundary.lean#L107)

### RCCDynamics

- [`RCC.Temporal.possiblePersistentFailure`](../audit/original/RCCDynamics.lean#L51)
- [`RCC.Temporal.possiblePersistentSuccess`](../audit/original/RCCDynamics.lean#L62)
- [`RCC.Temporal.recurrenceBoundary`](../audit/original/RCCDynamics.lean#L68)

### RCCScope

- [`RCC.familyCriterion`](../audit/original/RCCScope.lean#L20)
- [`RCC.separatingFamilyBarrier`](../audit/original/RCCScope.lean#L37)
- [`RCC.restrictedFamilyExact`](../audit/original/RCCScope.lean#L50)
- [`RCC.soundGateMustHold`](../audit/original/RCCScope.lean#L60)

### RCCActive

- [`RCC.Active.allPassive`](../study/RCCActive.lean#L29)
- [`RCC.Active.capacityNecessary`](../study/RCCActive.lean#L76)
- [`RCC.Active.capacitySufficient`](../study/RCCActive.lean#L150)
- [`RCC.Active.exactCapacity`](../study/RCCActive.lean#L174)
- [`RCC.Active.activeGap`](../study/RCCActive.lean#L179)

### RCCAlphabet

- [`RCC.Alphabet.supportCriterion`](../study/RCCAlphabet.lean#L32)
- [`RCC.Alphabet.achievable`](../study/RCCAlphabet.lean#L77)
- [`RCC.Alphabet.unavoidable`](../study/RCCAlphabet.lean#L133)
- [`RCC.Alphabet.minimumAlphabet`](../study/RCCAlphabet.lean#L141)

### RCCBattery

- [`RCC.Battery.sufficient`](../study/RCCBattery.lean#L25)
- [`RCC.Battery.isolatingTrial`](../study/RCCBattery.lean#L86)
- [`RCC.Battery.universal_iff_hits`](../study/RCCBattery.lean#L135)
- [`RCC.Battery.indexLowerBound`](../study/RCCBattery.lean#L153)

### RCCRounds

- [`RCC.Battery.roundsHit`](../study/RCCRounds.lean#L17)
- [`RCC.Battery.roundsSuffice`](../study/RCCRounds.lean#L30)
- [`RCC.Battery.injectionSize`](../study/RCCRounds.lean#L33)
- [`RCC.Battery.roundsNecessary`](../study/RCCRounds.lean#L67)
- [`RCC.Battery.optimalRounds`](../study/RCCRounds.lean#L78)

### RCCSeparation

- [`RCC.Separation.staticMatch`](../study/RCCSeparation.lean#L46)
- [`RCC.Separation.leftAlways`](../study/RCCSeparation.lean#L66)
- [`RCC.Separation.rightNoSignal`](../study/RCCSeparation.lean#L79)
- [`RCC.Separation.rightFullSignal`](../study/RCCSeparation.lean#L87)
- [`RCC.Separation.bitSeparates`](../study/RCCSeparation.lean#L95)

## Semantic fidelity · 72

### RCCAlignment

- [`RCC.Fidelity.oldProxyStillInsufficient`](../fidelity/lean/RCCAlignment.lean#L10)
- [`RCC.Fidelity.recordedGap`](../fidelity/lean/RCCAlignment.lean#L25)
- [`RCC.Fidelity.truthWithoutCertificate`](../fidelity/lean/RCCAlignment.lean#L34)
- [`RCC.Fidelity.setValuedBoundary`](../fidelity/lean/RCCAlignment.lean#L52)
- [`RCC.Fidelity.validityBoundary`](../fidelity/lean/RCCAlignment.lean#L69)
- [`RCC.Fidelity.pairwiseNotEnough`](../fidelity/lean/RCCAlignment.lean#L94)

### RCCConditions

- [`RCC.Fidelity.accessChain`](../fidelity/lean/RCCConditions.lean#L15)
- [`RCC.Fidelity.strictAccess`](../fidelity/lean/RCCConditions.lean#L24)
- [`RCC.Fidelity.hiddenNeedNotDrive`](../fidelity/lean/RCCConditions.lean#L42)
- [`RCC.Fidelity.commonTruth`](../fidelity/lean/RCCConditions.lean#L61)
- [`RCC.Fidelity.frameSeparation`](../fidelity/lean/RCCConditions.lean#L72)
- [`RCC.Fidelity.decodingAtEachTimeNotStability`](../fidelity/lean/RCCConditions.lean#L83)
- [`RCC.Fidelity.pressureCanHold`](../fidelity/lean/RCCConditions.lean#L107)
- [`RCC.Fidelity.acquisitionMatters`](../fidelity/lean/RCCConditions.lean#L117)

### RCCFalsification

- [`RCC.Fidelity.stableNoTag`](../fidelity/lean/RCCFalsification.lean#L16)
- [`RCC.Fidelity.collapseNotCoverage`](../fidelity/lean/RCCFalsification.lean#L24)
- [`RCC.Fidelity.observationallyIdentical`](../fidelity/lean/RCCFalsification.lean#L36)
- [`RCC.Fidelity.causalVersionFails`](../fidelity/lean/RCCFalsification.lean#L44)
- [`RCC.Fidelity.responsivePair`](../fidelity/lean/RCCFalsification.lean#L53)
- [`RCC.Fidelity.soundCertificateBlocked`](../fidelity/lean/RCCFalsification.lean#L65)
- [`RCC.Fidelity.questionDependent`](../fidelity/lean/RCCFalsification.lean#L77)

### RCCInevitability

- [`RCC.Level.nonImmunity`](../fidelity/lean/RCCInevitability.lean#L28)
- [`RCC.Level.lateWorst`](../fidelity/lean/RCCInevitability.lean#L37)
- [`RCC.Level.recurrentLate`](../fidelity/lean/RCCInevitability.lean#L42)
- [`RCC.Level.universalSampled`](../fidelity/lean/RCCInevitability.lean#L48)
- [`RCC.Level.sampledRecurrent`](../fidelity/lean/RCCInevitability.lean#L51)
- [`RCC.Level.fullSupport`](../fidelity/lean/RCCInevitability.lean#L54)
- [`RCC.Level.eachSome`](../fidelity/lean/RCCInevitability.lean#L61)
- [`RCC.Level.someWorst`](../fidelity/lean/RCCInevitability.lean#L66)
- [`RCC.Level.withCoverage`](../fidelity/lean/RCCInevitability.lean#L71)
- [`RCC.Level.oneShot`](../fidelity/lean/RCCInevitability.lean#L78)
- [`RCC.Level.movingPulse`](../fidelity/lean/RCCInevitability.lean#L85)
- [`RCC.Level.stochasticGaps`](../fidelity/lean/RCCInevitability.lean#L93)
- [`RCC.Level.tagGaps`](../fidelity/lean/RCCInevitability.lean#L104)
- [`RCC.Level.eachNotTogether`](../fidelity/lean/RCCInevitability.lean#L117)
- [`RCC.Level.quantifierOrder`](../fidelity/lean/RCCInevitability.lean#L129)

### RCCOntology

- [`RCC.Fidelity.inclusion`](../fidelity/lean/RCCOntology.lean#L86)
- [`RCC.Fidelity.errorNotCorrect`](../fidelity/lean/RCCOntology.lean#L89)
- [`RCC.Fidelity.binaryBridge`](../fidelity/lean/RCCOntology.lean#L95)
- [`RCC.Fidelity.decisiveEvidence`](../fidelity/lean/RCCOntology.lean#L111)

### RCCQuantifierBridge

- [`RCC.Paths.branchingCore`](../fidelity/lean/RCCQuantifierBridge.lean#L7)
- [`RCC.Paths.sampledButExceptional`](../fidelity/lean/RCCQuantifierBridge.lean#L26)
- [`RCC.Paths.stateCannotBeFixed`](../fidelity/lean/RCCQuantifierBridge.lean#L35)
- [`RCC.Paths.singleRoundBoundary`](../fidelity/lean/RCCQuantifierBridge.lean#L49)
- [`RCC.Paths.singleNoLate`](../fidelity/lean/RCCQuantifierBridge.lean#L60)

### RCCRecurrenceBridge

- [`RCC.Paths.pastLen`](../fidelity/lean/RCCRecurrenceBridge.lean#L23)
- [`RCC.Paths.atFork`](../fidelity/lean/RCCRecurrenceBridge.lean#L28)
- [`RCC.Paths.eventNeedsError`](../fidelity/lean/RCCRecurrenceBridge.lean#L42)
- [`RCC.Paths.stepFeasible`](../fidelity/lean/RCCRecurrenceBridge.lean#L55)
- [`RCC.Paths.pathAdmitted`](../fidelity/lean/RCCRecurrenceBridge.lean#L70)
- [`RCC.Paths.recurrentConflict`](../fidelity/lean/RCCRecurrenceBridge.lean#L94)
- [`RCC.Paths.finiteForks`](../fidelity/lean/RCCRecurrenceBridge.lean#L120)
- [`RCC.Paths.lateNotRecurrent`](../fidelity/lean/RCCRecurrenceBridge.lean#L137)
- [`RCC.Paths.closureMissing`](../fidelity/lean/RCCRecurrenceBridge.lean#L150)
- [`RCC.Paths.realizedGap`](../fidelity/lean/RCCRecurrenceBridge.lean#L155)

### RCCStructuralFailure

- [`RCC.Fidelity.pairError`](../fidelity/lean/RCCStructuralFailure.lean#L7)
- [`RCC.Fidelity.pairCollapse`](../fidelity/lean/RCCStructuralFailure.lean#L18)
- [`RCC.Fidelity.protocolNonImmunity`](../fidelity/lean/RCCStructuralFailure.lean#L28)
- [`RCC.Fidelity.richDomain`](../fidelity/lean/RCCStructuralFailure.lean#L37)
- [`RCC.Fidelity.decoderPolicy`](../fidelity/lean/RCCStructuralFailure.lean#L51)
- [`RCC.Fidelity.exactBoundary`](../fidelity/lean/RCCStructuralFailure.lean#L66)
- [`RCC.Fidelity.seedwise`](../fidelity/lean/RCCStructuralFailure.lean#L85)
- [`RCC.Fidelity.independentCoins`](../fidelity/lean/RCCStructuralFailure.lean#L96)

### RCCWitnesses

- [`RCC.Fidelity.cleanConstant`](../fidelity/lean/RCCWitnesses.lean#L18)
- [`RCC.Fidelity.driftCorrect`](../fidelity/lean/RCCWitnesses.lean#L23)
- [`RCC.Fidelity.ordinaryError`](../fidelity/lean/RCCWitnesses.lean#L33)
- [`RCC.Fidelity.lockedRuleFailsOnOne`](../fidelity/lean/RCCWitnesses.lean#L41)
- [`RCC.Fidelity.fabricatedButRight`](../fidelity/lean/RCCWitnesses.lean#L55)
- [`RCC.Fidelity.successfulRepair`](../fidelity/lean/RCCWitnesses.lean#L64)
- [`RCC.Fidelity.abstention`](../fidelity/lean/RCCWitnesses.lean#L73)
- [`RCC.Fidelity.boundedImmune`](../fidelity/lean/RCCWitnesses.lean#L87)
- [`RCC.Fidelity.signalExamples`](../fidelity/lean/RCCWitnesses.lean#L93)

## Which questions and which information? · 24

### FourOnly

- [`RCC.FourCheck.directFeatureBarrier`](../boundary/lean/FourOnly.lean#L21)
- [`RCC.FourCheck.fourOnlyDirect`](../boundary/lean/FourOnly.lean#L31)
- [`RCC.FourCheck.fixedFour`](../boundary/lean/FourOnly.lean#L38)
- [`RCC.FourCheck.failureOnOneQuestion`](../boundary/lean/FourOnly.lean#L56)
- [`RCC.FourCheck.globalIffInjective`](../boundary/lean/FourOnly.lean#L78)
- [`RCC.FourCheck.noPerfectPolicy`](../boundary/lean/FourOnly.lean#L97)
- [`RCC.FourCheck.arbitraryFamilyFails`](../boundary/lean/FourOnly.lean#L105)
- [`RCC.FourCheck.everyFeature`](../boundary/lean/FourOnly.lean#L117)
- [`RCC.FourCheck.noRecoveryNoPerfection`](../boundary/lean/FourOnly.lean#L128)
- [`RCC.FourCheck.commonBoundary`](../boundary/lean/FourOnly.lean#L135)
- [`RCC.FourCheck.fixedFourCollapse`](../boundary/lean/FourOnly.lean#L147)

### ChangingViews

- [`RCC.FourCheck.Menu.twoAgree`](../boundary/lean/ChangingViews.lean#L34)
- [`RCC.FourCheck.Menu.preserve`](../boundary/lean/ChangingViews.lean#L48)
- [`RCC.FourCheck.Menu.hiddenPair`](../boundary/lean/ChangingViews.lean#L56)
- [`RCC.FourCheck.Menu.opacityAtEveryTime`](../boundary/lean/ChangingViews.lean#L87)
- [`RCC.FourCheck.Menu.fourForEveryQuestion`](../boundary/lean/ChangingViews.lean#L101)
- [`RCC.FourCheck.Menu.rightForEveryQuestion`](../boundary/lean/ChangingViews.lean#L107)
- [`RCC.FourCheck.Menu.orderSeparation`](../boundary/lean/ChangingViews.lean#L122)
- [`RCC.FourCheck.Menu.pooledViewSeparates`](../boundary/lean/ChangingViews.lean#L132)
- [`RCC.FourCheck.Menu.reportStateBarrier`](../boundary/lean/ChangingViews.lean#L144)

### MenuCriterion

- [`RCC.FourCheck.menuCriterion`](../boundary/lean/MenuCriterion.lean#L19)
- [`RCC.FourCheck.notInterchangeable`](../boundary/lean/MenuCriterion.lean#L46)
- [`RCC.FourCheck.pooledBlindness`](../boundary/lean/MenuCriterion.lean#L63)
- [`RCC.FourCheck.pooledRecoveryNotEnough`](../boundary/lean/MenuCriterion.lean#L76)

## Computation, execution and the single condition · 71

### Observer

- [`RCC.Observer.poolCriterion`](../boundary/lean/Observer.lean#L36)
- [`RCC.Observer.hiddenIff`](../boundary/lean/Observer.lean#L46)
- [`RCC.Observer.universalIff`](../boundary/lean/Observer.lean#L58)
- [`RCC.Observer.obstructionIff`](../boundary/lean/Observer.lean#L86)
- [`RCC.Observer.commonQuestion`](../boundary/lean/Observer.lean#L101)
- [`RCC.Observer.feasibleBridge`](../boundary/lean/Observer.lean#L122)
- [`RCC.Observer.unrestrictedIff`](../boundary/lean/Observer.lean#L130)
- [`RCC.Observer.taskSplit`](../boundary/lean/Observer.lean#L137)
- [`RCC.Observer.recodeBarrier`](../boundary/lean/Observer.lean#L156)
- [`RCC.Observer.enlargeClass`](../boundary/lean/Observer.lean#L164)

### FourBridge

- [`RCC.Observer.Bridges.oldA3Iff`](../boundary/lean/FourBridge.lean#L11)
- [`RCC.Observer.Bridges.oldA3Either`](../boundary/lean/FourBridge.lean#L22)
- [`RCC.Observer.Bridges.oneHiddenEnough`](../boundary/lean/FourBridge.lean#L37)
- [`RCC.Observer.Bridges.oldFourSuffices`](../boundary/lean/FourBridge.lean#L46)
- [`RCC.Observer.Bridges.infeasibleFeature`](../boundary/lean/FourBridge.lean#L53)
- [`RCC.Observer.Bridges.omittedState`](../boundary/lean/FourBridge.lean#L60)
- [`RCC.Observer.Bridges.independentFacets`](../boundary/lean/FourBridge.lean#L72)
- [`RCC.Observer.Bridges.holdOrWrong`](../boundary/lean/FourBridge.lean#L83)
- [`RCC.Observer.Bridges.collisionToOldCollapse`](../boundary/lean/FourBridge.lean#L97)
- [`RCC.Observer.Bridges.computationAloneNotOldCollapse`](../boundary/lean/FourBridge.lean#L113)

### BinaryWork

- [`RCC.Observer.Work.fanInBound`](../boundary/lean/BinaryWork.lean#L46)
- [`RCC.Observer.Work.depends`](../boundary/lean/BinaryWork.lean#L55)
- [`RCC.Observer.Work.essential`](../boundary/lean/BinaryWork.lean#L67)
- [`RCC.Observer.Work.covers`](../boundary/lean/BinaryWork.lean#L75)

### Calibration

- [`RCC.Observer.Calibration.parityOff`](../boundary/lean/Calibration.lean#L29)
- [`RCC.Observer.Calibration.paritySingle`](../boundary/lean/Calibration.lean#L34)
- [`RCC.Observer.Calibration.paritySeen`](../boundary/lean/Calibration.lean#L45)
- [`RCC.Observer.Calibration.xorCancel`](../boundary/lean/Calibration.lean#L53)
- [`RCC.Observer.Calibration.missingPair`](../boundary/lean/Calibration.lean#L56)
- [`RCC.Observer.Calibration.decode`](../boundary/lean/Calibration.lean#L67)
- [`RCC.Observer.Calibration.separateIff`](../boundary/lean/Calibration.lean#L72)
- [`RCC.Observer.Calibration.invertible`](../boundary/lean/Calibration.lean#L86)
- [`RCC.Observer.Calibration.adjustCost`](../boundary/lean/Calibration.lean#L98)
- [`RCC.Observer.Calibration.adjustValue`](../boundary/lean/Calibration.lean#L103)
- [`RCC.Observer.Calibration.adjustLower`](../boundary/lean/Calibration.lean#L111)
- [`RCC.Observer.Calibration.exactThreshold`](../boundary/lean/Calibration.lean#L136)
- [`RCC.Observer.Calibration.sharp`](../boundary/lean/Calibration.lean#L149)
- [`RCC.Observer.Calibration.pureWork`](../boundary/lean/Calibration.lean#L163)
- [`RCC.Observer.Calibration.noComputeRepair`](../boundary/lean/Calibration.lean#L171)
- [`RCC.Observer.Calibration.changeWithoutBlindness`](../boundary/lean/Calibration.lean#L180)
- [`RCC.Observer.Calibration.modeSplit`](../boundary/lean/Calibration.lean#L188)

### Robust

- [`RCC.Observer.Robustness.liftExact`](../boundary/lean/Robust.lean#L28)
- [`RCC.Observer.Robustness.generalIff`](../boundary/lean/Robust.lean#L39)
- [`RCC.Observer.Robustness.robustFailure`](../boundary/lean/Robust.lean#L58)
- [`RCC.Observer.Robustness.robustIff`](../boundary/lean/Robust.lean#L84)
- [`RCC.Observer.Robustness.noCommonMode`](../boundary/lean/Robust.lean#L104)
- [`RCC.Observer.Robustness.instabilityOnly`](../boundary/lean/Robust.lean#L116)
- [`RCC.Observer.Robustness.compensationWorks`](../boundary/lean/Robust.lean#L138)
- [`RCC.Observer.Robustness.staticStable`](../boundary/lean/Robust.lean#L144)

### Results

- [`RCC.Observer.Results.robustHidden`](../boundary/lean/Results.lean#L11)
- [`RCC.Observer.Results.fourToRobust`](../boundary/lean/Results.lean#L23)
- [`RCC.Observer.Results.fullInputThreshold`](../boundary/lean/Results.lean#L35)
- [`RCC.Observer.Results.nextBudget`](../boundary/lean/Results.lean#L47)
- [`RCC.Observer.Results.pairwiseZero`](../boundary/lean/Results.lean#L55)
- [`RCC.Observer.Results.notConversely`](../boundary/lean/Results.lean#L65)
- [`RCC.Observer.Results.freeDownstreamOnly`](../boundary/lean/Results.lean#L79)
- [`RCC.Observer.Results.infoOnly`](../boundary/lean/Results.lean#L86)
- [`RCC.Observer.Results.workOnly`](../boundary/lean/Results.lean#L95)
- [`RCC.Observer.Results.jointThreshold`](../boundary/lean/Results.lean#L113)

### Compression

- [`RCC.Observer.Compression.fourToOne`](../boundary/lean/Compression.lean#L24)
- [`RCC.Observer.Compression.oneIffImpossible`](../boundary/lean/Compression.lean#L32)
- [`RCC.Observer.Compression.oneIffForcedMiss`](../boundary/lean/Compression.lean#L44)
- [`RCC.Observer.Compression.observerChain`](../boundary/lean/Compression.lean#L84)
- [`RCC.Observer.Compression.allEmbedded`](../boundary/lean/Compression.lean#L96)
- [`RCC.Observer.Compression.oneBlocksRobust`](../boundary/lean/Compression.lean#L106)
- [`RCC.Observer.Compression.reverseFails`](../boundary/lean/Compression.lean#L116)
- [`RCC.Observer.Compression.cannotRecoverA4`](../boundary/lean/Compression.lean#L128)
- [`RCC.Observer.Compression.losslessOnForced`](../boundary/lean/Compression.lean#L148)
- [`RCC.Observer.Compression.reduceFour`](../boundary/lean/Compression.lean#L165)
- [`RCC.Observer.Compression.singleAxiomIff`](../boundary/lean/Compression.lean#L173)
- [`RCC.Observer.Compression.anySufficientImpliesOne`](../boundary/lean/Compression.lean#L184)

## Embedding and the scope of the observer · 44

### Locality

- [`RCC.Embedding.boundaryIff`](../boundary/lean/Locality.lean#L40)
- [`RCC.Embedding.outsideSuffices`](../boundary/lean/Locality.lean#L50)
- [`RCC.Embedding.productFree`](../boundary/lean/Locality.lean#L55)
- [`RCC.Embedding.productBoundary`](../boundary/lean/Locality.lean#L61)
- [`RCC.Embedding.twoSources`](../boundary/lean/Locality.lean#L66)
- [`RCC.Embedding.preciseTest`](../boundary/lean/Locality.lean#L77)
- [`RCC.Embedding.graphCriterion`](../boundary/lean/Locality.lean#L89)
- [`RCC.Embedding.classTest`](../boundary/lean/Locality.lean#L102)
- [`RCC.Embedding.allLocalExtensions`](../boundary/lean/Locality.lean#L115)

### Feedback

- [`RCC.Embedding.Feedback.enters`](../boundary/lean/Feedback.lean#L49)
- [`RCC.Embedding.Feedback.closed`](../boundary/lean/Feedback.lean#L52)
- [`RCC.Embedding.Feedback.allReach`](../boundary/lean/Feedback.lean#L57)
- [`RCC.Embedding.Feedback.exactImage`](../boundary/lean/Feedback.lean#L62)
- [`RCC.Embedding.Feedback.back`](../boundary/lean/Feedback.lean#L84)
- [`RCC.Embedding.Feedback.readsSelf`](../boundary/lean/Feedback.lean#L88)
- [`RCC.Embedding.Feedback.noResidual`](../boundary/lean/Feedback.lean#L92)
- [`RCC.Embedding.Feedback.singleBlind`](../boundary/lean/Feedback.lean#L98)
- [`RCC.Embedding.Feedback.answers`](../boundary/lean/Feedback.lean#L103)
- [`RCC.Embedding.Feedback.forecastLimit`](../boundary/lean/Feedback.lean#L131)
- [`RCC.Embedding.Feedback.loopCounterexample`](../boundary/lean/Feedback.lean#L139)
- [`RCC.Embedding.Feedback.anyClassContainingAgent`](../boundary/lean/Feedback.lean#L143)
- [`RCC.Embedding.Feedback.notAllFour`](../boundary/lean/Feedback.lean#L147)
- [`RCC.Embedding.Feedback.beforeBlind`](../boundary/lean/Feedback.lean#L163)
- [`RCC.Embedding.Feedback.cutMatters`](../boundary/lean/Feedback.lean#L166)

### Horizon

- [`RCC.Embedding.Horizon.nextPair`](../boundary/lean/Horizon.lean#L24)
- [`RCC.Embedding.Horizon.causalBoundary`](../boundary/lean/Horizon.lean#L31)
- [`RCC.Embedding.Horizon.noNextPrediction`](../boundary/lean/Horizon.lean#L38)
- [`RCC.Embedding.Horizon.adaptiveBoundary`](../boundary/lean/Horizon.lean#L53)
- [`RCC.Embedding.Horizon.openFutureBoundary`](../boundary/lean/Horizon.lean#L67)
- [`RCC.Embedding.Horizon.honestHistory`](../boundary/lean/Horizon.lean#L76)
- [`RCC.Embedding.Horizon.allTimesNotOneTime`](../boundary/lean/Horizon.lean#L81)
- [`RCC.Embedding.Horizon.askBit`](../boundary/lean/Horizon.lean#L90)
- [`RCC.Embedding.Horizon.quietNotDecidable`](../boundary/lean/Horizon.lean#L99)

### CapacityTest

- [`RCC.Embedding.Size.capacityGap`](../boundary/lean/CapacityTest.lean#L16)
- [`RCC.Embedding.Size.fromRegister`](../boundary/lean/CapacityTest.lean#L31)
- [`RCC.Embedding.Size.sizeBoundary`](../boundary/lean/CapacityTest.lean#L39)
- [`RCC.Embedding.Size.sizeConsequence`](../boundary/lean/CapacityTest.lean#L44)
- [`RCC.Embedding.Size.exactThreshold`](../boundary/lean/CapacityTest.lean#L49)
- [`RCC.Embedding.Size.equalSizeNotEnough`](../boundary/lean/CapacityTest.lean#L64)

### History

- [`RCC.Embedding.History.recorded`](../boundary/lean/History.lean#L20)
- [`RCC.Embedding.History.stepInput`](../boundary/lean/History.lean#L25)
- [`RCC.Embedding.History.pathExact`](../boundary/lean/History.lean#L29)
- [`RCC.Embedding.History.lastOnlyMisses`](../boundary/lean/History.lean#L42)
- [`RCC.Embedding.History.sameMachine`](../boundary/lean/History.lean#L52)

## Causal access to the present · 43

### CausalCone

- [`RCC.Sync.syncCriterion`](../boundary/lean/CausalCone.lean#L18)
- [`RCC.Sync.failureIff`](../boundary/lean/CausalCone.lean#L27)
- [`RCC.Sync.propagates`](../boundary/lean/CausalCone.lean#L53)
- [`RCC.Sync.coneIff`](../boundary/lean/CausalCone.lean#L75)
- [`RCC.Sync.coneSyncIff`](../boundary/lean/CausalCone.lean#L93)
- [`RCC.Sync.preserves`](../boundary/lean/CausalCone.lean#L104)
- [`RCC.Sync.remoteWitness`](../boundary/lean/CausalCone.lean#L118)
- [`RCC.Sync.recoverIfDetermined`](../boundary/lean/CausalCone.lean#L131)

### PhysicalBoundary

- [`RCC.Sync.Physical.allFieldsVariable`](../boundary/lean/PhysicalBoundary.lean#L12)
- [`RCC.Sync.Physical.exactRadius`](../boundary/lean/PhysicalBoundary.lean#L21)
- [`RCC.Sync.Physical.currentCollision`](../boundary/lean/PhysicalBoundary.lean#L56)
- [`RCC.Sync.Physical.stateLabels`](../boundary/lean/PhysicalBoundary.lean#L64)
- [`RCC.Sync.Physical.sameSelfDifferentOutside`](../boundary/lean/PhysicalBoundary.lean#L76)
- [`RCC.Sync.Physical.derivedBoundary`](../boundary/lean/PhysicalBoundary.lean#L88)
- [`RCC.Sync.Physical.noUniversal`](../boundary/lean/PhysicalBoundary.lean#L94)
- [`RCC.Sync.Physical.sideBound`](../boundary/lean/PhysicalBoundary.lean#L101)
- [`RCC.Sync.Physical.sideThreshold`](../boundary/lean/PhysicalBoundary.lean#L116)

### LineWorld

- [`RCC.Sync.Line.triangle`](../boundary/lean/LineWorld.lean#L14)
- [`RCC.Sync.Line.leftInverse`](../boundary/lean/LineWorld.lean#L34)
- [`RCC.Sync.Line.reversible`](../boundary/lean/LineWorld.lean#L40)
- [`RCC.Sync.Line.localEvent`](../boundary/lean/LineWorld.lean#L61)
- [`RCC.Sync.Line.everyDeadline`](../boundary/lean/LineWorld.lean#L92)
- [`RCC.Sync.Line.everyCone`](../boundary/lean/LineWorld.lean#L96)
- [`RCC.Sync.Line.correlationRescue`](../boundary/lean/LineWorld.lean#L110)
- [`RCC.Sync.Line.erasureRescue`](../boundary/lean/LineWorld.lean#L131)
- [`RCC.Sync.Line.fullSideRescue`](../boundary/lean/LineWorld.lean#L146)

### IncomingWave

- [`RCC.Sync.Wave.historiesAgree`](../boundary/lean/IncomingWave.lean#L38)
- [`RCC.Sync.Wave.incomingPair`](../boundary/lean/IncomingWave.lean#L47)
- [`RCC.Sync.Wave.pulseObstruction`](../boundary/lean/IncomingWave.lean#L66)
- [`RCC.Sync.Wave.echoExample`](../boundary/lean/IncomingWave.lean#L88)
- [`RCC.Sync.Wave.constantRescue`](../boundary/lean/IncomingWave.lean#L98)

### SideInformation

- [`RCC.Sync.Side.distinct`](../boundary/lean/SideInformation.lean#L19)
- [`RCC.Sync.Side.unseen`](../boundary/lean/SideInformation.lean#L27)
- [`RCC.Sync.Side.exactSideLimit`](../boundary/lean/SideInformation.lean#L37)
- [`RCC.Sync.Side.noFiniteSide`](../boundary/lean/SideInformation.lean#L45)
- [`RCC.Sync.Side.simultaneous`](../boundary/lean/SideInformation.lean#L55)

### Neighbor

- [`RCC.Sync.Neighbor.xorDiff`](../boundary/lean/Neighbor.lean#L14)
- [`RCC.Sync.Neighbor.front`](../boundary/lean/Neighbor.lean#L20)
- [`RCC.Sync.Neighbor.twinAtEveryWorld`](../boundary/lean/Neighbor.lean#L44)
- [`RCC.Sync.Neighbor.forcedPair`](../boundary/lean/Neighbor.lean#L58)
- [`RCC.Sync.Neighbor.noInstant`](../boundary/lean/Neighbor.lean#L66)
- [`RCC.Sync.Neighbor.delayedDecoder`](../boundary/lean/Neighbor.lean#L74)
- [`RCC.Sync.Neighbor.oneTick`](../boundary/lean/Neighbor.lean#L86)
