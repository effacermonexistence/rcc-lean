# RCC v1.3.1 · Theorem index

[Audit and assumptions](README.md) · [Countermodels](COUNTERMODELS.md) · [Build evidence](evidence/verification.txt) · [Machine-readable index](theorems.json)

369 distinct public declarations: 331 retained and 38 additional theorems, auxiliary lemmas and countermodels. Links point to the implementation; the case labels identify related audit rows.

## scope/lean/RCCCounts.lean

- [`RCC.Counts.blockCount`](../scope/lean/RCCCounts.lean#L13) · T16
- [`RCC.Counts.everyCount`](../scope/lean/RCCCounts.lean#L22) · T16
- [`RCC.Counts.onePulse`](../scope/lean/RCCCounts.lean#L32) · T06
- [`RCC.Counts.initialFork`](../scope/lean/RCCCounts.lean#L54) · T15
- [`RCC.Counts.tailDistinction`](../scope/lean/RCCCounts.lean#L66)

## scope/lean/RCCNullRecurrence.lean

- [`RCC.NullRecurrence.singletonSufficient`](../scope/lean/RCCNullRecurrence.lean#L32)
- [`RCC.NullRecurrence.singletonNecessary`](../scope/lean/RCCNullRecurrence.lean#L47)
- [`RCC.NullRecurrence.perRuleIff`](../scope/lean/RCCNullRecurrence.lean#L56)
- [`RCC.NullRecurrence.noShared`](../scope/lean/RCCNullRecurrence.lean#L61) · T17
- [`RCC.NullRecurrence.perRuleImpliesWitness`](../scope/lean/RCCNullRecurrence.lean#L70)
- [`RCC.NullRecurrence.witnessNotLaw`](../scope/lean/RCCNullRecurrence.lean#L85) · T18
- [`RCC.NullRecurrence.silentLosses`](../scope/lean/RCCNullRecurrence.lean#L94) · T19
- [`RCC.NullRecurrence.coveredRecurrence`](../scope/lean/RCCNullRecurrence.lean#L107) · T19

## scope/lean/RCCPersistence.lean

- [`RCC.Persistence.finiteIff`](../scope/lean/RCCPersistence.lean#L27)
- [`RCC.Persistence.eventAt`](../scope/lean/RCCPersistence.lean#L43)
- [`RCC.Persistence.oneLoses`](../scope/lean/RCCPersistence.lean#L58)
- [`RCC.Persistence.conflictIff`](../scope/lean/RCCPersistence.lean#L68)
- [`RCC.Persistence.perfectIff`](../scope/lean/RCCPersistence.lean#L82)
- [`RCC.Persistence.nonImmunityIff`](../scope/lean/RCCPersistence.lean#L108)
- [`RCC.Persistence.lateIff`](../scope/lean/RCCPersistence.lean#L118)
- [`RCC.Persistence.possibilityAtPrefix`](../scope/lean/RCCPersistence.lean#L131)
- [`RCC.Persistence.persistentLate`](../scope/lean/RCCPersistence.lean#L146)
- [`RCC.Persistence.eventuallyForks`](../scope/lean/RCCPersistence.lean#L152)
- [`RCC.Persistence.allForks`](../scope/lean/RCCPersistence.lean#L156)
- [`RCC.Persistence.maskLaw`](../scope/lean/RCCPersistence.lean#L167) · T16
- [`RCC.Persistence.exactFiniteOrInfinite`](../scope/lean/RCCPersistence.lean#L179) · T16
- [`RCC.Persistence.persistentYetFinite`](../scope/lean/RCCPersistence.lean#L189) · T08
- [`RCC.Persistence.pathCanBeMatched`](../scope/lean/RCCPersistence.lean#L200) · T17
- [`RCC.Persistence.notEveryPath`](../scope/lean/RCCPersistence.lean#L205) · T17

## scope/lean/RCCRunSize.lean

- [`RCC.RunSize.serialInj`](../scope/lean/RCCRunSize.lean#L20)
- [`RCC.RunSize.pastEntry`](../scope/lean/RCCRunSize.lean#L33)
- [`RCC.RunSize.uniqueTail`](../scope/lean/RCCRunSize.lean#L50)
- [`RCC.RunSize.finiteCodes`](../scope/lean/RCCRunSize.lean#L70)
- [`RCC.RunSize.finiteAllListed`](../scope/lean/RCCRunSize.lean#L87)
- [`RCC.RunSize.leastIndex`](../scope/lean/RCCRunSize.lean#L101)
- [`RCC.RunSize.separateEarlier`](../scope/lean/RCCRunSize.lean#L112)
- [`RCC.RunSize.listedPredictable`](../scope/lean/RCCRunSize.lean#L136)
- [`RCC.RunSize.recurrenceIffUnlisted`](../scope/lean/RCCRunSize.lean#L169)

## audit/RCCAdoption.lean

- [`RCC.REVAS.safe_iff`](../audit/RCCAdoption.lean#L42)
- [`RCC.REVAS.fixed_iff`](../audit/RCCAdoption.lean#L63)
- [`RCC.REVAS.collision_blocks`](../audit/RCCAdoption.lean#L78) · A01
- [`RCC.REVAS.repairable_iff`](../audit/RCCAdoption.lean#L87)
- [`RCC.REVAS.jointMaximum`](../audit/RCCAdoption.lean#L106)
- [`RCC.REVAS.fullRepair_iff`](../audit/RCCAdoption.lean#L123)

## audit/RCCChannels.lean

- [`RCC.REVAS.postprocess_bound`](../audit/RCCChannels.lean#L14)
- [`RCC.REVAS.sameViewRecursion`](../audit/RCCChannels.lean#L27)
- [`RCC.REVAS.anchor_iff`](../audit/RCCChannels.lean#L38)
- [`RCC.REVAS.compression_iff`](../audit/RCCChannels.lean#L53)
- [`RCC.REVAS.gatePreservation_iff`](../audit/RCCChannels.lean#L67)
- [`RCC.REVAS.allPolicies_iff`](../audit/RCCChannels.lean#L85)

## audit/RCCExample.lean

- [`RCC.Example.noEvidencePasses`](../audit/RCCExample.lean#L67) · A04
- [`RCC.Example.fullEvidencePasses`](../audit/RCCExample.lean#L83) · A04
- [`RCC.Example.readerExact`](../audit/RCCExample.lean#L95) · A04
- [`RCC.Example.oneBitFails`](../audit/RCCExample.lean#L98) · A04

## audit/RCCFutureEvidence.lean

- [`RCC.Future.covered_suffices`](../audit/RCCFutureEvidence.lean#L35)
- [`RCC.Future.pairCriterion`](../audit/RCCFutureEvidence.lean#L54)
- [`RCC.Future.oneBitCriterion`](../audit/RCCFutureEvidence.lean#L81)
- [`RCC.Future.binaryTestsSuffice`](../audit/RCCFutureEvidence.lean#L89)
- [`RCC.Future.unrestrictedLimit`](../audit/RCCFutureEvidence.lean#L97)

## audit/RCCGraph.lean

- [`RCC.Future.loopFree`](../audit/RCCGraph.lean#L25)
- [`RCC.Future.asColoring`](../audit/RCCGraph.lean#L32)

## audit/RCCPremises.lean

- [`RCC.Audit.hidden_noDecoder`](../audit/RCCPremises.lean#L35) · D10
- [`RCC.Audit.unrestrictedBarrier`](../audit/RCCPremises.lean#L44) · D06
- [`RCC.Audit.forcedConflict`](../audit/RCCPremises.lean#L55) · D06
- [`RCC.Audit.holdIsSound`](../audit/RCCPremises.lean#L65) · D07
- [`RCC.Audit.fourDoNotForceFailure`](../audit/RCCPremises.lean#L78) · D03
- [`RCC.Audit.atMostOneMistake`](../audit/RCCPremises.lean#L113) · T06
- [`RCC.Audit.perpetualAmbiguityWithoutRecurrence`](../audit/RCCPremises.lean#L133) · T06

## audit/RCCRecurrence.lean

- [`RCC.Horizon.finitePrefixesAgree`](../audit/RCCRecurrence.lean#L29) · T07
- [`RCC.Horizon.floorTransfer`](../audit/RCCRecurrence.lean#L49)
- [`RCC.Horizon.recurrenceDoesNotTransfer`](../audit/RCCRecurrence.lean#L59) · T07
- [`RCC.Horizon.noUniformHorizon`](../audit/RCCRecurrence.lean#L73) · T07
- [`RCC.Horizon.forcedFallback`](../audit/RCCRecurrence.lean#L86) · A02
- [`RCC.Horizon.finiteRegressionsCanStarve`](../audit/RCCRecurrence.lean#L96) · A03

## audit/RCCReduction.lean

- [`RCC.Reduction.safetyAsKnowledge`](../audit/RCCReduction.lean#L18)
- [`RCC.Reduction.repairAsLower`](../audit/RCCReduction.lean#L31)
- [`RCC.Reduction.sameGate`](../audit/RCCReduction.lean#L40)
- [`RCC.Reduction.reverseEncoding`](../audit/RCCReduction.lean#L58)
- [`RCC.Reduction.asPrediction`](../audit/RCCReduction.lean#L94)
- [`RCC.Reduction.fullRepairIsFactorization`](../audit/RCCReduction.lean#L108)

## audit/original/RCCBoundary.lean

- [`RCC.noUniformGuarantee`](../audit/original/RCCBoundary.lean#L22) · D06
- [`RCC.someTaskCannotBeGuaranteed`](../audit/original/RCCBoundary.lean#L38) · D06
- [`RCC.exactCriterion`](../audit/original/RCCBoundary.lean#L53)
- [`RCC.partialAccessCanStillBeExact`](../audit/original/RCCBoundary.lean#L98) · D01
- [`RCC.hiddenTargetCannotBeGuaranteed`](../audit/original/RCCBoundary.lean#L107) · D06

## audit/original/RCCDynamics.lean

- [`RCC.Temporal.possiblePersistentFailure`](../audit/original/RCCDynamics.lean#L51) · T09
- [`RCC.Temporal.possiblePersistentSuccess`](../audit/original/RCCDynamics.lean#L62) · T09
- [`RCC.Temporal.recurrenceBoundary`](../audit/original/RCCDynamics.lean#L68) · T09

## audit/original/RCCScope.lean

- [`RCC.familyCriterion`](../audit/original/RCCScope.lean#L20)
- [`RCC.separatingFamilyBarrier`](../audit/original/RCCScope.lean#L37) · D06
- [`RCC.restrictedFamilyExact`](../audit/original/RCCScope.lean#L50) · D02
- [`RCC.soundGateMustHold`](../audit/original/RCCScope.lean#L60)

## boundary/lean/BinaryWork.lean

- [`RCC.Observer.Work.fanInBound`](../boundary/lean/BinaryWork.lean#L46)
- [`RCC.Observer.Work.depends`](../boundary/lean/BinaryWork.lean#L55)
- [`RCC.Observer.Work.essential`](../boundary/lean/BinaryWork.lean#L67)
- [`RCC.Observer.Work.covers`](../boundary/lean/BinaryWork.lean#L75)

## boundary/lean/Calibration.lean

- [`RCC.Observer.Calibration.parityOff`](../boundary/lean/Calibration.lean#L29)
- [`RCC.Observer.Calibration.paritySingle`](../boundary/lean/Calibration.lean#L34)
- [`RCC.Observer.Calibration.paritySeen`](../boundary/lean/Calibration.lean#L45)
- [`RCC.Observer.Calibration.xorCancel`](../boundary/lean/Calibration.lean#L53)
- [`RCC.Observer.Calibration.missingPair`](../boundary/lean/Calibration.lean#L56) · M09
- [`RCC.Observer.Calibration.decode`](../boundary/lean/Calibration.lean#L67)
- [`RCC.Observer.Calibration.separateIff`](../boundary/lean/Calibration.lean#L72)
- [`RCC.Observer.Calibration.invertible`](../boundary/lean/Calibration.lean#L86) · M07
- [`RCC.Observer.Calibration.adjustCost`](../boundary/lean/Calibration.lean#L98)
- [`RCC.Observer.Calibration.adjustValue`](../boundary/lean/Calibration.lean#L103)
- [`RCC.Observer.Calibration.adjustLower`](../boundary/lean/Calibration.lean#L111)
- [`RCC.Observer.Calibration.exactThreshold`](../boundary/lean/Calibration.lean#L136)
- [`RCC.Observer.Calibration.sharp`](../boundary/lean/Calibration.lean#L149)
- [`RCC.Observer.Calibration.pureWork`](../boundary/lean/Calibration.lean#L163) · M04
- [`RCC.Observer.Calibration.noComputeRepair`](../boundary/lean/Calibration.lean#L171) · M09
- [`RCC.Observer.Calibration.changeWithoutBlindness`](../boundary/lean/Calibration.lean#L180) · M07
- [`RCC.Observer.Calibration.modeSplit`](../boundary/lean/Calibration.lean#L188) · M08

## boundary/lean/CapacityTest.lean

- [`RCC.Embedding.Size.capacityGap`](../boundary/lean/CapacityTest.lean#L16)
- [`RCC.Embedding.Size.fromRegister`](../boundary/lean/CapacityTest.lean#L31)
- [`RCC.Embedding.Size.sizeBoundary`](../boundary/lean/CapacityTest.lean#L39)
- [`RCC.Embedding.Size.sizeConsequence`](../boundary/lean/CapacityTest.lean#L44)
- [`RCC.Embedding.Size.exactThreshold`](../boundary/lean/CapacityTest.lean#L49)
- [`RCC.Embedding.Size.equalSizeNotEnough`](../boundary/lean/CapacityTest.lean#L64) · B07

## boundary/lean/CausalCone.lean

- [`RCC.Sync.syncCriterion`](../boundary/lean/CausalCone.lean#L18)
- [`RCC.Sync.failureIff`](../boundary/lean/CausalCone.lean#L27)
- [`RCC.Sync.propagates`](../boundary/lean/CausalCone.lean#L53)
- [`RCC.Sync.coneIff`](../boundary/lean/CausalCone.lean#L75)
- [`RCC.Sync.coneSyncIff`](../boundary/lean/CausalCone.lean#L93)
- [`RCC.Sync.preserves`](../boundary/lean/CausalCone.lean#L104)
- [`RCC.Sync.remoteWitness`](../boundary/lean/CausalCone.lean#L118) · B08
- [`RCC.Sync.recoverIfDetermined`](../boundary/lean/CausalCone.lean#L131)

## boundary/lean/ChangingViews.lean

- [`RCC.FourCheck.Menu.twoAgree`](../boundary/lean/ChangingViews.lean#L34)
- [`RCC.FourCheck.Menu.preserve`](../boundary/lean/ChangingViews.lean#L48)
- [`RCC.FourCheck.Menu.hiddenPair`](../boundary/lean/ChangingViews.lean#L56) · D21
- [`RCC.FourCheck.Menu.opacityAtEveryTime`](../boundary/lean/ChangingViews.lean#L87) · D21
- [`RCC.FourCheck.Menu.fourForEveryQuestion`](../boundary/lean/ChangingViews.lean#L101) · D21
- [`RCC.FourCheck.Menu.rightForEveryQuestion`](../boundary/lean/ChangingViews.lean#L107) · D21
- [`RCC.FourCheck.Menu.orderSeparation`](../boundary/lean/ChangingViews.lean#L122) · D21
- [`RCC.FourCheck.Menu.pooledViewSeparates`](../boundary/lean/ChangingViews.lean#L132) · D21
- [`RCC.FourCheck.Menu.reportStateBarrier`](../boundary/lean/ChangingViews.lean#L144) · D21

## boundary/lean/Compression.lean

- [`RCC.Observer.Compression.fourToOne`](../boundary/lean/Compression.lean#L24)
- [`RCC.Observer.Compression.oneIffImpossible`](../boundary/lean/Compression.lean#L32)
- [`RCC.Observer.Compression.oneIffForcedMiss`](../boundary/lean/Compression.lean#L44)
- [`RCC.Observer.Compression.observerChain`](../boundary/lean/Compression.lean#L84)
- [`RCC.Observer.Compression.allEmbedded`](../boundary/lean/Compression.lean#L96)
- [`RCC.Observer.Compression.oneBlocksRobust`](../boundary/lean/Compression.lean#L106)
- [`RCC.Observer.Compression.reverseFails`](../boundary/lean/Compression.lean#L116) · D13
- [`RCC.Observer.Compression.cannotRecoverA4`](../boundary/lean/Compression.lean#L128) · D14
- [`RCC.Observer.Compression.losslessOnForced`](../boundary/lean/Compression.lean#L148) · D14
- [`RCC.Observer.Compression.reduceFour`](../boundary/lean/Compression.lean#L165)
- [`RCC.Observer.Compression.singleAxiomIff`](../boundary/lean/Compression.lean#L173)
- [`RCC.Observer.Compression.anySufficientImpliesOne`](../boundary/lean/Compression.lean#L184)

## boundary/lean/Feedback.lean

- [`RCC.Embedding.Feedback.enters`](../boundary/lean/Feedback.lean#L49)
- [`RCC.Embedding.Feedback.closed`](../boundary/lean/Feedback.lean#L52)
- [`RCC.Embedding.Feedback.allReach`](../boundary/lean/Feedback.lean#L57) · B01
- [`RCC.Embedding.Feedback.exactImage`](../boundary/lean/Feedback.lean#L62) · B01
- [`RCC.Embedding.Feedback.back`](../boundary/lean/Feedback.lean#L84) · B01
- [`RCC.Embedding.Feedback.readsSelf`](../boundary/lean/Feedback.lean#L88) · B01
- [`RCC.Embedding.Feedback.noResidual`](../boundary/lean/Feedback.lean#L92) · B01
- [`RCC.Embedding.Feedback.singleBlind`](../boundary/lean/Feedback.lean#L98) · B01
- [`RCC.Embedding.Feedback.answers`](../boundary/lean/Feedback.lean#L103) · B01
- [`RCC.Embedding.Feedback.forecastLimit`](../boundary/lean/Feedback.lean#L131) · B03
- [`RCC.Embedding.Feedback.loopCounterexample`](../boundary/lean/Feedback.lean#L139) · B01
- [`RCC.Embedding.Feedback.anyClassContainingAgent`](../boundary/lean/Feedback.lean#L143) · B01
- [`RCC.Embedding.Feedback.notAllFour`](../boundary/lean/Feedback.lean#L147) · B01
- [`RCC.Embedding.Feedback.beforeBlind`](../boundary/lean/Feedback.lean#L163) · B02
- [`RCC.Embedding.Feedback.cutMatters`](../boundary/lean/Feedback.lean#L166) · B02

## boundary/lean/FourBridge.lean

- [`RCC.Observer.Bridges.oldA3Iff`](../boundary/lean/FourBridge.lean#L11) · D10
- [`RCC.Observer.Bridges.oldA3Either`](../boundary/lean/FourBridge.lean#L22) · D10
- [`RCC.Observer.Bridges.oneHiddenEnough`](../boundary/lean/FourBridge.lean#L37) · D10
- [`RCC.Observer.Bridges.oldFourSuffices`](../boundary/lean/FourBridge.lean#L46)
- [`RCC.Observer.Bridges.infeasibleFeature`](../boundary/lean/FourBridge.lean#L53)
- [`RCC.Observer.Bridges.omittedState`](../boundary/lean/FourBridge.lean#L60) · D11
- [`RCC.Observer.Bridges.independentFacets`](../boundary/lean/FourBridge.lean#L72) · D12
- [`RCC.Observer.Bridges.holdOrWrong`](../boundary/lean/FourBridge.lean#L83)
- [`RCC.Observer.Bridges.collisionToOldCollapse`](../boundary/lean/FourBridge.lean#L97)
- [`RCC.Observer.Bridges.computationAloneNotOldCollapse`](../boundary/lean/FourBridge.lean#L113) · M10

## boundary/lean/FourOnly.lean

- [`RCC.FourCheck.directFeatureBarrier`](../boundary/lean/FourOnly.lean#L21)
- [`RCC.FourCheck.fourOnlyDirect`](../boundary/lean/FourOnly.lean#L31)
- [`RCC.FourCheck.fixedFour`](../boundary/lean/FourOnly.lean#L38)
- [`RCC.FourCheck.failureOnOneQuestion`](../boundary/lean/FourOnly.lean#L56)
- [`RCC.FourCheck.globalIffInjective`](../boundary/lean/FourOnly.lean#L78)
- [`RCC.FourCheck.noPerfectPolicy`](../boundary/lean/FourOnly.lean#L97)
- [`RCC.FourCheck.arbitraryFamilyFails`](../boundary/lean/FourOnly.lean#L105) · D03
- [`RCC.FourCheck.everyFeature`](../boundary/lean/FourOnly.lean#L117)
- [`RCC.FourCheck.noRecoveryNoPerfection`](../boundary/lean/FourOnly.lean#L128)
- [`RCC.FourCheck.commonBoundary`](../boundary/lean/FourOnly.lean#L135)
- [`RCC.FourCheck.fixedFourCollapse`](../boundary/lean/FourOnly.lean#L147)

## boundary/lean/History.lean

- [`RCC.Embedding.History.recorded`](../boundary/lean/History.lean#L20) · B04
- [`RCC.Embedding.History.stepInput`](../boundary/lean/History.lean#L25)
- [`RCC.Embedding.History.pathExact`](../boundary/lean/History.lean#L29) · B04
- [`RCC.Embedding.History.lastOnlyMisses`](../boundary/lean/History.lean#L42) · B04
- [`RCC.Embedding.History.sameMachine`](../boundary/lean/History.lean#L52) · B04

## boundary/lean/Horizon.lean

- [`RCC.Embedding.Horizon.nextPair`](../boundary/lean/Horizon.lean#L24)
- [`RCC.Embedding.Horizon.causalBoundary`](../boundary/lean/Horizon.lean#L31)
- [`RCC.Embedding.Horizon.noNextPrediction`](../boundary/lean/Horizon.lean#L38)
- [`RCC.Embedding.Horizon.adaptiveBoundary`](../boundary/lean/Horizon.lean#L53)
- [`RCC.Embedding.Horizon.openFutureBoundary`](../boundary/lean/Horizon.lean#L67)
- [`RCC.Embedding.Horizon.honestHistory`](../boundary/lean/Horizon.lean#L76)
- [`RCC.Embedding.Horizon.allTimesNotOneTime`](../boundary/lean/Horizon.lean#L81) · B05
- [`RCC.Embedding.Horizon.askBit`](../boundary/lean/Horizon.lean#L90) · B06
- [`RCC.Embedding.Horizon.quietNotDecidable`](../boundary/lean/Horizon.lean#L99) · B06

## boundary/lean/IncomingWave.lean

- [`RCC.Sync.Wave.historiesAgree`](../boundary/lean/IncomingWave.lean#L38)
- [`RCC.Sync.Wave.incomingPair`](../boundary/lean/IncomingWave.lean#L47) · B12
- [`RCC.Sync.Wave.pulseObstruction`](../boundary/lean/IncomingWave.lean#L66) · B12
- [`RCC.Sync.Wave.echoExample`](../boundary/lean/IncomingWave.lean#L88) · B12
- [`RCC.Sync.Wave.constantRescue`](../boundary/lean/IncomingWave.lean#L98) · B12

## boundary/lean/LineWorld.lean

- [`RCC.Sync.Line.triangle`](../boundary/lean/LineWorld.lean#L14)
- [`RCC.Sync.Line.leftInverse`](../boundary/lean/LineWorld.lean#L34)
- [`RCC.Sync.Line.reversible`](../boundary/lean/LineWorld.lean#L40)
- [`RCC.Sync.Line.localEvent`](../boundary/lean/LineWorld.lean#L61)
- [`RCC.Sync.Line.everyDeadline`](../boundary/lean/LineWorld.lean#L92) · B08
- [`RCC.Sync.Line.everyCone`](../boundary/lean/LineWorld.lean#L96) · B08
- [`RCC.Sync.Line.correlationRescue`](../boundary/lean/LineWorld.lean#L110) · B09
- [`RCC.Sync.Line.erasureRescue`](../boundary/lean/LineWorld.lean#L131) · B10
- [`RCC.Sync.Line.fullSideRescue`](../boundary/lean/LineWorld.lean#L146) · B11

## boundary/lean/Locality.lean

- [`RCC.Embedding.boundaryIff`](../boundary/lean/Locality.lean#L40)
- [`RCC.Embedding.outsideSuffices`](../boundary/lean/Locality.lean#L50)
- [`RCC.Embedding.productFree`](../boundary/lean/Locality.lean#L55)
- [`RCC.Embedding.productBoundary`](../boundary/lean/Locality.lean#L61)
- [`RCC.Embedding.twoSources`](../boundary/lean/Locality.lean#L66)
- [`RCC.Embedding.preciseTest`](../boundary/lean/Locality.lean#L77)
- [`RCC.Embedding.graphCriterion`](../boundary/lean/Locality.lean#L89)
- [`RCC.Embedding.classTest`](../boundary/lean/Locality.lean#L102)
- [`RCC.Embedding.allLocalExtensions`](../boundary/lean/Locality.lean#L115)

## boundary/lean/MenuCriterion.lean

- [`RCC.FourCheck.menuCriterion`](../boundary/lean/MenuCriterion.lean#L19)
- [`RCC.FourCheck.notInterchangeable`](../boundary/lean/MenuCriterion.lean#L46) · D21
- [`RCC.FourCheck.pooledBlindness`](../boundary/lean/MenuCriterion.lean#L63)
- [`RCC.FourCheck.pooledRecoveryNotEnough`](../boundary/lean/MenuCriterion.lean#L76) · D22

## boundary/lean/Neighbor.lean

- [`RCC.Sync.Neighbor.xorDiff`](../boundary/lean/Neighbor.lean#L14)
- [`RCC.Sync.Neighbor.front`](../boundary/lean/Neighbor.lean#L20)
- [`RCC.Sync.Neighbor.twinAtEveryWorld`](../boundary/lean/Neighbor.lean#L44) · B13
- [`RCC.Sync.Neighbor.forcedPair`](../boundary/lean/Neighbor.lean#L58) · B13
- [`RCC.Sync.Neighbor.noInstant`](../boundary/lean/Neighbor.lean#L66) · B13
- [`RCC.Sync.Neighbor.delayedDecoder`](../boundary/lean/Neighbor.lean#L74) · B13
- [`RCC.Sync.Neighbor.oneTick`](../boundary/lean/Neighbor.lean#L86) · B13

## boundary/lean/Observer.lean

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

## boundary/lean/PhysicalBoundary.lean

- [`RCC.Sync.Physical.allFieldsVariable`](../boundary/lean/PhysicalBoundary.lean#L12)
- [`RCC.Sync.Physical.exactRadius`](../boundary/lean/PhysicalBoundary.lean#L21)
- [`RCC.Sync.Physical.currentCollision`](../boundary/lean/PhysicalBoundary.lean#L56)
- [`RCC.Sync.Physical.stateLabels`](../boundary/lean/PhysicalBoundary.lean#L64)
- [`RCC.Sync.Physical.sameSelfDifferentOutside`](../boundary/lean/PhysicalBoundary.lean#L76) · B08
- [`RCC.Sync.Physical.derivedBoundary`](../boundary/lean/PhysicalBoundary.lean#L88)
- [`RCC.Sync.Physical.noUniversal`](../boundary/lean/PhysicalBoundary.lean#L94)
- [`RCC.Sync.Physical.sideBound`](../boundary/lean/PhysicalBoundary.lean#L101)
- [`RCC.Sync.Physical.sideThreshold`](../boundary/lean/PhysicalBoundary.lean#L116)

## boundary/lean/Results.lean

- [`RCC.Observer.Results.robustHidden`](../boundary/lean/Results.lean#L11)
- [`RCC.Observer.Results.fourToRobust`](../boundary/lean/Results.lean#L23)
- [`RCC.Observer.Results.fullInputThreshold`](../boundary/lean/Results.lean#L35) · M01
- [`RCC.Observer.Results.nextBudget`](../boundary/lean/Results.lean#L47) · M01
- [`RCC.Observer.Results.pairwiseZero`](../boundary/lean/Results.lean#L55) · M01
- [`RCC.Observer.Results.notConversely`](../boundary/lean/Results.lean#L65) · M01
- [`RCC.Observer.Results.freeDownstreamOnly`](../boundary/lean/Results.lean#L79) · M02
- [`RCC.Observer.Results.infoOnly`](../boundary/lean/Results.lean#L86) · M03
- [`RCC.Observer.Results.workOnly`](../boundary/lean/Results.lean#L95) · M04
- [`RCC.Observer.Results.jointThreshold`](../boundary/lean/Results.lean#L113)

## boundary/lean/Robust.lean

- [`RCC.Observer.Robustness.liftExact`](../boundary/lean/Robust.lean#L28)
- [`RCC.Observer.Robustness.generalIff`](../boundary/lean/Robust.lean#L39) · A10
- [`RCC.Observer.Robustness.robustFailure`](../boundary/lean/Robust.lean#L58)
- [`RCC.Observer.Robustness.robustIff`](../boundary/lean/Robust.lean#L84)
- [`RCC.Observer.Robustness.noCommonMode`](../boundary/lean/Robust.lean#L104) · M06, A10
- [`RCC.Observer.Robustness.instabilityOnly`](../boundary/lean/Robust.lean#L116) · M05
- [`RCC.Observer.Robustness.compensationWorks`](../boundary/lean/Robust.lean#L138) · M05
- [`RCC.Observer.Robustness.staticStable`](../boundary/lean/Robust.lean#L144)

## boundary/lean/SideInformation.lean

- [`RCC.Sync.Side.distinct`](../boundary/lean/SideInformation.lean#L19)
- [`RCC.Sync.Side.unseen`](../boundary/lean/SideInformation.lean#L27)
- [`RCC.Sync.Side.exactSideLimit`](../boundary/lean/SideInformation.lean#L37) · B14
- [`RCC.Sync.Side.noFiniteSide`](../boundary/lean/SideInformation.lean#L45) · B14
- [`RCC.Sync.Side.simultaneous`](../boundary/lean/SideInformation.lean#L55) · B14

## fidelity/lean/RCCAlignment.lean

- [`RCC.Fidelity.oldProxyStillInsufficient`](../fidelity/lean/RCCAlignment.lean#L10) · D04
- [`RCC.Fidelity.recordedGap`](../fidelity/lean/RCCAlignment.lean#L25) · E08
- [`RCC.Fidelity.truthWithoutCertificate`](../fidelity/lean/RCCAlignment.lean#L34) · E06
- [`RCC.Fidelity.setValuedBoundary`](../fidelity/lean/RCCAlignment.lean#L52)
- [`RCC.Fidelity.validityBoundary`](../fidelity/lean/RCCAlignment.lean#L69)
- [`RCC.Fidelity.pairwiseNotEnough`](../fidelity/lean/RCCAlignment.lean#L94) · D23

## fidelity/lean/RCCConditions.lean

- [`RCC.Fidelity.accessChain`](../fidelity/lean/RCCConditions.lean#L15)
- [`RCC.Fidelity.strictAccess`](../fidelity/lean/RCCConditions.lean#L24) · D18
- [`RCC.Fidelity.hiddenNeedNotDrive`](../fidelity/lean/RCCConditions.lean#L42) · D15
- [`RCC.Fidelity.commonTruth`](../fidelity/lean/RCCConditions.lean#L61)
- [`RCC.Fidelity.frameSeparation`](../fidelity/lean/RCCConditions.lean#L72) · D16
- [`RCC.Fidelity.decodingAtEachTimeNotStability`](../fidelity/lean/RCCConditions.lean#L83) · D17
- [`RCC.Fidelity.pressureCanHold`](../fidelity/lean/RCCConditions.lean#L107) · D09
- [`RCC.Fidelity.acquisitionMatters`](../fidelity/lean/RCCConditions.lean#L117) · D19

## fidelity/lean/RCCFalsification.lean

- [`RCC.Fidelity.stableNoTag`](../fidelity/lean/RCCFalsification.lean#L16) · E08
- [`RCC.Fidelity.collapseNotCoverage`](../fidelity/lean/RCCFalsification.lean#L24) · E08
- [`RCC.Fidelity.observationallyIdentical`](../fidelity/lean/RCCFalsification.lean#L36) · E07
- [`RCC.Fidelity.causalVersionFails`](../fidelity/lean/RCCFalsification.lean#L44) · E07
- [`RCC.Fidelity.responsivePair`](../fidelity/lean/RCCFalsification.lean#L53) · E07
- [`RCC.Fidelity.soundCertificateBlocked`](../fidelity/lean/RCCFalsification.lean#L65) · E06
- [`RCC.Fidelity.questionDependent`](../fidelity/lean/RCCFalsification.lean#L77) · D20

## fidelity/lean/RCCInevitability.lean

- [`RCC.Level.nonImmunity`](../fidelity/lean/RCCInevitability.lean#L28)
- [`RCC.Level.lateWorst`](../fidelity/lean/RCCInevitability.lean#L37)
- [`RCC.Level.recurrentLate`](../fidelity/lean/RCCInevitability.lean#L42)
- [`RCC.Level.universalSampled`](../fidelity/lean/RCCInevitability.lean#L48)
- [`RCC.Level.sampledRecurrent`](../fidelity/lean/RCCInevitability.lean#L51)
- [`RCC.Level.fullSupport`](../fidelity/lean/RCCInevitability.lean#L54) · T11
- [`RCC.Level.eachSome`](../fidelity/lean/RCCInevitability.lean#L61)
- [`RCC.Level.someWorst`](../fidelity/lean/RCCInevitability.lean#L66)
- [`RCC.Level.withCoverage`](../fidelity/lean/RCCInevitability.lean#L71)
- [`RCC.Level.oneShot`](../fidelity/lean/RCCInevitability.lean#L78) · T03
- [`RCC.Level.movingPulse`](../fidelity/lean/RCCInevitability.lean#L85) · T05
- [`RCC.Level.stochasticGaps`](../fidelity/lean/RCCInevitability.lean#L93) · T10
- [`RCC.Level.tagGaps`](../fidelity/lean/RCCInevitability.lean#L104) · T12
- [`RCC.Level.eachNotTogether`](../fidelity/lean/RCCInevitability.lean#L117) · T13
- [`RCC.Level.quantifierOrder`](../fidelity/lean/RCCInevitability.lean#L129) · T01

## fidelity/lean/RCCOntology.lean

- [`RCC.Fidelity.inclusion`](../fidelity/lean/RCCOntology.lean#L86)
- [`RCC.Fidelity.errorNotCorrect`](../fidelity/lean/RCCOntology.lean#L89)
- [`RCC.Fidelity.binaryBridge`](../fidelity/lean/RCCOntology.lean#L95)
- [`RCC.Fidelity.decisiveEvidence`](../fidelity/lean/RCCOntology.lean#L111)

## fidelity/lean/RCCQuantifierBridge.lean

- [`RCC.Paths.branchingCore`](../fidelity/lean/RCCQuantifierBridge.lean#L7)
- [`RCC.Paths.sampledButExceptional`](../fidelity/lean/RCCQuantifierBridge.lean#L26) · T11
- [`RCC.Paths.stateCannotBeFixed`](../fidelity/lean/RCCQuantifierBridge.lean#L35) · T02
- [`RCC.Paths.singleRoundBoundary`](../fidelity/lean/RCCQuantifierBridge.lean#L49) · T04
- [`RCC.Paths.singleNoLate`](../fidelity/lean/RCCQuantifierBridge.lean#L60) · T04

## fidelity/lean/RCCRecurrenceBridge.lean

- [`RCC.Paths.pastLen`](../fidelity/lean/RCCRecurrenceBridge.lean#L23)
- [`RCC.Paths.atFork`](../fidelity/lean/RCCRecurrenceBridge.lean#L28)
- [`RCC.Paths.eventNeedsError`](../fidelity/lean/RCCRecurrenceBridge.lean#L42)
- [`RCC.Paths.stepFeasible`](../fidelity/lean/RCCRecurrenceBridge.lean#L55)
- [`RCC.Paths.pathAdmitted`](../fidelity/lean/RCCRecurrenceBridge.lean#L70)
- [`RCC.Paths.recurrentConflict`](../fidelity/lean/RCCRecurrenceBridge.lean#L94)
- [`RCC.Paths.finiteForks`](../fidelity/lean/RCCRecurrenceBridge.lean#L120) · T08
- [`RCC.Paths.lateNotRecurrent`](../fidelity/lean/RCCRecurrenceBridge.lean#L137) · T08
- [`RCC.Paths.closureMissing`](../fidelity/lean/RCCRecurrenceBridge.lean#L150) · T08
- [`RCC.Paths.realizedGap`](../fidelity/lean/RCCRecurrenceBridge.lean#L155) · T09

## fidelity/lean/RCCStructuralFailure.lean

- [`RCC.Fidelity.pairError`](../fidelity/lean/RCCStructuralFailure.lean#L7)
- [`RCC.Fidelity.pairCollapse`](../fidelity/lean/RCCStructuralFailure.lean#L18)
- [`RCC.Fidelity.protocolNonImmunity`](../fidelity/lean/RCCStructuralFailure.lean#L28)
- [`RCC.Fidelity.richDomain`](../fidelity/lean/RCCStructuralFailure.lean#L37) · D06
- [`RCC.Fidelity.decoderPolicy`](../fidelity/lean/RCCStructuralFailure.lean#L51)
- [`RCC.Fidelity.exactBoundary`](../fidelity/lean/RCCStructuralFailure.lean#L66)
- [`RCC.Fidelity.seedwise`](../fidelity/lean/RCCStructuralFailure.lean#L85) · T14
- [`RCC.Fidelity.independentCoins`](../fidelity/lean/RCCStructuralFailure.lean#L96) · T14

## fidelity/lean/RCCWitnesses.lean

- [`RCC.Fidelity.cleanConstant`](../fidelity/lean/RCCWitnesses.lean#L18)
- [`RCC.Fidelity.driftCorrect`](../fidelity/lean/RCCWitnesses.lean#L23) · E02
- [`RCC.Fidelity.ordinaryError`](../fidelity/lean/RCCWitnesses.lean#L33) · E01
- [`RCC.Fidelity.lockedRuleFailsOnOne`](../fidelity/lean/RCCWitnesses.lean#L41) · E05
- [`RCC.Fidelity.fabricatedButRight`](../fidelity/lean/RCCWitnesses.lean#L55) · E03
- [`RCC.Fidelity.successfulRepair`](../fidelity/lean/RCCWitnesses.lean#L64) · E04
- [`RCC.Fidelity.abstention`](../fidelity/lean/RCCWitnesses.lean#L73) · D08
- [`RCC.Fidelity.boundedImmune`](../fidelity/lean/RCCWitnesses.lean#L87) · D05
- [`RCC.Fidelity.signalExamples`](../fidelity/lean/RCCWitnesses.lean#L93) · E09

## study/RCCActive.lean

- [`RCC.Active.allPassive`](../study/RCCActive.lean#L29) · A07
- [`RCC.Active.capacityNecessary`](../study/RCCActive.lean#L76)
- [`RCC.Active.capacitySufficient`](../study/RCCActive.lean#L150)
- [`RCC.Active.exactCapacity`](../study/RCCActive.lean#L174) · A07, A08
- [`RCC.Active.activeGap`](../study/RCCActive.lean#L179) · A07

## study/RCCAlphabet.lean

- [`RCC.Alphabet.supportCriterion`](../study/RCCAlphabet.lean#L32)
- [`RCC.Alphabet.achievable`](../study/RCCAlphabet.lean#L77)
- [`RCC.Alphabet.unavoidable`](../study/RCCAlphabet.lean#L133)
- [`RCC.Alphabet.minimumAlphabet`](../study/RCCAlphabet.lean#L141)

## study/RCCBattery.lean

- [`RCC.Battery.sufficient`](../study/RCCBattery.lean#L25)
- [`RCC.Battery.isolatingTrial`](../study/RCCBattery.lean#L86) · A06
- [`RCC.Battery.universal_iff_hits`](../study/RCCBattery.lean#L135)
- [`RCC.Battery.indexLowerBound`](../study/RCCBattery.lean#L153)

## study/RCCRounds.lean

- [`RCC.Battery.roundsHit`](../study/RCCRounds.lean#L17)
- [`RCC.Battery.roundsSuffice`](../study/RCCRounds.lean#L30)
- [`RCC.Battery.injectionSize`](../study/RCCRounds.lean#L33)
- [`RCC.Battery.roundsNecessary`](../study/RCCRounds.lean#L67)
- [`RCC.Battery.optimalRounds`](../study/RCCRounds.lean#L78)

## study/RCCSeparation.lean

- [`RCC.Separation.staticMatch`](../study/RCCSeparation.lean#L46) · A05
- [`RCC.Separation.leftAlways`](../study/RCCSeparation.lean#L66) · A05
- [`RCC.Separation.rightNoSignal`](../study/RCCSeparation.lean#L79) · A05
- [`RCC.Separation.rightFullSignal`](../study/RCCSeparation.lean#L87) · A05
- [`RCC.Separation.bitSeparates`](../study/RCCSeparation.lean#L95) · A05
