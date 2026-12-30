# Lean theorem and lemma index

[Every explicit declaration, source SHA and axiom set](logs/lean/INDEX.json) · [Kernel audit](logs/lean/AxCheck.log) · [Checked types, new + Local + Moving](logs/lean/Types.log)


## New in this working package (98)

### proof/BinaryCore.lean

- [Adaptive.leaf](proof/BinaryCore.lean#L28)
- [Adaptive.lift](proof/BinaryCore.lean#L49)
- [Adaptive.one](proof/BinaryCore.lean#L69)
- [Adaptive.binary](proof/BinaryCore.lean#L86)
- [Adaptive.bound](proof/BinaryCore.lean#L105)

### proof/Controller.lean

- [Adaptive.readSame](proof/Controller.lean#L11)
- [Adaptive.policy](proof/Controller.lean#L33)
- [Adaptive.test](proof/Controller.lean#L68)
- [Adaptive.behavioralCore](proof/Controller.lean#L75)
- [Adaptive.optimal](proof/Controller.lean#L81)
- [Burst.different](proof/Controller.lean#L103)

### proof/Coupled.lean

- [Coupled.shorter](proof/Coupled.lean#L8)
- [Coupled.clash](proof/Coupled.lean#L21)
- [Coupled.mem](proof/Coupled.lean#L53)
- [Coupled.plays](proof/Coupled.lean#L58)
- [Coupled.commonReads](proof/Coupled.lean#L67)
- [Coupled.separated](proof/Coupled.lean#L77)
- [Coupled.exact](proof/Coupled.lean#L87)

### proof/Drift.lean

- [DriftBits.canRead](proof/Drift.lean#L23)
- [DriftBits.atMostOne](proof/Drift.lean#L28)
- [DriftBits.existsPath](proof/Drift.lean#L33)
- [DriftBits.lengthBound](proof/Drift.lean#L41)
- [DriftBits.collide](proof/Drift.lean#L50)
- [DriftBits.common](proof/Drift.lean#L74)
- [DriftBits.height](proof/Drift.lean#L86)
- [DriftBits.errorBound](proof/Drift.lean#L99)
- [DriftBits.decode](proof/Drift.lean#L117)
- [DriftBits.thresholdIff](proof/Drift.lean#L130)

### proof/Length.lean

- [Dialogue.fixedUpper](proof/Length.lean#L11)
- [Dialogue.empty](proof/Length.lean#L16)
- [Dialogue.forcedContinue](proof/Length.lean#L24)
- [Dialogue.forceInterval](proof/Length.lean#L39)
- [Dialogue.fixedWidth](proof/Length.lean#L71)
- [Dialogue.flexible](proof/Length.lean#L98)
- [Dialogue.static](proof/Length.lean#L111)

### proof/LiveSharp.lean

- [Dialogue.enough](proof/LiveSharp.lean#L18)
- [Dialogue.miss](proof/LiveSharp.lean#L28)
- [Dialogue.subGood](proof/LiveSharp.lean#L52)
- [Dialogue.shift](proof/LiveSharp.lean#L58)
- [Dialogue.continuation](proof/LiveSharp.lean#L73)
- [Dialogue.interval](proof/LiveSharp.lean#L89)
- [Dialogue.lowerBound](proof/LiveSharp.lean#L122)
- [Dialogue.exactWidth](proof/LiveSharp.lean#L141)

### proof/Menu.lean

- [DesignCuts.small](proof/Menu.lean#L23)
- [DesignCuts.obstruction](proof/Menu.lean#L42)
- [DesignCuts.modeIff](proof/Menu.lean#L78)
- [DesignCuts.sharp](proof/Menu.lean#L95)
- [DesignCuts.forever](proof/Menu.lean#L109)

### proof/Optional.lean

- [Dialogue.link](proof/Optional.lean#L20)
- [Dialogue.start](proof/Optional.lean#L22)
- [Dialogue.unfoldStep](proof/Optional.lean#L32)
- [Dialogue.either](proof/Optional.lean#L62)
- [Dialogue.atom](proof/Optional.lean#L72)
- [Dialogue.last](proof/Optional.lean#L80)
- [Dialogue.upper](proof/Optional.lean#L92)
- [Dialogue.universalUpper](proof/Optional.lean#L107)

### proof/Pair.lean

- [CommonDeadline.len](proof/Pair.lean#L22)
- [CommonDeadline.sameHead](proof/Pair.lean#L27)
- [CommonDeadline.necessary](proof/Pair.lean#L42)
- [CommonDeadline.sufficient](proof/Pair.lean#L65)
- [CommonDeadline.pairIff](proof/Pair.lean#L128)

### proof/Pulses.lean

- [Five.prefixAgree](proof/Pulses.lean#L24)
- [Five.sharedPrefix](proof/Pulses.lean#L29)
- [Five.limitLane](proof/Pulses.lean#L43)
- [Five.upperBound](proof/Pulses.lean#L52)
- [Five.frontLen](proof/Pulses.lean#L71)
- [Five.frontCovers](proof/Pulses.lean#L73)
- [Five.exactCapacity](proof/Pulses.lean#L80)
- [Five.tax](proof/Pulses.lean#L97)

### proof/Separation.lean

- [Correlation.tick](proof/Separation.lean#L6)
- [Correlation.marginals](proof/Separation.lean#L12)
- [Correlation.easy](proof/Separation.lean#L16)
- [Correlation.hard](proof/Separation.lean#L27)
- [Correlation.gap](proof/Separation.lean#L45)
- [Feedback.rising](proof/Separation.lean#L56)
- [Feedback.privateSafe](proof/Separation.lean#L62)
- [Feedback.sharedIff](proof/Separation.lean#L73)
- [Feedback.reversal](proof/Separation.lean#L93)

### proof/Sharp.lean

- [Adaptive.atSite](proof/Sharp.lean#L12)
- [Adaptive.fullBlock](proof/Sharp.lean#L25)
- [Adaptive.allNeeded](proof/Sharp.lean#L61)
- [Adaptive.lower](proof/Sharp.lean#L69)
- [Adaptive.sharpDepth](proof/Sharp.lean#L86)

### proof/Thresholds.lean

- [Rates.beforeIff](proof/Thresholds.lean#L16)
- [Rates.clockSplit](proof/Thresholds.lean#L21)
- [Rates.taxLaw](proof/Thresholds.lean#L37)
- [Rates.constantIff](proof/Thresholds.lean#L49)
- [Rates.steadyMax](proof/Thresholds.lean#L62)
- [Rates.repairIff](proof/Thresholds.lean#L90)
- [Rates.rescue](proof/Thresholds.lean#L98)
- [Rates.demo](proof/Thresholds.lean#L116)

### proof/UnifiedRates.lean

- [FiveRates.unroll](proof/UnifiedRates.lean#L28)
- [FiveRates.frontier](proof/UnifiedRates.lean#L53)
- [FiveRates.twoWitness](proof/UnifiedRates.lean#L82)
- [FiveRates.steadySum](proof/UnifiedRates.lean#L94)
- [FiveRates.paceMono](proof/UnifiedRates.lean#L103)
- [FiveRates.downward](proof/UnifiedRates.lean#L114)
- [FiveRates.maximum](proof/UnifiedRates.lean#L123)

## Local + Moving (count Local only once) (31)

### base/Adaptive.lean

- [MovingSuite.same](base/Adaptive.lean#L7)
- [MovingSuite.good](base/Adaptive.lean#L11)
- [MovingSuite.bitEq](base/Adaptive.lean#L19)
- [MovingSuite.repeatTrace](base/Adaptive.lean#L29)
- [MovingSuite.matched](base/Adaptive.lean#L43)
- [MovingSuite.adaptiveLower](base/Adaptive.lean#L57)
- [MovingSuite.loses](base/Adaptive.lean#L78)
- [MovingSuite.deletionLower](base/Adaptive.lean#L84)

### base/BridgeLive.lean

- [BridgeLive.mono](base/BridgeLive.lean#L19)
- [BridgeLive.movingTransfer](base/BridgeLive.lean#L28)
- [BridgeLive.freeze](base/BridgeLive.lean#L47)

### base/Local.lean

- [LocalControl.blind](base/Local.lean#L15)
- [LocalControl.stepIff](base/Local.lean#L38)
- [LocalControl.controlIff](base/Local.lean#L59)
- [LocalControl.distributedTransfer](base/Local.lean#L79)
- [LocalControl.incomplete](base/Local.lean#L97)
- [LocalControl.zero](base/Local.lean#L101)
- [LocalControl.xorCost](base/Local.lean#L103)
- [LocalControl.base](base/Local.lean#L138)
- [LocalControl.splitCost](base/Local.lean#L148)
- [LocalControl.threshold](base/Local.lean#L205)
- [LocalControl.alwaysHidden](base/Local.lean#L224)
- [LocalControl.exactRelation](base/Local.lean#L239)

### base/Moving.lean

- [Moving.dynamicIff](base/Moving.lean#L44)
- [Moving.trap](base/Moving.lean#L80)
- [Moving.flipWorks](base/Moving.lean#L108)
- [Moving.mixedImpossible](base/Moving.lean#L132)
- [Moving.noBudget](base/Moving.lean#L150)

### base/Unbounded.lean

- [Moving.wfIff](base/Unbounded.lean#L4)
- [Moving.recurringIff](base/Unbounded.lean#L45)
- [Moving.noTerminating](base/Unbounded.lean#L75)

## Remaining imported declarations (615)

### base/Actuation.lean

- [Drain.Queue.lock](base/Actuation.lean#L17)
- [Drain.Queue.terminal](base/Actuation.lean#L25)
- [Drain.Queue.adds](base/Actuation.lean#L33)
- [Drain.Queue.prepend](base/Actuation.lean#L36)
- [Drain.Queue.length](base/Actuation.lean#L65)
- [Drain.Queue.executes](base/Actuation.lean#L70)
- [Drain.Queue.emit](base/Actuation.lean#L98)
- [Drain.Queue.machineLaw](base/Actuation.lean#L113)

### base/Alignment.lean

- [JointCell.privateCell](base/Alignment.lean#L14)
- [JointCell.cell](base/Alignment.lean#L50)
- [JointCell.robust](base/Alignment.lean#L70)
- [JointCell.aligned](base/Alignment.lean#L99)
- [JointCell.sameStats](base/Alignment.lean#L105)
- [JointCell.separated](base/Alignment.lean#L116)

### base/AuditLive7.lean

- [LiveAudit7.total](base/AuditLive7.lean#L16)
- [LiveAudit7.totalIff](base/AuditLive7.lean#L21)
- [LiveAudit7.realized](base/AuditLive7.lean#L33)
- [LiveAudit7.rejectSilence](base/AuditLive7.lean#L42)
- [LiveAudit7.bind](base/AuditLive7.lean#L52)
- [LiveAudit7.noBinding](base/AuditLive7.lean#L67)

### base/Authority.lean

- [Authority.Plant.halts](base/Authority.lean#L35)
- [Authority.Plant.exactStructure](base/Authority.lean#L64)

### base/Balance.lean

- [Reveal.Delay.step](base/Balance.lean#L4)
- [Reveal.Delay.convex](base/Balance.lean#L7)
- [Reveal.Delay.line](base/Balance.lean#L13)
- [Reveal.Delay.reserve](base/Balance.lean#L32)
- [Reveal.Delay.sizeCons](base/Balance.lean#L41)
- [Reveal.Delay.bound](base/Balance.lean#L44)
- [Reveal.Delay.addSum](base/Balance.lean#L52)
- [Reveal.Delay.repSum](base/Balance.lean#L58)
- [Reveal.Delay.optimalSize](base/Balance.lean#L64)
- [Reveal.Delay.optimalBill](base/Balance.lean#L72)
- [Reveal.Delay.minimal](base/Balance.lean#L78)
- [Reveal.Delay.exactCode](base/Balance.lean#L94)

### base/BoundaryResults.lean

- [Drift.price](base/BoundaryResults.lean#L8)
- [Drift.escape](base/BoundaryResults.lean#L20)
- [Drift.threeCuts](base/BoundaryResults.lean#L34)
- [Drift.periodicUp](base/BoundaryResults.lean#L41)
- [Drift.periodicOpen](base/BoundaryResults.lean#L45)
- [Drift.periodicSlack](base/BoundaryResults.lean#L50)
- [Drift.coexist](base/BoundaryResults.lean#L59)
- [Drift.rapidStops](base/BoundaryResults.lean#L74)
- [Drift.numeric](base/BoundaryResults.lean#L88)
- [Drift.lockExample](base/BoundaryResults.lean#L98)

### base/Bounds7.lean

- [Upgrade.essential](base/Bounds7.lean#L9)
- [Upgrade.monotone](base/Bounds7.lean#L32)
- [Upgrade.shorter](base/Bounds7.lean#L37)
- [Upgrade.uniformFail](base/Bounds7.lean#L46)
- [Upgrade.compact](base/Bounds7.lean#L67)
- [Upgrade.timerNoBasis](base/Bounds7.lean#L88)
- [Upgrade.localShift](base/Bounds7.lean#L92)
- [Upgrade.lossIff](base/Bounds7.lean#L99)
- [Upgrade.localNotGlobal](base/Bounds7.lean#L114)
- [Upgrade.silent](base/Bounds7.lean#L124)

### base/Bridge.lean

- [JointBridge.blindWords](base/Bridge.lean#L11)
- [JointBridge.seenWords](base/Bridge.lean#L18)
- [JointBridge.physicalStop](base/Bridge.lean#L28)
- [JointBridge.physicalRate](base/Bridge.lean#L35)
- [JointBridge.physicalWindow](base/Bridge.lean#L40)
- [JointBridge.physicalMenu](base/Bridge.lean#L46)
- [JointBridge.prepIff](base/Bridge.lean#L75)
- [JointBridge.demo](base/Bridge.lean#L99)
- [JointBridge.repairWindow](base/Bridge.lean#L116)
- [JointSystem.atEveryInterruption](base/Bridge.lean#L127)

### base/Causal.lean

- [RCCGeneral.extract](base/Causal.lean#L37)
- [RCCGeneral.realize](base/Causal.lean#L69)
- [RCCGeneral.causalIff](base/Causal.lean#L82)
- [RCCGeneral.noStall](base/Causal.lean#L87)
- [RCCGeneral.perpetual](base/Causal.lean#L116)
- [RCCGeneral.commonAction](base/Causal.lean#L123)
- [RCCGeneral.orderMatters](base/Causal.lean#L135)
- [RCCGeneral.safeStall](base/Causal.lean#L150)
- [RCCGeneral.clockWins](base/Causal.lean#L171)
- [RCCGeneral.arbitraryDelay](base/Causal.lean#L184)
- [RCCGeneral.noUniformLift](base/Causal.lean#L206)

### base/Coalition.lean

- [Team.Coalition.reliable](base/Coalition.lean#L18)
- [Team.Coalition.rotatingOne](base/Coalition.lean#L34)
- [Team.Coalition.allCollude](base/Coalition.lean#L56)

### base/Coalitions.lean

- [overlap](base/Coalitions.lean#L4)
- [robustIff](base/Coalitions.lean#L19)

### base/Codebook.lean

- [Drain.Code.trueDemand](base/Codebook.lean#L9)
- [Drain.Code.flat](base/Codebook.lean#L21)
- [Drain.Code.lower](base/Codebook.lean#L27)
- [Drain.Code.upper](base/Codebook.lean#L44)
- [Drain.Code.split](base/Codebook.lean#L59)
- [Drain.Code.pigeon](base/Codebook.lean#L65)
- [Drain.Code.pack](base/Codebook.lean#L97)
- [Drain.Code.optimal](base/Codebook.lean#L121)

### base/Control.lean

- [Human.Plant.shrink](base/Control.lean#L47)
- [Human.Plant.law](base/Control.lean#L56)
- [Human.Plant.stops](base/Control.lean#L100)

### base/Cover.lean

- [Drain.Cover.fewer](base/Cover.lean#L24)
- [Drain.Cover.less](base/Cover.lean#L37)
- [Drain.Cover.widen](base/Cover.lean#L41)
- [Drain.Cover.lane](base/Cover.lean#L48)
- [Drain.Cover.planFits](base/Cover.lean#L59)
- [Drain.Cover.planServes](base/Cover.lean#L64)
- [Drain.Cover.reduce](base/Cover.lean#L79)
- [Drain.Cover.hitting](base/Cover.lean#L106)
- [Drain.Cover.mono](base/Cover.lean#L126)
- [Drain.Cover.whole](base/Cover.lean#L130)
- [Drain.Cover.blocksLength](base/Cover.lean#L167)
- [Drain.Cover.blocksShape](base/Cover.lean#L172)
- [Drain.Cover.blocksCover](base/Cover.lean#L202)
- [Drain.Cover.scale](base/Cover.lean#L241)
- [Drain.Cover.disjointSum](base/Cover.lean#L248)
- [Drain.Cover.small](base/Cover.lean#L280)
- [Drain.Cover.next](base/Cover.lean#L334)
- [Drain.Cover.machine](base/Cover.lean#L365)
- [Drain.Cover.single](base/Cover.lean#L387)
- [Drain.Cover.pairs](base/Cover.lean#L411)
- [Drain.Cover.eightOne](base/Cover.lean#L436)
- [Drain.Cover.eightTwo](base/Cover.lean#L443)

### base/Coverage.lean

- [Coverage.Covers.image](base/Coverage.lean#L33)
- [Coverage.Covers.compose](base/Coverage.lean#L42)
- [Coverage.Covers.charged](base/Coverage.lean#L58)
- [Coverage.Covers.transfer](base/Coverage.lean#L73)
- [Coverage.factors](base/Coverage.lean#L116)

### base/Credit.lean

- [Endo.moreMiss](base/Credit.lean#L24)
- [Endo.moreCredit](base/Credit.lean#L28)
- [Endo.constantOK](base/Credit.lean#L31)
- [Endo.sameSwitch](base/Credit.lean#L35)
- [Endo.completion](base/Credit.lean#L44)
- [Endo.limited](base/Credit.lean#L66)
- [Endo.reach](base/Credit.lean#L80)
- [Endo.unbounded](base/Credit.lean#L88)

### base/Cuts.lean

- [Authority.Plant.gapIff](base/Cuts.lean#L13)
- [Authority.Plant.progress](base/Cuts.lean#L24)
- [Authority.Plant.sharedPath](base/Cuts.lean#L28)
- [Authority.Plant.strictDelay](base/Cuts.lean#L38)
- [Authority.Plant.cutBeforeDeadline](base/Cuts.lean#L45)
- [Authority.Plant.noInformation](base/Cuts.lean#L56)
- [Authority.Plant.noPhysical](base/Cuts.lean#L63)

### base/CutsR.lean

- [Reveal.Tree.dual](base/CutsR.lean#L15)
- [Reveal.Tree.attained](base/CutsR.lean#L23)
- [Reveal.Tree.boundary](base/CutsR.lean#L37)
- [Reveal.Tree.slotDebt](base/CutsR.lean#L49)
- [Reveal.Tree.slotRoom](base/CutsR.lean#L53)
- [Reveal.Tree.slotDrop](base/CutsR.lean#L57)
- [Reveal.Tree.uniqueSlots](base/CutsR.lean#L67)
- [Reveal.Tree.privateTime](base/CutsR.lean#L73)
- [Reveal.Tree.obstruction](base/CutsR.lean#L78)

### base/Debt.lean

- [Reveal.Tree.nonincrease](base/Debt.lean#L6)
- [Reveal.Tree.lessDebt](base/Debt.lean#L13)
- [Reveal.Tree.loss](base/Debt.lean#L16)
- [Reveal.Tree.settle](base/Debt.lean#L23)
- [Reveal.Tree.debtFree](base/Debt.lean#L40)
- [Reveal.Tree.exactSolo](base/Debt.lean#L61)
- [Reveal.Tree.zero](base/Debt.lean#L81)
- [Reveal.Tree.optimum](base/Debt.lean#L84)
- [Reveal.Tree.repeated](base/Debt.lean#L105)

### base/Delay.lean

- [Reveal.Delay.charge](base/Delay.lean#L16)
- [Reveal.Delay.blockFacts](base/Delay.lean#L18)
- [Reveal.Delay.liftOcc](base/Delay.lean#L28)
- [Reveal.Delay.interval](base/Delay.lean#L31)
- [Reveal.Delay.partition](base/Delay.lean#L36)
- [Reveal.Delay.layoutFacts](base/Delay.lean#L51)
- [Reveal.Delay.debtAfter](base/Delay.lean#L68)
- [Reveal.Delay.exact](base/Delay.lean#L85)

### base/Deployment.lean

- [Endo.Deploy.emit](base/Deployment.lean#L37)
- [Endo.Deploy.activeStep](base/Deployment.lean#L43)
- [Endo.Deploy.forced](base/Deployment.lean#L64)
- [Endo.Deploy.lower](base/Deployment.lean#L89)
- [Endo.Deploy.physical](base/Deployment.lean#L110)
- [Endo.Deploy.enough](base/Deployment.lean#L125)
- [Endo.Deploy.fixed](base/Deployment.lean#L213)

### base/Design.lean

- [Design.preserved](base/Design.lean#L20)
- [Design.during](base/Design.lean#L25)
- [Design.charge](base/Design.lean#L30)
- [Design.ready](base/Design.lean#L40)
- [Design.shutdown](base/Design.lean#L59)
- [Design.controlled](base/Design.lean#L62)

### base/Drain.lean

- [Drain.Machine.exact](base/Drain.lean#L52)
- [Drain.Machine.account](base/Drain.lean#L87)

### base/Dynamics.lean

- [Dynamic.transfer](base/Dynamics.lean#L13)
- [Dynamic.fixed](base/Dynamics.lean#L18)
- [Dynamic.lostIff](base/Dynamics.lean#L34)
- [Dynamic.finiteUpper](base/Dynamics.lean#L51)
- [Dynamic.stabilize](base/Dynamics.lean#L60)
- [Dynamic.shiftBound](base/Dynamics.lean#L69)
- [Dynamic.costJump](base/Dynamics.lean#L80)
- [Dynamic.countdown](base/Dynamics.lean#L94)
- [Dynamic.finiteOnly](base/Dynamics.lean#L102)

### base/Envelope.lean

- [Endo.growthIff](base/Envelope.lean#L8)
- [Endo.deadline](base/Envelope.lean#L15)
- [Endo.byTracking](base/Envelope.lean#L34)
- [Endo.joint](base/Envelope.lean#L46)
- [Endo.universal](base/Envelope.lean#L59)
- [Endo.cliffSafe](base/Envelope.lean#L71)

### base/Example.lean

- [Example.costs](base/Example.lean#L22)

### base/Examples.lean

- [Team.Examples.incomplete](base/Examples.lean#L23)
- [Team.Examples.success](base/Examples.lean#L31)
- [Team.Examples.privateOK](base/Examples.lean#L51)
- [Team.Examples.sharingOK](base/Examples.lean#L53)
- [Team.Examples.noSharing](base/Examples.lean#L56)
- [Team.Examples.pooled](base/Examples.lean#L70)
- [Team.Examples.cycling](base/Examples.lean#L77)

### base/ExamplesRSI.lean

- [Drift.periodicTime](base/ExamplesRSI.lean#L5)
- [Drift.slowRises](base/ExamplesRSI.lean#L29)
- [Drift.slowTime](base/ExamplesRSI.lean#L42)
- [Drift.slowGrowth](base/ExamplesRSI.lean#L55)
- [Drift.cappedStall](base/ExamplesRSI.lean#L65)
- [Drift.fourMode](base/ExamplesRSI.lean#L74)

### base/Execution.lean

- [Reveal.Tree.soloPulse](base/Execution.lean#L26)
- [Reveal.Tree.boost](base/Execution.lean#L44)
- [Reveal.Tree.emptyLane](base/Execution.lean#L62)
- [Reveal.Tree.physical](base/Execution.lean#L71)

### base/FiniteTest7.lean

- [Compact7.uniqueCost](base/FiniteTest7.lean#L14)
- [Compact7.localTest](base/FiniteTest7.lean#L23)
- [Compact7.testIff](base/FiniteTest7.lean#L57)
- [Compact7.deterministic](base/FiniteTest7.lean#L67)
- [Compact7.basis](base/FiniteTest7.lean#L76)
- [Compact7.oldPass](base/FiniteTest7.lean#L88)
- [Compact7.exactCost](base/FiniteTest7.lean#L93)

### base/Foundations.lean

- [Ground.hitIff](base/Foundations.lean#L13)
- [Ground.affordable](base/Foundations.lean#L40)
- [Ground.noCircular](base/Foundations.lean#L45)
- [Ground.freeFact](base/Foundations.lean#L52)
- [Evidence.menuIff](base/Foundations.lean#L60)
- [Evidence.blindConflict](base/Foundations.lean#L69)
- [Evidence.pairwiseNotEnough](base/Foundations.lean#L75)
- [Evidence.twoSuffice](base/Foundations.lean#L87)

### base/Frontier.lean

- [Drift.attainable](base/Frontier.lean#L9)
- [Drift.exactDeadline](base/Frontier.lean#L18)
- [Drift.exactGrowth](base/Frontier.lean#L33)
- [Drift.forcedLoss](base/Frontier.lean#L49)
- [Drift.exactHarm](base/Frontier.lean#L64)
- [Drift.joint](base/Frontier.lean#L73)
- [Drift.uniformDeadline](base/Frontier.lean#L85)
- [Drift.fixed](base/Frontier.lean#L99)

### base/FrontierQ.lean

- [Drain.Queue.inc](base/FrontierQ.lean#L12)
- [Drain.Queue.gap](base/FrontierQ.lean#L20)
- [Drain.Queue.frontier](base/FrontierQ.lean#L38)
- [Drain.Queue.existsFloor](base/FrontierQ.lean#L65)
- [Drain.Queue.equation](base/FrontierQ.lean#L85)

### base/Fusion.lean

- [Joint.Arena.noClash](base/Fusion.lean#L54)
- [Joint.Arena.greatest](base/Fusion.lean#L64)
- [Joint.Arena.synthesize](base/Fusion.lean#L70)
- [Joint.Arena.eliminate](base/Fusion.lean#L84)
- [Joint.Arena.liveIff](base/Fusion.lean#L91)
- [Joint.Arena.fromCert](base/Fusion.lean#L114)
- [Joint.Arena.toCert](base/Fusion.lean#L125)
- [Joint.Arena.exact](base/Fusion.lean#L134)
- [Joint.Arena.growth](base/Fusion.lean#L142)
- [Joint.Arena.covering](base/Fusion.lean#L161)
- [Joint.Arena.withTests](base/Fusion.lean#L182)
- [Joint.Arena.auditLaw](base/Fusion.lean#L193)
- [Joint.Arena.growthAuditLaw](base/Fusion.lean#L199)

### base/Gap.lean

- [Gap.exactControl](base/Gap.lean#L34)
- [Gap.maximal](base/Gap.lean#L70)
- [Gap.extension](base/Gap.lean#L79)
- [Gap.obstruction](base/Gap.lean#L101)
- [Gap.rankIff](base/Gap.lean#L117)
- [Gap.delayLoop](base/Gap.lean#L180)
- [Gap.joint](base/Gap.lean#L195)
- [Gap.boxWorks](base/Gap.lean#L253)
- [Gap.bypassFails](base/Gap.lean#L271)
- [Gap.split](base/Gap.lean#L284)

### base/Gate.lean

- [Review.Model.safe](base/Gate.lean#L17)
- [Review.Model.maximal](base/Gate.lean#L18)
- [Review.Model.overlap](base/Gate.lean#L23)
- [Review.Model.criterion](base/Gate.lean#L35)
- [Review.Model.audits](base/Gate.lean#L47)
- [Review.Model.silent](base/Gate.lean#L61)
- [Review.fixed](base/Gate.lean#L74)
- [Review.mobileFails](base/Gate.lean#L95)
- [Review.totalCapture](base/Gate.lean#L99)
- [Review.Process.deployed](base/Gate.lean#L134)
- [Review.Process.progress](base/Gate.lean#L137)
- [Review.Process.trap](base/Gate.lean#L142)
- [Review.rotating](base/Gate.lean#L163)
- [Review.unanimous](base/Gate.lean#L170)
- [Review.bypass](base/Gate.lean#L175)

### base/Growth.lean

- [Team.growth](base/Growth.lean#L6)
- [Team.Game.along](base/Growth.lean#L45)
- [Team.Game.growthLaw](base/Growth.lean#L51)
- [Team.Game.stall](base/Growth.lean#L89)

### base/Info.lean

- [Info.attain](base/Info.lean#L6)
- [Info.bitsIff](base/Info.lean#L17)
- [Info.price](base/Info.lean#L34)
- [Info.coverIff](base/Info.lean#L45)
- [Info.upCode](base/Info.lean#L56)
- [Info.staticPrice](base/Info.lean#L69)
- [Info.zero](base/Info.lean#L75)
- [Info.impossible](base/Info.lean#L83)
- [Info.universalIff](base/Info.lean#L95)
- [Info.pigeon](base/Info.lean#L112)
- [Info.universalPrice](base/Info.lean#L142)
- [Info.tailored](base/Info.lean#L151)
- [Info.pairs](base/Info.lean#L156)
- [Info.triple](base/Info.lean#L164)
- [Info.postEq](base/Info.lean#L199)
- [Info.dynamic](base/Info.lean#L209)
- [Info.upLive](base/Info.lean#L247)
- [Info.dynamicPrice](base/Info.lean#L256)
- [Info.firstFree](base/Info.lean#L267)
- [Info.need](base/Info.lean#L271)
- [Info.foreverOneBit](base/Info.lean#L291)
- [Info.blindImpossible](base/Info.lean#L309)
- [Info.sharedIff](base/Info.lean#L320)
- [Info.familyPrice](base/Info.lean#L333)
- [Info.limitedUniversal](base/Info.lean#L347)
- [Info.noFiniteUniversal](base/Info.lean#L356)

### base/Integrity.lean

- [Drift.Noisy.localCost](base/Integrity.lean#L24)
- [Drift.Noisy.bound](base/Integrity.lean#L45)
- [Drift.Noisy.ledger](base/Integrity.lean#L67)
- [Drift.Noisy.two](base/Integrity.lean#L76)
- [Drift.Noisy.forged](base/Integrity.lean#L86)
- [Drift.Loop.lift](base/Integrity.lean#L103)

### base/Interlock.lean

- [Drift.Loop.identifies](base/Interlock.lean#L35)
- [Drift.Loop.realizes](base/Interlock.lean#L62)
- [Drift.Loop.lower](base/Interlock.lean#L75)
- [Drift.Loop.enough](base/Interlock.lean#L95)
- [Drift.Loop.fixed](base/Interlock.lean#L181)
- [Drift.Loop.boundary](base/Interlock.lean#L195)

### base/Interruption7.lean

- [Interruption7.again](base/Interruption7.lean#L11)
- [Interruption7.noFreeReset](base/Interruption7.lean#L28)
- [Interruption7.reachesNotLocked](base/Interruption7.lean#L39)
- [Interruption7.activeNoRecovery](base/Interruption7.lean#L45)
- [Interruption7.noRank](base/Interruption7.lean#L55)
- [Interruption7.linearWait](base/Interruption7.lean#L67)
- [Interruption7.noUniform](base/Interruption7.lean#L80)
- [Interruption7.crossingWeak](base/Interruption7.lean#L94)

### base/JointTail.lean

- [Drain.Queue.joint](base/JointTail.lean#L22)
- [Drain.Queue.price](base/JointTail.lean#L49)
- [Drain.Queue.oneLane](base/JointTail.lean#L67)

### base/JointTrust.lean

- [Trust.Goal.normal](base/JointTrust.lean#L57)
- [Trust.Goal.extract](base/JointTrust.lean#L78)
- [Trust.Goal.implement](base/JointTrust.lean#L96)
- [Trust.Goal.law](base/JointTrust.lean#L115)
- [Trust.Goal.stop](base/JointTrust.lean#L118)
- [Trust.Goal.divergence](base/JointTrust.lean#L165)

### base/Kernel.lean

- [Endo.Change.necessity](base/Kernel.lean#L19)
- [Endo.Change.chain](base/Kernel.lean#L42)
- [Endo.Change.serial](base/Kernel.lean#L60)
- [Endo.Change.build](base/Kernel.lean#L80)
- [Endo.Change.synthesis](base/Kernel.lean#L90)
- [Endo.Change.compression](base/Kernel.lean#L99)
- [Endo.Change.refinement](base/Kernel.lean#L105)

### base/Lease.lean

- [Lease.decreases](base/Lease.lean#L11)
- [Lease.legal](base/Lease.lean#L25)
- [Lease.tight](base/Lease.lean#L28)
- [Lease.worst](base/Lease.lean#L35)
- [Lease.bound](base/Lease.lean#L40)
- [Lease.exactDeadline](base/Lease.lean#L45)
- [Lease.hiddenCopy](base/Lease.lean#L64)
- [Lease.renewal](base/Lease.lean#L70)
- [Lease.dual](base/Lease.lean#L75)

### base/Limits.lean

- [Limits.crossing](base/Limits.lean#L7)
- [Limits.anyTrajectory](base/Limits.lean#L22)
- [Limits.trapIff](base/Limits.lean#L39)
- [Limits.stalePair](base/Limits.lean#L67)

### base/Linear.lean

- [Endo.Params.algebra](base/Linear.lean#L26)
- [Endo.Params.test](base/Linear.lean#L34)
- [Endo.Params.stable](base/Linear.lean#L38)
- [Endo.Params.blackout](base/Linear.lean#L43)
- [Endo.Params.progress](base/Linear.lean#L52)
- [Endo.Params.time](base/Linear.lean#L62)
- [Endo.Params.envelope](base/Linear.lean#L75)

### base/MetaAudit.lean

- [Audit.adaptiveIff](base/MetaAudit.lean#L26)
- [Audit.identifiable](base/MetaAudit.lean#L62)
- [Audit.hiddenConflict](base/MetaAudit.lean#L76)

### base/Mixed.lean

- [Mixed.split](base/Mixed.lean#L12)
- [Mixed.cover](base/Mixed.lean#L16)
- [Mixed.combined](base/Mixed.lean#L51)
- [Mixed.threshold](base/Mixed.lean#L56)

### base/Mutation.lean

- [Endo.Change.increasing](base/Mutation.lean#L28)
- [Endo.Change.existsPath](base/Mutation.lean#L35)
- [Endo.Change.beginBlock](base/Mutation.lean#L52)
- [Endo.Change.tailDebt](base/Mutation.lean#L59)
- [Endo.Change.history](base/Mutation.lean#L82)
- [Endo.Change.owes](base/Mutation.lean#L90)
- [Endo.Change.ready](base/Mutation.lean#L105)
- [Endo.Change.counted](base/Mutation.lean#L121)
- [Endo.Change.admissible](base/Mutation.lean#L135)
- [Endo.Change.paidBefore](base/Mutation.lean#L142)
- [Endo.Change.nextHit](base/Mutation.lean#L159)

### base/Observed7.lean

- [Observed7.stepIff](base/Observed7.lean#L25)
- [Observed7.integrated](base/Observed7.lean#L45)
- [Observed7.recoversInformed](base/Observed7.lean#L57)
- [Observed7.coloring](base/Observed7.lean#L82)
- [Observed7.gap](base/Observed7.lean#L105)
- [Observed7.informedTwo](base/Observed7.lean#L126)
- [Observed7.blindNone](base/Observed7.lean#L130)

### base/Obstructions.lean

- [Drain.Queue.coordinate](base/Obstructions.lean#L10)
- [Drain.Queue.checkCells](base/Obstructions.lean#L20)
- [Drain.Queue.finiteCore](base/Obstructions.lean#L75)

### base/Operational.lean

- [Drain.Machine.sound](base/Operational.lean#L13)
- [Drain.Machine.complete](base/Operational.lean#L37)
- [Drain.Machine.operational](base/Operational.lean#L69)
- [Drain.Machine.noInfinite](base/Operational.lean#L79)
- [Drain.Machine.finishes](base/Operational.lean#L86)

### base/Opponent.lean

- [Drift.spare](base/Opponent.lean#L5)
- [Drift.hole](base/Opponent.lean#L18)
- [Drift.avoidSpec](base/Opponent.lean#L25)
- [Drift.opening](base/Opponent.lean#L30)
- [Drift.warm](base/Opponent.lean#L38)
- [Drift.epochMono](base/Opponent.lean#L58)
- [Drift.legalPath](base/Opponent.lean#L69)
- [Drift.initialPart](base/Opponent.lean#L88)
- [Drift.evades](base/Opponent.lean#L97)
- [Drift.reproduce](base/Opponent.lean#L115)
- [Drift.hard](base/Opponent.lean#L127)

### base/OptimalSuite7.lean

- [Suite7.trans](base/OptimalSuite7.lean#L16)
- [Suite7.upper](base/OptimalSuite7.lean#L38)
- [Suite7.forced](base/OptimalSuite7.lean#L53)
- [Suite7.lower](base/OptimalSuite7.lean#L67)
- [Suite7.optimal](base/OptimalSuite7.lean#L73)
- [Suite7.laneOrder](base/OptimalSuite7.lean#L82)
- [Suite7.inject](base/OptimalSuite7.lean#L88)

### base/Portfolio7.lean

- [Portfolio7.priceIff](base/Portfolio7.lean#L27)
- [Portfolio7.separator](base/Portfolio7.lean#L38)
- [Portfolio7.coreIff](base/Portfolio7.lean#L67)
- [Portfolio7.implementation](base/Portfolio7.lean#L100)
- [Portfolio7.observedCore](base/Portfolio7.lean#L112)

### base/Rate.lean

- [Drain.Rate.barrierTest](base/Rate.lean#L32)
- [Drain.Rate.expand](base/Rate.lean#L36)
- [Drain.Rate.exactRate](base/Rate.lean#L44)

### base/RateJoint.lean

- [JointRate.stop_iff](base/RateJoint.lean#L20)
- [JointRate.peak_iff](base/RateJoint.lean#L50)
- [JointRate.windows](base/RateJoint.lean#L62)
- [JointRate.interval_iff](base/RateJoint.lean#L91)
- [JointRate.cum_steady](base/RateJoint.lean#L101)
- [JointRate.saturated](base/RateJoint.lean#L109)
- [JointRate.finite_iff](base/RateJoint.lean#L122)
- [JointRate.ceiling_iff](base/RateJoint.lean#L158)
- [JointRate.sharp](base/RateJoint.lean#L173)
- [JointRate.flat](base/RateJoint.lean#L184)
- [JointRate.linear_price](base/RateJoint.lean#L208)
- [JointRate.no_gain_bound](base/RateJoint.lean#L213)
- [JointRate.rising_installed](base/RateJoint.lean#L225)
- [JointRate.disconnected](base/RateJoint.lean#L231)
- [JointRate.endpoint_trap](base/RateJoint.lean#L240)
- [JointRate.cliff](base/RateJoint.lean#L264)
- [JointRate.broad_trap](base/RateJoint.lean#L281)
- [JointRate.menu](base/RateJoint.lean#L305)
- [JointRate.represent](base/RateJoint.lean#L322)

### base/Recurrence.lean

- [Drift.differs](base/Recurrence.lean#L10)
- [Drift.replay](base/Recurrence.lean#L32)
- [Drift.triggers](base/Recurrence.lean#L36)
- [Drift.stay](base/Recurrence.lean#L42)
- [Drift.late](base/Recurrence.lean#L46)
- [Drift.growthStream](base/Recurrence.lean#L68)
- [Drift.rises](base/Recurrence.lean#L86)
- [Drift.settle](base/Recurrence.lean#L100)
- [Drift.recurring](base/Recurrence.lean#L118)
- [Drift.separation](base/Recurrence.lean#L134)
- [Drift.notAll](base/Recurrence.lean#L139)

### base/Refinement.lean

- [JointOrder.identity](base/Refinement.lean#L10)
- [JointOrder.chain](base/Refinement.lean#L12)
- [JointOrder.allObjectives](base/Refinement.lean#L20)
- [JointOrder.selfMix](base/Refinement.lean#L36)
- [JointOrder.mixTrans](base/Refinement.lean#L39)
- [JointOrder.allSeparable](base/Refinement.lean#L47)
- [JointOrder.realSeparable](base/Refinement.lean#L62)
- [JointOrder.childTest](base/Refinement.lean#L71)
- [JointOrder.replaceMix](base/Refinement.lean#L87)
- [JointOrder.strict](base/Refinement.lean#L98)

### base/Relay.lean

- [Relay.oneTick](base/Relay.lean#L33)
- [Relay.separate](base/Relay.lean#L85)
- [Relay.exactVotes](base/Relay.lean#L118)
- [Relay.both](base/Relay.lean#L137)
- [Relay.price](base/Relay.lean#L160)
- [Relay.zero](base/Relay.lean#L170)

### base/ReleaseQ.lean

- [Drain.Queue.lift](base/ReleaseQ.lean#L20)
- [Drain.Queue.noBoundInGeneral](base/ReleaseQ.lean#L37)
- [Drain.Rate.certified](base/ReleaseQ.lean#L48)
- [Drain.Rate.examples](base/ReleaseQ.lean#L56)
- [Drain.Rate.unstable](base/ReleaseQ.lean#L63)

### base/Renewal.lean

- [Renewal.renewableIff](base/Renewal.lean#L13)

### base/Residual.lean

- [Residual.frontPass](base/Residual.lean#L12)
- [Residual.projects](base/Residual.lean#L57)
- [Residual.realizes](base/Residual.lean#L58)
- [Residual.sameTraces](base/Residual.lean#L66)
- [Residual.coverage](base/Residual.lean#L79)
- [Residual.reaches](base/Residual.lean#L99)
- [Residual.arbitrarilyLate](base/Residual.lean#L104)
- [Residual.exact](base/Residual.lean#L116)
- [Residual.hidden](base/Residual.lean#L118)

### base/ResidualJoint.lean

- [Drain.Machine.actionTest](base/ResidualJoint.lean#L6)
- [Drain.Machine.rectangular](base/ResidualJoint.lean#L37)
- [Drain.Machine.rectGame](base/ResidualJoint.lean#L49)
- [Drain.Machine.replacement](base/ResidualJoint.lean#L64)

### base/Response.lean

- [Drain.interfaceIff](base/Response.lean#L25)
- [Drain.jointAccount](base/Response.lean#L45)
- [Drain.forever](base/Response.lean#L70)
- [Drain.required](base/Response.lean#L78)
- [Drain.bad](base/Response.lean#L96)
- [Drain.short](base/Response.lean#L112)
- [Drain.twoTicks](base/Response.lean#L121)

### base/Results.lean

- [Reveal.Delay.exampleLate](base/Results.lean#L6)
- [Reveal.Delay.lateEight](base/Results.lean#L12)
- [Reveal.Delay.pairOcc](base/Results.lean#L21)
- [Reveal.Delay.fourOcc](base/Results.lean#L24)
- [Reveal.Delay.unique](base/Results.lean#L27)
- [Reveal.Delay.spread](base/Results.lean#L30)

### base/Revelation.lean

- [Reveal.Tree.swap](base/Revelation.lean#L46)
- [Reveal.Tree.leading](base/Revelation.lean#L68)
- [Reveal.Tree.dropZero](base/Revelation.lean#L78)
- [Reveal.Tree.normalize](base/Revelation.lean#L81)
- [Reveal.Tree.dropOcc](base/Revelation.lean#L99)
- [Reveal.Tree.duration](base/Revelation.lean#L108)
- [Reveal.Tree.more](base/Revelation.lean#L124)

### base/Schedule.lean

- [Endo.Change.timed](base/Schedule.lean#L11)
- [Endo.Change.deadlineCompression](base/Schedule.lean#L46)
- [Endo.Change.controller](base/Schedule.lean#L70)

### base/ScheduleTail.lean

- [Drain.Queue.cons](base/ScheduleTail.lean#L17)
- [Drain.Queue.accounting](base/ScheduleTail.lean#L19)
- [Drain.Queue.weights](base/ScheduleTail.lean#L34)
- [Drain.Queue.pulse](base/ScheduleTail.lean#L39)
- [Drain.Queue.charged](base/ScheduleTail.lean#L50)
- [Drain.Queue.front](base/ScheduleTail.lean#L69)
- [Drain.Queue.late](base/ScheduleTail.lean#L77)

### base/Sensors.lean

- [Endo.Sensors.decode](base/Sensors.lean#L18)
- [Endo.Sensors.weaker](base/Sensors.lean#L40)
- [Endo.Sensors.integrated](base/Sensors.lean#L54)
- [Endo.Sensors.extend](base/Sensors.lean#L80)
- [Endo.Sensors.replay](base/Sensors.lean#L105)
- [Endo.Sensors.realize](base/Sensors.lean#L125)

### base/Shocks.lean

- [Endo.Robust.shrink](base/Shocks.lean#L12)
- [Endo.Robust.sameBlock](base/Shocks.lean#L27)
- [Endo.Robust.sameTrap](base/Shocks.lean#L37)
- [Endo.Robust.before](base/Shocks.lean#L71)
- [Endo.Robust.lower](base/Shocks.lean#L74)
- [Endo.Robust.upper](base/Shocks.lean#L123)
- [Endo.Robust.robustIff](base/Shocks.lean#L173)
- [Endo.Robust.order](base/Shocks.lean#L183)

### base/Slope.lean

- [JointSlope.test](base/Slope.lean#L8)
- [JointSlope.downClosed](base/Slope.lean#L14)
- [JointSlope.sharpThree](base/Slope.lean#L25)
- [JointSlope.jumpWitness](base/Slope.lean#L43)
- [JointSlope.worth](base/Slope.lean#L53)

### base/Splice.lean

- [Drain.weaker](base/Splice.lean#L33)
- [Drain.merge](base/Splice.lean#L42)
- [Drain.splice](base/Splice.lean#L73)

### base/Stop.lean

- [Human.append](base/Stop.lean#L11)
- [Human.largest](base/Stop.lean#L24)
- [Human.suffixMax](base/Stop.lean#L37)
- [Human.exactBudget](base/Stop.lean#L51)
- [Human.byDeadline](base/Stop.lean#L80)

### base/Succession.lean

- [Succession.chain](base/Succession.lean#L16)
- [Succession.liftPath](base/Succession.lean#L20)
- [Succession.System.closed](base/Succession.lean#L30)
- [Succession.System.necessary](base/Succession.lean#L32)
- [Succession.System.sufficient](base/Succession.lean#L34)
- [Succession.System.feasible](base/Succession.lean#L43)
- [Succession.System.maximal](base/Succession.lean#L47)
- [Succession.System.forever](base/Succession.lean#L50)
- [Succession.System.certificate](base/Succession.lean#L57)
- [Succession.System.collusion](base/Succession.lean#L65)
- [Succession.stillOK](base/Succession.lean#L74)
- [Succession.delayed](base/Succession.lean#L75)
- [Succession.guarded](base/Succession.lean#L78)
- [Succession.tooLate](base/Succession.lean#L83)
- [Succession.intact](base/Succession.lean#L91)
- [Succession.canChange](base/Succession.lean#L93)
- [Succession.System.observableLaw](base/Succession.lean#L104)
- [Succession.System.observableBest](base/Succession.lean#L117)
- [Succession.System.eraseVotes](base/Succession.lean#L120)

### base/Switch.lean

- [JointSwitch.firstPrivate](base/Switch.lean#L15)
- [JointSwitch.firstShared](base/Switch.lean#L19)
- [JointSwitch.perChoice](base/Switch.lean#L24)
- [JointSwitch.credit](base/Switch.lean#L35)
- [JointSwitch.aloneIff](base/Switch.lean#L41)
- [JointSwitch.sharedIff](base/Switch.lean#L55)
- [JointSwitch.exchangeFails](base/Switch.lean#L62)
- [JointSwitch.exchangeOfEmulation](base/Switch.lean#L75)
- [JointSwitch.fixed](base/Switch.lean#L85)
- [JointSwitch.earlySupport](base/Switch.lean#L98)
- [JointSwitch.sameSupport](base/Switch.lean#L104)
- [JointSwitch.earlySimple](base/Switch.lean#L106)
- [JointSwitch.lateSimple](base/Switch.lean#L108)
- [JointSwitch.earlyFacts](base/Switch.lean#L110)
- [JointSwitch.fast](base/Switch.lean#L122)
- [JointSwitch.slow](base/Switch.lean#L131)
- [JointSwitch.strictExample](base/Switch.lean#L138)
- [JointSwitch.arbitraryGap](base/Switch.lean#L144)

### base/Team.lean

- [Team.accOfNoChain](base/Team.lean#L23)
- [Team.prefixing](base/Team.lean#L41)
- [Team.noQuiet](base/Team.lean#L59)
- [Team.recurrent](base/Team.lean#L67)
- [Team.Game.extract](base/Team.lean#L106)
- [Team.Game.localize](base/Team.lean#L112)
- [Team.Game.implement](base/Team.lean#L124)
- [Team.Game.exactLaw](base/Team.lean#L147)

### base/Tight.lean

- [Drain.Queue.ones](base/Tight.lean#L6)
- [Drain.Queue.tight](base/Tight.lean#L11)
- [Drain.Queue.signal](base/Tight.lean#L37)
- [Drain.Queue.trade](base/Tight.lean#L51)

### base/Tracking.lean

- [Drift.prefixOnly](base/Tracking.lean#L30)
- [Drift.constant](base/Tracking.lean#L36)
- [Drift.outcome](base/Tracking.lean#L45)
- [Drift.total](base/Tracking.lean#L50)
- [Drift.up](base/Tracking.lean#L54)
- [Drift.range](base/Tracking.lean#L63)
- [Drift.advances](base/Tracking.lean#L64)
- [Drift.single](base/Tracking.lean#L80)
- [Drift.potential](base/Tracking.lean#L94)
- [Drift.upper](base/Tracking.lean#L109)

### base/Trigger.lean

- [Endo.stage](base/Trigger.lean#L6)
- [Endo.metered](base/Trigger.lean#L36)
- [Endo.fixedScore](base/Trigger.lean#L41)
- [Endo.trigger](base/Trigger.lean#L55)
- [Endo.starve](base/Trigger.lean#L81)
- [Endo.smallest](base/Trigger.lean#L91)
- [Endo.firstBlock](base/Trigger.lean#L101)

### base/Unified.lean

- [Unified.localIff](base/Unified.lean#L36)
- [Unified.integratedIff](base/Unified.lean#L60)

### base/Universal.lean

- [JointUniversal.sufficient](base/Universal.lean#L19)
- [JointUniversal.latch](base/Universal.lean#L47)
- [JointUniversal.baseline](base/Universal.lean#L55)
- [JointUniversal.necessary](base/Universal.lean#L73)
- [JointUniversal.universal](base/Universal.lean#L104)
- [JointUniversal.oneTest](base/Universal.lean#L112)
- [JointUniversal.zeroException](base/Universal.lean#L119)
