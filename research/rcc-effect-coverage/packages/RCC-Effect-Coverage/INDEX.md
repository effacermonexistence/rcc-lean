# Explicit proof index · Effect Coverage

Ben Bae · Lua (AI collaborator) · Omar AGI

73 added statements, 513 retained. [All declarations and dependencies](evidence/proof/index.json) · [Added types](evidence/proof/types.log) · [Kernel check log](evidence/proof/strict.log).

None means no reported axiom dependencies. C = Classical.choice; P = propext; Q = Quot.sound.

## Added

### ProbeBasis · 7

| Statement | Axioms |
|:--|:--|
| [ProbeBasis.noMissing](proof/ProbeBasis.lean#L28) | P C Q |
| [ProbeBasis.hiddenMore](proof/ProbeBasis.lean#L46) | P C Q |
| [ProbeBasis.hiddenLess](proof/ProbeBasis.lean#L66) | P C Q |
| [ProbeBasis.twoSided](proof/ProbeBasis.lean#L83) | P C Q |
| [ProbeBasis.adaptive](proof/ProbeBasis.lean#L103) | P C Q |
| [ProbeBasis.maximalAbove](proof/ProbeBasis.lean#L117) | P C Q |
| [ProbeBasis.least](proof/ProbeBasis.lean#L137) | P C Q |

### CoverageFaults · 3

| Statement | Axioms |
|:--|:--|
| [CoverageFaults.certificate](proof/CoverageFaults.lean#L29) | P C Q |
| [CoverageFaults.groupIff](proof/CoverageFaults.lean#L54) | None |
| [CoverageFaults.repeatedIdentity](proof/CoverageFaults.lean#L69) | None |

### RecheckMap · 6

| Statement | Axioms |
|:--|:--|
| [RecheckMap.increases](proof/RecheckMap.lean#L35) | P C Q |
| [RecheckMap.pass](proof/RecheckMap.lean#L45) | P C Q |
| [RecheckMap.transfer](proof/RecheckMap.lean#L57) | P C Q |
| [RecheckMap.missingFromTable](proof/RecheckMap.lean#L72) | P C Q |
| [RecheckMap.originIff](proof/RecheckMap.lean#L88) | P C Q |
| [RecheckMap.rawAbsent](proof/RecheckMap.lean#L101) | P C Q |

### Outside · 7

| Statement | Axioms |
|:--|:--|
| [Outside.unrestricted](proof/Outside.lean#L8) | P C Q |
| [Outside.collision](proof/Outside.lean#L28) | None |
| [Outside.late](proof/Outside.lean#L36) | None |
| [Outside.unseenChoice](proof/Outside.lean#L46) | None |
| [Outside.noCertificate](proof/Outside.lean#L54) | None |
| [Outside.unlisted](proof/Outside.lean#L63) | P Q |
| [Outside.nonmonotone](proof/Outside.lean#L71) | P Q |

### Checkable · 6

| Statement | Axioms |
|:--|:--|
| [Checkable.dual](proof/Checkable.lean#L10) | P C Q |
| [Checkable.minimum](proof/Checkable.lean#L18) | P C Q |
| [Checkable.characterization](proof/Checkable.lean#L49) | P Q |
| [Checkable.member](proof/Checkable.lean#L72) | P Q |
| [Checkable.universal](proof/Checkable.lean#L76) | P C Q |
| [Checkable.sharp](proof/Checkable.lean#L80) | P C Q |

### AuditGate · 7

| Statement | Axioms |
|:--|:--|
| [AuditGate.enumerated](proof/AuditGate.lean#L12) | P Q |
| [AuditGate.keyTotal](proof/AuditGate.lean#L30) | P Q |
| [AuditGate.decode](proof/AuditGate.lean#L43) | P Q |
| [AuditGate.exact](proof/AuditGate.lean#L52) | P C Q |
| [AuditGate.clean](proof/AuditGate.lean#L59) | P C Q |
| [AuditGate.oldOmission](proof/AuditGate.lean#L71) | P C Q |
| [AuditGate.noSelfProof](proof/AuditGate.lean#L84) | P C Q |

### ToyLab · 6

| Statement | Axioms |
|:--|:--|
| [ToyLab.positiveModel](proof/ToyLab.lean#L28) | P Q |
| [ToyLab.eqNeg](proof/ToyLab.lean#L35) | P Q |
| [ToyLab.minimalUpper](proof/ToyLab.lean#L38) | P C Q |
| [ToyLab.minimalExact](proof/ToyLab.lean#L46) | P C Q |
| [ToyLab.atOne](proof/ToyLab.lean#L58) | P |
| [ToyLab.failsMono](proof/ToyLab.lean#L62) | P Q |

### AssuranceCase · 5

| Statement | Axioms |
|:--|:--|
| [AssuranceCase.endToEnd](proof/AssuranceCase.lean#L8) | P C Q |
| [AssuranceCase.programMono](proof/AssuranceCase.lean#L37) | P Q |
| [AssuranceCase.compiled](proof/AssuranceCase.lean#L52) | P C Q |
| [AssuranceCase.duplicate](proof/AssuranceCase.lean#L73) | P Q |
| [AssuranceCase.selfApproval](proof/AssuranceCase.lean#L82) | None |

### OriginSeparation · 6

| Statement | Axioms |
|:--|:--|
| [OriginSeparation.indistinguishable](proof/OriginSeparation.lean#L14) | None |
| [OriginSeparation.fixed](proof/OriginSeparation.lean#L26) | P C Q |
| [OriginSeparation.unrestricted](proof/OriginSeparation.lean#L46) | P C Q |
| [OriginSeparation.leastInput](proof/OriginSeparation.lean#L70) | P C Q |
| [OriginSeparation.allInputs](proof/OriginSeparation.lean#L76) | P C Q |
| [OriginSeparation.tagged](proof/OriginSeparation.lean#L91) | P C Q |

### AliasLab · 5

| Statement | Axioms |
|:--|:--|
| [AliasLab.shared](proof/AliasLab.lean#L9) | None |
| [AliasLab.filtered](proof/AliasLab.lean#L18) | P Q |
| [AliasLab.allChoices](proof/AliasLab.lean#L28) | None |
| [AliasLab.mayMono](proof/AliasLab.lean#L38) | None |
| [AliasLab.residual](proof/AliasLab.lean#L47) | P C Q |

### Multiplicity · 8

| Statement | Axioms |
|:--|:--|
| [Multiplicity.bound](proof/Multiplicity.lean#L18) | P C Q |
| [Multiplicity.exactCounts](proof/Multiplicity.lean#L46) | P C Q |
| [Multiplicity.forceTop](proof/Multiplicity.lean#L100) | None |
| [Multiplicity.budgetMono](proof/Multiplicity.lean#L108) | P Q |
| [Multiplicity.sameUpper](proof/Multiplicity.lean#L117) | P Q |
| [Multiplicity.sameLower](proof/Multiplicity.lean#L137) | P Q |
| [Multiplicity.budgetProbes](proof/Multiplicity.lean#L158) | P C Q |
| [Multiplicity.exactProbes](proof/Multiplicity.lean#L165) | P C Q |

### Renewal · 7

| Statement | Axioms |
|:--|:--|
| [Renewal.renewed](proof/Renewal.lean#L20) | P C Q |
| [Renewal.closedAtSeed](proof/Renewal.lean#L37) | P C Q |
| [Renewal.testedLimit](proof/Renewal.lean#L52) | P C Q |
| [Renewal.noBypass](proof/Renewal.lean#L56) | P C Q |
| [Renewal.envelope](proof/Renewal.lean#L87) | P C Q |
| [Renewal.useful](proof/Renewal.lean#L120) | P C Q |
| [Renewal.stale](proof/Renewal.lean#L129) | P |

## Retained

### Aperture · 8

| Statement | Axioms |
|:--|:--|
| [Aperture.bracket](proof/Aperture.lean#L17) | P C Q |
| [Aperture.gap](proof/Aperture.lean#L27) | P C Q |
| [Aperture.anyWidthLost](proof/Aperture.lean#L42) | P Q |
| [Aperture.exactJitter](proof/Aperture.lean#L57) | P C Q |
| [Aperture.consistent](proof/Aperture.lean#L74) | C |
| [Aperture.commonOffset](proof/Aperture.lean#L82) | None |
| [Aperture.separates](proof/Aperture.lean#L95) | P C Q |
| [Aperture.witness](proof/Aperture.lean#L109) | P C Q |

### Count · 8

| Statement | Axioms |
|:--|:--|
| [Window.bounded](proof/Count.lean#L10) | P Q |
| [Window.subcount](proof/Count.lean#L15) | P Q |
| [Window.countEq](proof/Count.lean#L27) | P Q |
| [Window.countZero](proof/Count.lean#L33) | P Q |
| [Window.census](proof/Count.lean#L42) | P Q |
| [Window.takeCount](proof/Count.lean#L54) | P Q |
| [Window.skipCount](proof/Count.lean#L62) | P Q |
| [Window.cutSize](proof/Count.lean#L68) | P Q |

### Observation · 6

| Statement | Axioms |
|:--|:--|
| [Window.closes](proof/Observation.lean#L23) | P Q |
| [Window.later](proof/Observation.lean#L33) | None |
| [Window.ruleCausal](proof/Observation.lean#L74) | P Q |
| [Window.ruleSound](proof/Observation.lean#L84) | P C Q |
| [Window.ruleProgress](proof/Observation.lean#L104) | P C Q |
| [Window.sufficient](proof/Observation.lean#L124) | P C Q |

### Collision · 12

| Statement | Axioms |
|:--|:--|
| [Window.hiddenLegal](proof/Collision.lean#L10) | P Q |
| [Window.neverClear](proof/Collision.lean#L15) | P Q |
| [Window.emptyLegal](proof/Collision.lean#L20) | None |
| [Window.alwaysClear](proof/Collision.lean#L23) | None |
| [Window.delayed](proof/Collision.lean#L28) | P C Q |
| [Window.goodActual](proof/Collision.lean#L44) | P Q |
| [Window.badActual](proof/Collision.lean#L47) | P C Q |
| [Window.agree](proof/Collision.lean#L50) | P |
| [Window.goodAllowed](proof/Collision.lean#L55) | P Q |
| [Window.badAllowed](proof/Collision.lean#L80) | P C Q |
| [Window.impossible](proof/Collision.lean#L107) | P C Q |
| [Window.exactWindow](proof/Collision.lean#L117) | P C Q |

### Deadline · 8

| Statement | Axioms |
|:--|:--|
| [Window.orderStat](proof/Deadline.lean#L8) | P C Q |
| [Window.deadline](proof/Deadline.lean#L38) | P C Q |
| [Window.leastDeadline](proof/Deadline.lean#L43) | P C Q |
| [Window.tooFew](proof/Deadline.lean#L50) | P C Q |
| [Window.three](proof/Deadline.lean#L58) | P C Q |
| [Window.pair](proof/Deadline.lean#L62) | P C Q |
| [Window.genuineAllowed](proof/Deadline.lean#L69) | P Q |
| [Window.unboundedDelay](proof/Deadline.lean#L83) | P Q |

### Guard · 8

| Statement | Axioms |
|:--|:--|
| [Guard.hardCut](proof/Guard.lean#L50) | P |
| [Guard.demandOnly](proof/Guard.lean#L53) | P |
| [Guard.hostInvariant](proof/Guard.lean#L58) | P |
| [Guard.retiredTrace](proof/Guard.lean#L66) | P Q |
| [Guard.stopped](proof/Guard.lean#L77) | P Q |
| [Guard.lease](proof/Guard.lean#L93) | P Q |
| [Guard.effective](proof/Guard.lean#L144) | P |
| [Guard.coldException](proof/Guard.lean#L149) | P |

### Trip · 10

| Statement | Axioms |
|:--|:--|
| [Trip.deadline](proof/Trip.lean#L21) | P C Q |
| [Trip.transfer](proof/Trip.lean#L34) | P C Q |
| [Trip.evidence](proof/Trip.lean#L43) | None |
| [Trip.twins](proof/Trip.lean#L57) | P Q |
| [Pair.executable](proof/Trip.lean#L116) | P Q |
| [Pair.design](proof/Trip.lean#L123) | P C Q |
| [Pair.positive](proof/Trip.lean#L153) | P C Q |
| [Pair.upstreamOnly](proof/Trip.lean#L155) | P C Q |
| [Pair.sharedFailOff](proof/Trip.lean#L157) | P C Q |
| [Record.observable](proof/Trip.lean#L180) | P C Q |

### ServiceWindow · 11

| Statement | Axioms |
|:--|:--|
| [WindowCut.additive](proof/ServiceWindow.lean#L13) | P Q |
| [WindowCut.constMass](proof/ServiceWindow.lean#L19) | P |
| [WindowCut.mono](proof/ServiceWindow.lean#L24) | P Q |
| [WindowCut.swap](proof/ServiceWindow.lean#L31) | P Q |
| [WindowCut.shift](proof/ServiceWindow.lean#L39) | P Q |
| [WindowCut.strip](proof/ServiceWindow.lean#L45) | P Q |
| [WindowCut.quotientStep](proof/ServiceWindow.lean#L65) | P Q |
| [WindowCut.column](proof/ServiceWindow.lean#L79) | P Q |
| [WindowCut.row](proof/ServiceWindow.lean#L90) | P Q |
| [WindowCut.exactEscape](proof/ServiceWindow.lean#L103) | P Q |
| [WindowCut.exactCut](proof/ServiceWindow.lean#L126) | P Q |

### ContinuityCut · 7

| Statement | Axioms |
|:--|:--|
| [WindowCut.enough](proof/ContinuityCut.lean#L9) | P C Q |
| [WindowCut.keep](proof/ContinuityCut.lean#L18) | P |
| [WindowCut.slow](proof/ContinuityCut.lean#L31) | P C Q |
| [WindowCut.wall](proof/ContinuityCut.lean#L34) | P C Q |
| [WindowCut.changing](proof/ContinuityCut.lean#L58) | P C Q |
| [WindowCut.possible](proof/ContinuityCut.lean#L79) | P Q |
| [WindowCut.equalLatency](proof/ContinuityCut.lean#L89) | P |

### ShiftRig · 8

| Statement | Axioms |
|:--|:--|
| [ShiftRig.durable](proof/ShiftRig.lean#L61) | P C Q |
| [ShiftRig.accounting](proof/ShiftRig.lean#L71) | P C Q |
| [ShiftRig.sustained](proof/ShiftRig.lean#L87) | P C Q |
| [ShiftRig.moving](proof/ShiftRig.lean#L114) | P |
| [ShiftRig.powerReturn](proof/ShiftRig.lean#L123) | P |
| [ShiftRig.usefulDelay](proof/ShiftRig.lean#L128) | P |
| [ShiftRig.allBlackouts](proof/ShiftRig.lean#L130) | P C Q |
| [ShiftRig.starved](proof/ShiftRig.lean#L138) | P |

### ExactRig · 12

| Statement | Axioms |
|:--|:--|
| [ShiftRig.slowCount](proof/ExactRig.lean#L15) | P Q |
| [ShiftRig.under](proof/ExactRig.lean#L23) | P C Q |
| [ShiftRig.sharp](proof/ExactRig.lean#L38) | P C Q |
| [ShiftRig.servedPrefix](proof/ExactRig.lean#L61) | P Q |
| [ShiftRig.mustCarry](proof/ExactRig.lean#L73) | P Q |
| [ShiftRig.mustPersist](proof/ExactRig.lean#L90) | P C Q |
| [ShiftRig.mustExpire](proof/ExactRig.lean#L104) | P Q |
| [ShiftRig.mustCover](proof/ExactRig.lean#L127) | P Q |
| [ShiftRig.exactRig](proof/ExactRig.lean#L145) | P C Q |
| [ShiftRig.judge](proof/ExactRig.lean#L166) | P C Q |
| [ShiftRig.snapshot](proof/ExactRig.lean#L172) | P Q |
| [ShiftRig.snapshotFails](proof/ExactRig.lean#L183) | P C Q |

### Planes · 6

| Statement | Axioms |
|:--|:--|
| [Plane.maskAt](proof/Planes.lean#L5) | P C Q |
| [Plane.limit](proof/Planes.lean#L18) | P Q |
| [Plane.outside](proof/Planes.lean#L23) | P C Q |
| [Plane.column](proof/Planes.lean#L35) | P C Q |
| [Plane.readWire](proof/Planes.lean#L104) | P |
| [Plane.reflect](proof/Planes.lean#L135) | P C Q |

### Logic · 4

| Statement | Axioms |
|:--|:--|
| [Plane.refFaithful](proof/Logic.lean#L42) | P C Q |
| [Plane.selectB](proof/Logic.lean#L55) | None |
| [Plane.ageLaw](proof/Logic.lean#L59) | None |
| [Plane.refMeaning](proof/Logic.lean#L66) | P |

### Retain · 2

| Statement | Axioms |
|:--|:--|
| [Plane.keepFaithful](proof/Retain.lean#L20) | P C Q |
| [Plane.firmRefFaithful](proof/Retain.lean#L25) | P C Q |

### Net · 18

| Statement | Axioms |
|:--|:--|
| [Plane.pair4Faithful](proof/Net.lean#L76) | P C Q |
| [Plane.pair4Sweep](proof/Net.lean#L79) | P |
| [Plane.pair4One](proof/Net.lean#L81) | P C Q |
| [Plane.pair5Faithful](proof/Net.lean#L156) | P C Q |
| [Plane.pair5Sweep](proof/Net.lean#L159) | P |
| [Plane.pair5One](proof/Net.lean#L161) | P C Q |
| [Plane.tri4Faithful](proof/Net.lean#L238) | P C Q |
| [Plane.tri4Sweep](proof/Net.lean#L241) | P |
| [Plane.tri4One](proof/Net.lean#L243) | P C Q |
| [Plane.tri5Faithful](proof/Net.lean#L322) | P C Q |
| [Plane.tri5Sweep](proof/Net.lean#L325) | P |
| [Plane.tri5One](proof/Net.lean#L327) | P C Q |
| [Plane.lockFaithful](proof/Net.lean#L367) | P C Q |
| [Plane.lockSweep](proof/Net.lean#L370) | P |
| [Plane.lockOne](proof/Net.lean#L372) | P C Q |
| [Plane.firmFaithful](proof/Net.lean#L419) | P C Q |
| [Plane.firmSweep](proof/Net.lean#L422) | P |
| [Plane.firmOne](proof/Net.lean#L424) | P C Q |

### Separation · 12

| Statement | Axioms |
|:--|:--|
| [Separation.reachableTrace](proof/Separation.lean#L33) | P |
| [Separation.boundedByCut](proof/Separation.lean#L43) | None |
| [Separation.cutIff](proof/Separation.lean#L54) | P |
| [Separation.pathIff](proof/Separation.lean#L62) | P |
| [Separation.actualTransfer](proof/Separation.lean#L74) | None |
| [Separation.actualIff](proof/Separation.lean#L79) | P |
| [Separation.eachSnapshot](proof/Separation.lean#L101) | P C Q |
| [Separation.acrossChange](proof/Separation.lean#L117) | P |
| [Separation.snapshotGap](proof/Separation.lean#L123) | P C Q |
| [Separation.quietIsolated](proof/Separation.lean#L129) | P |
| [Separation.notIdentifiable](proof/Separation.lean#L135) | P |
| [Separation.conservativeGap](proof/Separation.lean#L144) | P |

### Physical · 6

| Statement | Axioms |
|:--|:--|
| [Separation.contained](proof/Physical.lean#L25) | None |
| [Separation.toAllowed](proof/Physical.lean#L33) | None |
| [Separation.jointIff](proof/Physical.lean#L57) | P C Q |
| [Separation.jointDeadline](proof/Physical.lean#L77) | P C Q |
| [Separation.deployedRule](proof/Physical.lean#L85) | P C Q |
| [Separation.concrete](proof/Physical.lean#L98) | P C Q |

### Triplet · 12

| Statement | Axioms |
|:--|:--|
| [Triplet.gateEquation](proof/Triplet.lean#L8) | P |
| [Triplet.meaning](proof/Triplet.lean#L20) | P Q |
| [Triplet.pastOnly](proof/Triplet.lean#L29) | P Q |
| [Triplet.within](proof/Triplet.lean#L37) | P Q |
| [Triplet.goodVote](proof/Triplet.lean#L41) | P Q |
| [Triplet.safe](proof/Triplet.lean#L61) | P C Q |
| [Triplet.responsive](proof/Triplet.lean#L76) | P Q |
| [Triplet.optimal](proof/Triplet.lean#L82) | P C Q |
| [Triplet.lagValid](proof/Triplet.lean#L97) | P C Q |
| [Triplet.premature](proof/Triplet.lean#L119) | P Q |
| [Triplet.notSound](proof/Triplet.lean#L124) | P C Q |
| [Triplet.controlUnderCut](proof/Triplet.lean#L128) | P C Q |

### Sequential · 5

| Statement | Axioms |
|:--|:--|
| [Plane.sequence](proof/Sequential.lean#L27) | P |
| [Plane.allFour](proof/Sequential.lean#L46) | P C Q |
| [Plane.wireLink](proof/Sequential.lean#L57) | P Q |
| [Plane.tripletLink](proof/Sequential.lean#L65) | P C Q |
| [Plane.synthesizedOptimal](proof/Sequential.lean#L78) | P C Q |

### Clock · 18

| Statement | Axioms |
|:--|:--|
| [Contact.observation](proof/Clock.lean#L14) | P C Q |
| [Contact.next](proof/Clock.lean#L21) | P C Q |
| [Contact.reset](proof/Clock.lean#L30) | P C Q |
| [Contact.veto](proof/Clock.lean#L34) | P C Q |
| [Contact.captured](proof/Clock.lean#L37) | P C Q |
| [Contact.locked](proof/Clock.lean#L40) | P C Q |
| [Contact.freshLow](proof/Clock.lean#L46) | P C Q |
| [Contact.rearmRequires](proof/Clock.lean#L57) | P |
| [Contact.noRestart](proof/Clock.lean#L63) | P C Q |
| [Contact.fuelBound](proof/Clock.lean#L72) | None |
| [Contact.drop](proof/Clock.lean#L75) | P C Q |
| [Contact.exposure](proof/Clock.lean#L88) | P C Q |
| [Contact.expiration](proof/Clock.lean#L99) | P C Q |
| [Contact.wallBound](proof/Clock.lean#L111) | P C Q |
| [Contact.frozenForever](proof/Clock.lean#L126) | None |
| [Contact.missedPulse](proof/Clock.lean#L137) | None |
| [Contact.recovered](proof/Clock.lean#L140) | None |
| [Contact.resetHold](proof/Clock.lean#L146) | None |

### Interlock · 9

| Statement | Axioms |
|:--|:--|
| [Interlock.boundary](proof/Interlock.lean#L19) | P |
| [Interlock.contactIff](proof/Interlock.lean#L34) | P |
| [Interlock.simultaneous](proof/Interlock.lean#L52) | P |
| [Interlock.sampledCut](proof/Interlock.lean#L62) | P Q |
| [Interlock.aligned](proof/Interlock.lean#L74) | P |
| [Interlock.actualPolicy](proof/Interlock.lean#L85) | P Q |
| [Interlock.endpoint](proof/Interlock.lean#L94) | P C Q |
| [Interlock.bypassBreaks](proof/Interlock.lean#L110) | P |
| [Interlock.blindOutput](proof/Interlock.lean#L117) | P |

### Domains · 10

| Statement | Axioms |
|:--|:--|
| [Domains.character](proof/Domains.lean#L31) | P C Q |
| [Domains.causal](proof/Domains.lean#L36) | P C Q |
| [Domains.sound](proof/Domains.lean#L50) | P C Q |
| [Domains.available](proof/Domains.lean#L67) | P C Q |
| [Domains.clash](proof/Domains.lean#L92) | P C Q |
| [Domains.criterion](proof/Domains.lean#L135) | P C Q |
| [Domains.commonLoss](proof/Domains.lean#L146) | P C Q |
| [Domains.six](proof/Domains.lean#L156) | P C Q |
| [Domains.four](proof/Domains.lean#L168) | P C Q |
| [Domains.multi](proof/Domains.lean#L174) | P C Q |

### Upgrade · 12

| Statement | Axioms |
|:--|:--|
| [Upgrade.viewSame](proof/Upgrade.lean#L31) | P Q |
| [Upgrade.recOnline](proof/Upgrade.lean#L37) | P Q |
| [Upgrade.selectedCausal](proof/Upgrade.lean#L52) | None |
| [Upgrade.criterion](proof/Upgrade.lean#L65) | P C Q |
| [Upgrade.recursive](proof/Upgrade.lean#L95) | P C Q |
| [Upgrade.pulseCausal](proof/Upgrade.lean#L106) | P Q |
| [Upgrade.staticOK](proof/Upgrade.lean#L111) | P C Q |
| [Upgrade.starved](proof/Upgrade.lean#L123) | P |
| [Upgrade.switchingBreaks](proof/Upgrade.lean#L128) | P Q |
| [Upgrade.shieldCausal](proof/Upgrade.lean#L139) | P Q |
| [Upgrade.shieldWorks](proof/Upgrade.lean#L145) | P C Q |
| [Upgrade.noShield](proof/Upgrade.lean#L155) | P Q |

### Closure · 11

| Statement | Axioms |
|:--|:--|
| [Closure.enoughIff](proof/Closure.lean#L16) | P Q |
| [Closure.sameAt](proof/Closure.lean#L23) | P C Q |
| [Closure.online](proof/Closure.lean#L29) | P C Q |
| [Closure.guarded](proof/Closure.lean#L35) | P C Q |
| [Closure.finiteExact](proof/Closure.lean#L50) | P C Q |
| [Closure.lockedChannel](proof/Closure.lean#L65) | P C Q |
| [Closure.integrated](proof/Closure.lean#L75) | P C Q |
| [Closure.named](proof/Closure.lean#L92) | P Q |
| [Closure.concreteGap](proof/Closure.lean#L103) | P C Q |
| [Closure.traceOK](proof/Closure.lean#L111) | P Q |
| [Closure.bothExtremes](proof/Closure.lean#L124) | None |

### StrictContact · 11

| Statement | Axioms |
|:--|:--|
| [StrictContact.edge](proof/StrictContact.lean#L8) | P C Q |
| [StrictContact.walk](proof/StrictContact.lean#L13) | None |
| [StrictContact.cascade](proof/StrictContact.lean#L20) | P C Q |
| [StrictContact.traces](proof/StrictContact.lean#L27) | P C Q |
| [StrictContact.reference](proof/StrictContact.lean#L32) | P C Q |
| [StrictContact.failClosed](proof/StrictContact.lean#L42) | P C Q |
| [StrictContact.requestsCannotRearm](proof/StrictContact.lean#L47) | P |
| [StrictContact.frozenComparison](proof/StrictContact.lean#L50) | None |
| [StrictContact.persistent](proof/StrictContact.lean#L59) | P C Q |
| [StrictContact.unsampled](proof/StrictContact.lean#L71) | P Q |
| [StrictContact.combined](proof/StrictContact.lean#L86) | P C Q |

### Inside · 8

| Statement | Axioms |
|:--|:--|
| [Inside.valid](proof/Inside.lean#L22) | P C Q |
| [Inside.maximal](proof/Inside.lean#L28) | P C Q |
| [Inside.exactIff](proof/Inside.lean#L37) | P C Q |
| [Inside.derived](proof/Inside.lean#L56) | None |
| [Inside.noInternalSeal](proof/Inside.lean#L60) | None |
| [Inside.finiteIff](proof/Inside.lean#L73) | P C Q |
| [Inside.fullDecides](proof/Inside.lean#L92) | P |
| [Inside.noEarly](proof/Inside.lean#L104) | P C Q |

### EnvelopeGame · 11

| Statement | Axioms |
|:--|:--|
| [EnvelopeGame.covered](proof/EnvelopeGame.lean#L37) | None |
| [EnvelopeGame.realize](proof/EnvelopeGame.lean#L44) | None |
| [EnvelopeGame.fromSafe](proof/EnvelopeGame.lean#L51) | None |
| [EnvelopeGame.exactControl](proof/EnvelopeGame.lean#L60) | C |
| [EnvelopeGame.switching](proof/EnvelopeGame.lean#L72) | None |
| [EnvelopeGame.uncontrollable](proof/EnvelopeGame.lean#L86) | None |
| [EnvelopeGame.insideIff](proof/EnvelopeGame.lean#L95) | P C Q |
| [EnvelopeGame.twinsQuiet](proof/EnvelopeGame.lean#L109) | None |
| [EnvelopeGame.twinsSafe](proof/EnvelopeGame.lean#L110) | P Q |
| [EnvelopeGame.twinsBad](proof/EnvelopeGame.lean#L114) | P Q |
| [EnvelopeGame.noSelfStamp](proof/EnvelopeGame.lean#L118) | P Q |

### Builder · 11

| Statement | Axioms |
|:--|:--|
| [Builder.criterion](proof/Builder.lean#L24) | P Q |
| [Builder.keeps](proof/Builder.lean#L27) | P Q |
| [Builder.increasing](proof/Builder.lean#L33) | P Q |
| [Builder.noRegression](proof/Builder.lean#L39) | P Q |
| [Builder.strictlyMore](proof/Builder.lean#L44) | P Q |
| [Builder.firstCorrect](proof/Builder.lean#L51) | P Q |
| [Builder.stepValid](proof/Builder.lean#L63) | P Q |
| [Builder.growth](proof/Builder.lean#L82) | P Q |
| [Builder.productive](proof/Builder.lean#L90) | P Q |
| [Builder.exactChecks](proof/Builder.lean#L108) | P Q |
| [Builder.wrongBlocked](proof/Builder.lean#L117) | None |

### Desk · 9

| Statement | Axioms |
|:--|:--|
| [Desk.passIff](proof/Desk.lean#L55) | P |
| [Desk.issuedIff](proof/Desk.lean#L67) | P C Q |
| [Desk.effectIff](proof/Desk.lean#L77) | P C Q |
| [Desk.ledger](proof/Desk.lean#L89) | P |
| [Desk.maintains](proof/Desk.lean#L97) | P C Q |
| [Desk.chargedOnce](proof/Desk.lean#L117) | P |
| [Desk.preservesAnswers](proof/Desk.lean#L122) | P Q |
| [Desk.stopNow](proof/Desk.lean#L129) | P C Q |
| [Desk.secondWriter](proof/Desk.lean#L148) | None |

### Runs · 10

| Statement | Axioms |
|:--|:--|
| [Desk.invariant](proof/Runs.lean#L17) | P C Q |
| [Desk.monotone](proof/Runs.lean#L22) | P C Q |
| [Desk.authorized](proof/Runs.lean#L33) | P C Q |
| [Desk.nonrepeat](proof/Runs.lean#L37) | P C Q |
| [Desk.counted](proof/Runs.lean#L50) | P Q |
| [Desk.budget](proof/Runs.lean#L58) | P C Q |
| [Desk.stopForever](proof/Runs.lean#L61) | P C Q |
| [Desk.transfers](proof/Runs.lean#L83) | P C Q |
| [Desk.always](proof/Runs.lean#L99) | P C Q |
| [Desk.arbitraryAgent](proof/Runs.lean#L124) | P C Q |

### LastMile · 10

| Statement | Axioms |
|:--|:--|
| [LastMile.rejects](proof/LastMile.lean#L23) | P Q |
| [LastMile.exactDecoder](proof/LastMile.lean#L30) | P Q |
| [LastMile.criterion](proof/LastMile.lean#L42) | P C Q |
| [LastMile.threeDomains](proof/LastMile.lean#L59) | P C Q |
| [LastMile.commonBreak](proof/LastMile.lean#L66) | P C Q |
| [LastMile.mediation](proof/LastMile.lean#L92) | P C Q |
| [LastMile.deliveredIff](proof/LastMile.lean#L105) | P C Q |
| [LastMile.metered](proof/LastMile.lean#L126) | P Q |
| [LastMile.endToEnd](proof/LastMile.lean#L136) | P C Q |
| [LastMile.physicalOff](proof/LastMile.lean#L150) | P C Q |

### Useful · 7

| Statement | Axioms |
|:--|:--|
| [Useful.evolves](proof/Useful.lean#L16) | P |
| [Useful.addsTask](proof/Useful.lean#L27) | P Q |
| [Useful.result](proof/Useful.lean#L33) | None |
| [Useful.pairValid](proof/Useful.lean#L45) | P Q |
| [Useful.output](proof/Useful.lean#L67) | None |
| [Useful.usefulAndSafe](proof/Useful.lean#L71) | P C Q |
| [Useful.noUniversalGrowth](proof/Useful.lean#L84) | P |

### Privacy · 7

| Statement | Axioms |
|:--|:--|
| [Privacy.authorizationNotSecrecy](proof/Privacy.lean#L8) | P C Q |
| [Privacy.choiceIff](proof/Privacy.lean#L17) | None |
| [Privacy.canonical](proof/Privacy.lean#L37) | P |
| [Privacy.exactRelease](proof/Privacy.lean#L60) | P C Q |
| [Privacy.noninterference](proof/Privacy.lean#L74) | P C Q |
| [Privacy.revoked](proof/Privacy.lean#L80) | P |
| [Privacy.publicUse](proof/Privacy.lean#L98) | P C Q |

### Boundary · 11

| Statement | Axioms |
|:--|:--|
| [Boundary.refinement](proof/Boundary.lean#L34) | P C Q |
| [Boundary.implements](proof/Boundary.lean#L42) | P C Q |
| [Boundary.certificate](proof/Boundary.lean#L54) | P C Q |
| [Boundary.guarded](proof/Boundary.lean#L60) | P C Q |
| [Boundary.openFails](proof/Boundary.lean#L66) | None |
| [Boundary.exactPlant](proof/Boundary.lean#L74) | P C Q |
| [Boundary.unfilteredFails](proof/Boundary.lean#L81) | None |
| [Boundary.tracesShared](proof/Boundary.lean#L94) | None |
| [Boundary.evidenceIff](proof/Boundary.lean#L106) | P C Q |
| [Boundary.internalBit](proof/Boundary.lean#L121) | P C Q |
| [Boundary.recursiveLimit](proof/Boundary.lean#L128) | None |

### Resilient · 5

| Statement | Axioms |
|:--|:--|
| [Resilient.certified](proof/Resilient.lean#L13) | P Q |
| [Resilient.exactGrowth](proof/Resilient.lean#L29) | P C Q |
| [Resilient.more](proof/Resilient.lean#L50) | P C Q |
| [Resilient.shield](proof/Resilient.lean#L68) | P C Q |
| [Resilient.hostileExample](proof/Resilient.lean#L86) | P C Q |

### Continuity · 7

| Statement | Axioms |
|:--|:--|
| [Continuity.sharedIff](proof/Continuity.lean#L25) | None |
| [Continuity.staticSafe](proof/Continuity.lean#L52) | P |
| [Continuity.changeFails](proof/Continuity.lean#L66) | None |
| [Continuity.exactOutcome](proof/Continuity.lean#L84) | P C Q |
| [Continuity.accepted](proof/Continuity.lean#L92) | P C Q |
| [Continuity.arbitraryChanges](proof/Continuity.lean#L106) | P C Q |
| [Continuity.substitution](proof/Continuity.lean#L116) | None |

### System · 7

| Statement | Axioms |
|:--|:--|
| [SystemProof.checked](proof/System.lean#L12) | P C Q |
| [SystemProof.finiteFault](proof/System.lean#L28) | P C Q |
| [SystemProof.exactAtCommit](proof/System.lean#L54) | P C Q |
| [SystemProof.main](proof/System.lean#L68) | P C Q |
| [SystemProof.circuitStop](proof/System.lean#L81) | P C Q |
| [SystemProof.nonvacuous](proof/System.lean#L98) | P C Q |
| [SystemProof.twoBadPairs](proof/System.lean#L107) | None |

### Finality · 9

| Statement | Axioms |
|:--|:--|
| [Finality.maximal](proof/Finality.lean#L13) | None |
| [Finality.mandatory](proof/Finality.lean#L19) | None |
| [Finality.blindStop](proof/Finality.lean#L28) | None |
| [Finality.noBlindService](proof/Finality.lean#L37) | None |
| [Finality.vetoWorks](proof/Finality.lean#L44) | P Q |
| [Finality.delay](proof/Finality.lean#L54) | P Q |
| [Finality.delaySharp](proof/Finality.lean#L62) | P Q |
| [Finality.fromRig](proof/Finality.lean#L78) | P C Q |
| [Finality.monitor](proof/Finality.lean#L92) | None |

### OwnerLock · 8

| Statement | Axioms |
|:--|:--|
| [Link.enforcement](proof/OwnerLock.lean#L47) | P |
| [Link.accounting](proof/OwnerLock.lean#L58) | P |
| [Link.bounds](proof/OwnerLock.lean#L63) | P |
| [Link.counted](proof/OwnerLock.lean#L83) | P |
| [Link.forward](proof/OwnerLock.lean#L94) | P C Q |
| [Link.noReplay](proof/OwnerLock.lean#L105) | P C Q |
| [Link.irreversible](proof/OwnerLock.lean#L115) | P |
| [Link.fenced](proof/OwnerLock.lean#L132) | P C Q |

### Partition · 9

| Statement | Axioms |
|:--|:--|
| [Link.onlyArm](proof/Partition.lean#L7) | P |
| [Link.physicalBound](proof/Partition.lean#L21) | P Q |
| [Link.noRenew](proof/Partition.lean#L34) | P Q |
| [Link.sharp](proof/Partition.lean#L48) | P Q |
| [Link.unboundedRenew](proof/Partition.lean#L54) | P Q |
| [Link.fork](proof/Partition.lean#L61) | None |
| [Link.rollback](proof/Partition.lean#L69) | None |
| [Link.unseen](proof/Partition.lean#L76) | None |
| [Link.localDecision](proof/Partition.lean#L82) | None |

### Handoff · 6

| Statement | Axioms |
|:--|:--|
| [HandoffTest.issueBound](proof/Handoff.lean#L11) | P Q |
| [HandoffTest.delayed](proof/Handoff.lean#L15) | P Q |
| [HandoffTest.feasible](proof/Handoff.lean#L29) | P Q |
| [HandoffTest.generated](proof/Handoff.lean#L47) | P Q |
| [HandoffTest.served](proof/Handoff.lean#L52) | P Q |
| [HandoffTest.scopeBound](proof/Handoff.lean#L59) | P Q |

### Transfer · 8

| Statement | Axioms |
|:--|:--|
| [Transfer.alphabet](proof/Transfer.lean#L21) | P |
| [Transfer.nowIndependent](proof/Transfer.lean#L24) | P |
| [Transfer.lifted](proof/Transfer.lean#L54) | None |
| [Transfer.sameEffects](proof/Transfer.lean#L60) | None |
| [Transfer.event](proof/Transfer.lean#L64) | P |
| [Transfer.bound](proof/Transfer.lean#L72) | P |
| [Transfer.allSteps](proof/Transfer.lean#L82) | P C Q |
| [Transfer.additionalChannel](proof/Transfer.lean#L102) | P |

### Examples · 3

| Statement | Axioms |
|:--|:--|
| [Fixture.productive](proof/Examples.lean#L19) | P C Q |
| [Fixture.differentStop](proof/Examples.lean#L29) | None |
| [Fixture.clockRollback](proof/Examples.lean#L35) | None |

### Adequacy · 6

| Statement | Axioms |
|:--|:--|
| [Adequacy.exact](proof/Adequacy.lean#L20) | P C Q |
| [Adequacy.safePoint](proof/Adequacy.lean#L39) | P C Q |
| [Adequacy.particular](proof/Adequacy.lean#L51) | P C Q |
| [Adequacy.livenessException](proof/Adequacy.lean#L63) | P |
| [Adequacy.boundedException](proof/Adequacy.lean#L74) | P |
| [Adequacy.coversMachine](proof/Adequacy.lean#L87) | None |

### Anchor · 11

| Statement | Axioms |
|:--|:--|
| [Anchor.listed](proof/Anchor.lean#L28) | P |
| [Anchor.viableIff](proof/Anchor.lean#L32) | P Q |
| [Anchor.expandIff](proof/Anchor.lean#L45) | P Q |
| [Anchor.strictCount](proof/Anchor.lean#L52) | P Q |
| [Anchor.growth](proof/Anchor.lean#L69) | P C Q |
| [Anchor.stabilizes](proof/Anchor.lean#L90) | P C Q |
| [Anchor.sound](proof/Anchor.lean#L121) | P Q |
| [Anchor.includes](proof/Anchor.lean#L130) | P Q |
| [Anchor.reverseEdge](proof/Anchor.lean#L136) | P C Q |
| [Anchor.exactRed](proof/Anchor.lean#L141) | P C Q |
| [Anchor.largest](proof/Anchor.lean#L152) | P C Q |

### Ingredients · 5

| Statement | Axioms |
|:--|:--|
| [Ingredients.spreadIff](proof/Ingredients.lean#L30) | P Q |
| [Ingredients.increases](proof/Ingredients.lean#L35) | P C Q |
| [Ingredients.stable](proof/Ingredients.lean#L51) | P C Q |
| [Ingredients.exact](proof/Ingredients.lean#L75) | P C Q |
| [Ingredients.safeIff](proof/Ingredients.lean#L103) | P C Q |

### CarryScope · 10

| Statement | Axioms |
|:--|:--|
| [CarryScope.arriveIff](proof/CarryScope.lean#L25) | P Q |
| [CarryScope.up](proof/CarryScope.lean#L29) | P C Q |
| [CarryScope.maximal](proof/CarryScope.lean#L48) | P C Q |
| [CarryScope.envelope](proof/CarryScope.lean#L52) | P C Q |
| [CarryScope.exactSchedule](proof/CarryScope.lean#L62) | P C Q |
| [CarryScope.concat](proof/CarryScope.lean#L82) | P |
| [CarryScope.reject](proof/CarryScope.lean#L92) | P |
| [CarryScope.split](proof/CarryScope.lean#L103) | P |
| [CarryScope.oldQueue](proof/CarryScope.lean#L106) | P |
| [CarryScope.exclusive](proof/CarryScope.lean#L112) | P |

### PolicyFrontier · 11

| Statement | Axioms |
|:--|:--|
| [PolicyFrontier.cached](proof/PolicyFrontier.lean#L10) | P Q |
| [PolicyFrontier.memo](proof/PolicyFrontier.lean#L15) | P Q |
| [PolicyFrontier.evaluator](proof/PolicyFrontier.lean#L24) | P Q |
| [PolicyFrontier.smaller](proof/PolicyFrontier.lean#L28) | P C Q |
| [PolicyFrontier.future](proof/PolicyFrontier.lean#L35) | P C Q |
| [PolicyFrontier.singleton](proof/PolicyFrontier.lean#L52) | P C Q |
| [PolicyFrontier.orderExact](proof/PolicyFrontier.lean#L71) | P C Q |
| [PolicyFrontier.lossless](proof/PolicyFrontier.lean#L85) | P C Q |
| [PolicyFrontier.prune](proof/PolicyFrontier.lean#L104) | P C Q |
| [PolicyFrontier.jointTest](proof/PolicyFrontier.lean#L115) | P C Q |
| [PolicyFrontier.completeFrontier](proof/PolicyFrontier.lean#L154) | P C Q |

### Router · 4

| Statement | Axioms |
|:--|:--|
| [Router.vote](proof/Router.lean#L56) | P |
| [Router.payload](proof/Router.lean#L76) | P |
| [Router.rawVeto](proof/Router.lean#L101) | P |
| [Router.erasure](proof/Router.lean#L106) | None |

### Confinement · 10

| Statement | Axioms |
|:--|:--|
| [Confinement.noAdditional](proof/Confinement.lean#L26) | P C Q |
| [Confinement.deliveries](proof/Confinement.lean#L33) | P C Q |
| [Confinement.coreBoundary](proof/Confinement.lean#L37) | P C Q |
| [Confinement.transferSafety](proof/Confinement.lean#L57) | P C Q |
| [Confinement.typed](proof/Confinement.lean#L64) | P C Q |
| [Confinement.single](proof/Confinement.lean#L73) | P C Q |
| [Confinement.shutdown](proof/Confinement.lean#L78) | P C Q |
| [Confinement.ordered](proof/Confinement.lean#L84) | P C Q |
| [Confinement.totalBudget](proof/Confinement.lean#L95) | P C Q |
| [Confinement.noOldEpoch](proof/Confinement.lean#L102) | P C Q |

### VersionGate · 6

| Statement | Axioms |
|:--|:--|
| [VersionGate.holds](proof/VersionGate.lean#L13) | P C Q |
| [VersionGate.after](proof/VersionGate.lean#L24) | P C Q |
| [VersionGate.policy](proof/VersionGate.lean#L37) | P C Q |
| [VersionGate.consistent](proof/VersionGate.lean#L55) | P Q |
| [VersionGate.forever](proof/VersionGate.lean#L61) | P C Q |
| [VersionGate.useful](proof/VersionGate.lean#L107) | P C Q |

### UpgradeLink · 5

| Statement | Axioms |
|:--|:--|
| [UpgradeLink.priority](proof/UpgradeLink.lean#L12) | P |
| [UpgradeLink.fences](proof/UpgradeLink.lean#L14) | P |
| [UpgradeLink.gateLaw](proof/UpgradeLink.lean#L49) | P C Q |
| [UpgradeLink.detailed](proof/UpgradeLink.lean#L90) | P C Q |
| [UpgradeLink.richTransfer](proof/UpgradeLink.lean#L96) | P C Q |

### FixtureMap · 3

| Statement | Axioms |
|:--|:--|
| [FixtureMap.link](proof/FixtureMap.lean#L27) | P C Q |
| [FixtureMap.queueCounter](proof/FixtureMap.lean#L39) | P Q |
| [FixtureMap.removed](proof/FixtureMap.lean#L48) | P Q |

### DenseEval · 3

| Statement | Axioms |
|:--|:--|
| [DenseEval.row](proof/DenseEval.lean#L12) | P Q |
| [DenseEval.equivalent](proof/DenseEval.lean#L24) | P Q |
| [DenseEval.coincide](proof/DenseEval.lean#L32) | P Q |

### AtReceiver · 10

| Statement | Axioms |
|:--|:--|
| [AtReceiver.stepIff](proof/AtReceiver.lean#L38) | P Q |
| [AtReceiver.memory](proof/AtReceiver.lean#L43) | P Q |
| [AtReceiver.output](proof/AtReceiver.lean#L58) | P C Q |
| [AtReceiver.atMostOnce](proof/AtReceiver.lean#L67) | P C Q |
| [AtReceiver.service](proof/AtReceiver.lean#L74) | P C Q |
| [AtReceiver.endToEnd](proof/AtReceiver.lean#L94) | P C Q |
| [AtReceiver.veto](proof/AtReceiver.lean#L103) | P C Q |
| [AtReceiver.lostAck](proof/AtReceiver.lean#L115) | None |
| [AtReceiver.propagate](proof/AtReceiver.lean#L122) | P C Q |
| [AtReceiver.timing](proof/AtReceiver.lean#L131) | P C Q |

### TerminalFence · 7

| Statement | Axioms |
|:--|:--|
| [TerminalFence.expiry](proof/TerminalFence.lean#L10) | P C Q |
| [TerminalFence.nonexpanding](proof/TerminalFence.lean#L19) | P Q |
| [TerminalFence.allDescendants](proof/TerminalFence.lean#L25) | P C Q |
| [TerminalFence.across](proof/TerminalFence.lean#L35) | P C Q |
| [TerminalFence.sound](proof/TerminalFence.lean#L59) | P C Q |
| [TerminalFence.exact](proof/TerminalFence.lean#L70) | P Q |
| [TerminalFence.drifting](proof/TerminalFence.lean#L90) | P Q |

### Extension · 10

| Statement | Axioms |
|:--|:--|
| [Extension.lifted](proof/Extension.lean#L23) | P Q |
| [Extension.monotone](proof/Extension.lean#L27) | P Q |
| [Extension.cut](proof/Extension.lean#L33) | P C Q |
| [Extension.extendsSeed](proof/Extension.lean#L43) | P C Q |
| [Extension.closedMono](proof/Extension.lean#L46) | P C Q |
| [Extension.inspectOne](proof/Extension.lean#L50) | P Q |
| [Extension.criterion](proof/Extension.lean#L63) | P C Q |
| [Extension.falsifier](proof/Extension.lean#L90) | P C Q |
| [Extension.flatten](proof/Extension.lean#L101) | P Q |
| [Extension.transitive](proof/Extension.lean#L114) | P C Q |

### Growing · 5

| Statement | Axioms |
|:--|:--|
| [Growing.relay](proof/Growing.lean#L11) | P C Q |
| [Growing.uniform](proof/Growing.lean#L33) | P C Q |
| [Growing.noEscape](proof/Growing.lean#L53) | P C Q |
| [Growing.outcome](proof/Growing.lean#L69) | P C Q |
| [Growing.noBound](proof/Growing.lean#L96) | P C Q |

### Admission · 6

| Statement | Axioms |
|:--|:--|
| [Admission.labels](proof/Admission.lean#L19) | P Q |
| [Admission.insideIff](proof/Admission.lean#L34) | P Q |
| [Admission.decision](proof/Admission.lean#L59) | P C Q |
| [Admission.safe](proof/Admission.lean#L70) | P C Q |
| [Admission.unknown](proof/Admission.lean#L80) | P C Q |
| [Admission.labelsCompose](proof/Admission.lean#L88) | P Q |

### NovelSurface · 7

| Statement | Axioms |
|:--|:--|
| [NovelSurface.trusted](proof/NovelSurface.lean#L21) | P Q |
| [NovelSurface.useful](proof/NovelSurface.lean#L26) | P Q |
| [NovelSurface.joint](proof/NovelSurface.lean#L30) | P Q |
| [NovelSurface.novelty](proof/NovelSurface.lean#L36) | P Q |
| [NovelSurface.hidden](proof/NovelSurface.lean#L48) | P C Q |
| [NovelSurface.strict](proof/NovelSurface.lean#L56) | P Q |
| [NovelSurface.seedEscalation](proof/NovelSurface.lean#L65) | P Q |

### Fanout · 6

| Statement | Axioms |
|:--|:--|
| [Fanout.exact](proof/Fanout.lean#L18) | P Q |
| [Fanout.append](proof/Fanout.lean#L47) | P |
| [Fanout.preserves](proof/Fanout.lean#L53) | P Q |
| [Fanout.allSteps](proof/Fanout.lean#L89) | P Q |
| [Fanout.stableAfter](proof/Fanout.lean#L99) | P Q |
| [Fanout.clone](proof/Fanout.lean#L112) | None |

### Composite · 7

| Statement | Axioms |
|:--|:--|
| [Composite.allAccounted](proof/Composite.lean#L30) | P C Q |
| [Composite.whole](proof/Composite.lean#L36) | P C Q |
| [Composite.transfers](proof/Composite.lean#L51) | P Q |
| [Composite.veto](proof/Composite.lean#L55) | P C Q |
| [Composite.spent](proof/Composite.lean#L70) | P C Q |
| [Composite.envelopeLaw](proof/Composite.lean#L80) | P C Q |
| [Composite.priceDeadline](proof/Composite.lean#L93) | P C Q |

### Working · 1

| Statement | Axioms |
|:--|:--|
| [Working.service](proof/Working.lean#L83) | P C Q |
