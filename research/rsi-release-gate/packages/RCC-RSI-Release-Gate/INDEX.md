# Theorem and lemma index

474 explicitly named statements · 55 additions / 419 inherited. All 982 scanned declarations: [JSON](logs/INDEX.json); [Lean output](logs/Dependencies.log). Lines are 1-based. Each entry shows the complete reported axiom set for the declaration.

## Release gate additions


### GrantTime

- [GrantTime.exactWindow](proof/GrantTime.lean#L26) — Classical.choice, Quot.sound, propext
- [GrantTime.feasible](proof/GrantTime.lean#L36) — Classical.choice, Quot.sound, propext
- [GrantTime.emergencyReserve](proof/GrantTime.lean#L45) — Classical.choice, Quot.sound, propext
- [GrantTime.sharp](proof/GrantTime.lean#L57) — none
- [GrantTime.unboundedSkew](proof/GrantTime.lean#L59) — Classical.choice, Quot.sound, propext

### EvidenceScope

- [EvidenceScope.topology](proof/EvidenceScope.lean#L32) — Classical.choice, Quot.sound, propext
- [EvidenceScope.applies](proof/EvidenceScope.lean#L39) — Classical.choice, Quot.sound, propext
- [EvidenceScope.coverage](proof/EvidenceScope.lean#L54) — Classical.choice, Quot.sound, propext
- [EvidenceScope.quietReceipt](proof/EvidenceScope.lean#L68) — Quot.sound, propext
- [EvidenceScope.ids](proof/EvidenceScope.lean#L77) — none

### Release

- [Release.scoreLaw](proof/Release.lean#L40) — Quot.sound, propext
- [Release.noLoss](proof/Release.lean#L44) — Quot.sound, propext
- [Release.dispatch](proof/Release.lean#L98) — propext
- [Release.exactDecision](proof/Release.lean#L120) — Classical.choice, Quot.sound, propext
- [Release.missingRole](proof/Release.lean#L132) — Classical.choice, Quot.sound, propext
- [Release.mismatch](proof/Release.lean#L136) — Classical.choice, Quot.sound, propext
- [Release.stale](proof/Release.lean#L140) — Classical.choice, Quot.sound, propext

### Assurance

- [Assurance.physicalTail](proof/Assurance.lean#L35) — Classical.choice, Quot.sound, propext
- [Assurance.witnessedTrip](proof/Assurance.lean#L43) — Classical.choice, Quot.sound, propext
- [Assurance.futureReserve](proof/Assurance.lean#L52) — Classical.choice, Quot.sound, propext
- [Assurance.universalTail](proof/Assurance.lean#L68) — Classical.choice, Quot.sound, propext
- [Assurance.integrated](proof/Assurance.lean#L75) — Classical.choice, Quot.sound, propext

### Lineage

- [Lineage.refused](proof/Lineage.lean#L21) — propext
- [Lineage.halted](proof/Lineage.lean#L25) — Classical.choice, Quot.sound, propext
- [Lineage.accepted](proof/Lineage.lean#L33) — propext
- [Lineage.noReplay](proof/Lineage.lean#L46) — Classical.choice, Quot.sound, propext
- [Lineage.monotone](proof/Lineage.lean#L55) — Classical.choice, Quot.sound, propext
- [Lineage.retired](proof/Lineage.lean#L70) — Classical.choice, Quot.sound, propext
- [Lineage.witness](proof/Lineage.lean#L88) — propext
- [Lineage.pool](proof/Lineage.lean#L105) — Classical.choice, Quot.sound, propext
- [Lineage.noNewExposure](proof/Lineage.lean#L129) — Classical.choice, Quot.sound, propext

### Service

- [Service.timed](proof/Service.lean#L42) — Classical.choice, Quot.sound, propext
- [Service.fullIfSilent](proof/Service.lean#L57) — Classical.choice, Quot.sound, propext
- [Service.retrospective](proof/Service.lean#L73) — Classical.choice, Quot.sound, propext
- [Service.strictIff](proof/Service.lean#L83) — propext
- [Service.prospective](proof/Service.lean#L87) — Classical.choice, Quot.sound, propext
- [Service.releaseCase](proof/Service.lean#L100) — Classical.choice, Quot.sound, propext

### CaseStudy

- [CaseStudy.accepts](proof/CaseStudy.lean#L13) — propext
- [CaseStudy.positive](proof/CaseStudy.lean#L70) — Classical.choice, Quot.sound, propext
- [CaseStudy.grows](proof/CaseStudy.lean#L77) — Classical.choice, Quot.sound, propext
- [CaseStudy.laterFailure](proof/CaseStudy.lean#L84) — Classical.choice, Quot.sound, propext
- [CaseStudy.depleted](proof/CaseStudy.lean#L95) — propext
- [CaseStudy.rejectedCases](proof/CaseStudy.lean#L99) — propext

### Burst

- [Burst.widen](proof/Burst.lean#L14) — Quot.sound, propext
- [Burst.reduce](proof/Burst.lean#L17) — Quot.sound, propext
- [Burst.emptyPulse](proof/Burst.lean#L23) — Quot.sound, propext
- [Burst.exact](proof/Burst.lean#L34) — Classical.choice, Quot.sound, propext
- [Burst.separation](proof/Burst.lean#L48) — Classical.choice, Quot.sound, propext
- [Burst.profile](proof/Burst.lean#L57) — Classical.choice, Quot.sound, propext
- [Burst.decision](proof/Burst.lean#L70) — propext

### Deployment

- [Deployment.one](proof/Deployment.lean#L44) — Classical.choice, Quot.sound, propext
- [Deployment.fleetLaw](proof/Deployment.lean#L79) — Classical.choice, Quot.sound, propext
- [Deployment.timeOfEffect](proof/Deployment.lean#L100) — Classical.choice, Quot.sound, propext
- [Deployment.resetCounter](proof/Deployment.lean#L118) — Classical.choice, Quot.sound, propext
- [Deployment.feasible](proof/Deployment.lean#L174) — Classical.choice, Quot.sound, propext
## Unchanged ancestors


### Count

- [Window.bounded](proof/Count.lean#L10) — Quot.sound, propext
- [Window.subcount](proof/Count.lean#L15) — Quot.sound, propext
- [Window.countEq](proof/Count.lean#L27) — Quot.sound, propext
- [Window.countZero](proof/Count.lean#L33) — Quot.sound, propext
- [Window.census](proof/Count.lean#L42) — Quot.sound, propext
- [Window.takeCount](proof/Count.lean#L54) — Quot.sound, propext
- [Window.skipCount](proof/Count.lean#L62) — Quot.sound, propext
- [Window.cutSize](proof/Count.lean#L68) — Quot.sound, propext

### Observation

- [Window.closes](proof/Observation.lean#L23) — Quot.sound, propext
- [Window.later](proof/Observation.lean#L33) — none
- [Window.ruleCausal](proof/Observation.lean#L74) — Quot.sound, propext
- [Window.ruleSound](proof/Observation.lean#L84) — Classical.choice, Quot.sound, propext
- [Window.ruleProgress](proof/Observation.lean#L104) — Classical.choice, Quot.sound, propext
- [Window.sufficient](proof/Observation.lean#L124) — Classical.choice, Quot.sound, propext

### Collision

- [Window.hiddenLegal](proof/Collision.lean#L10) — Quot.sound, propext
- [Window.neverClear](proof/Collision.lean#L15) — Quot.sound, propext
- [Window.emptyLegal](proof/Collision.lean#L20) — none
- [Window.alwaysClear](proof/Collision.lean#L23) — none
- [Window.delayed](proof/Collision.lean#L28) — Classical.choice, Quot.sound, propext
- [Window.goodActual](proof/Collision.lean#L44) — Quot.sound, propext
- [Window.badActual](proof/Collision.lean#L47) — Classical.choice, Quot.sound, propext
- [Window.agree](proof/Collision.lean#L50) — propext
- [Window.goodAllowed](proof/Collision.lean#L55) — Quot.sound, propext
- [Window.badAllowed](proof/Collision.lean#L80) — Classical.choice, Quot.sound, propext
- [Window.impossible](proof/Collision.lean#L107) — Classical.choice, Quot.sound, propext
- [Window.exactWindow](proof/Collision.lean#L117) — Classical.choice, Quot.sound, propext

### Deadline

- [Window.orderStat](proof/Deadline.lean#L8) — Classical.choice, Quot.sound, propext
- [Window.deadline](proof/Deadline.lean#L38) — Classical.choice, Quot.sound, propext
- [Window.leastDeadline](proof/Deadline.lean#L43) — Classical.choice, Quot.sound, propext
- [Window.tooFew](proof/Deadline.lean#L50) — Classical.choice, Quot.sound, propext
- [Window.three](proof/Deadline.lean#L58) — Classical.choice, Quot.sound, propext
- [Window.pair](proof/Deadline.lean#L62) — Classical.choice, Quot.sound, propext
- [Window.genuineAllowed](proof/Deadline.lean#L69) — Quot.sound, propext
- [Window.unboundedDelay](proof/Deadline.lean#L83) — Quot.sound, propext

### Separation

- [Separation.reachableTrace](proof/Separation.lean#L33) — propext
- [Separation.boundedByCut](proof/Separation.lean#L43) — none
- [Separation.cutIff](proof/Separation.lean#L54) — propext
- [Separation.pathIff](proof/Separation.lean#L62) — propext
- [Separation.actualTransfer](proof/Separation.lean#L74) — none
- [Separation.actualIff](proof/Separation.lean#L79) — propext
- [Separation.eachSnapshot](proof/Separation.lean#L101) — Classical.choice, Quot.sound, propext
- [Separation.acrossChange](proof/Separation.lean#L117) — propext
- [Separation.snapshotGap](proof/Separation.lean#L123) — Classical.choice, Quot.sound, propext
- [Separation.quietIsolated](proof/Separation.lean#L129) — propext
- [Separation.notIdentifiable](proof/Separation.lean#L135) — propext
- [Separation.conservativeGap](proof/Separation.lean#L144) — propext

### Physical

- [Separation.contained](proof/Physical.lean#L25) — none
- [Separation.toAllowed](proof/Physical.lean#L33) — none
- [Separation.jointIff](proof/Physical.lean#L57) — Classical.choice, Quot.sound, propext
- [Separation.jointDeadline](proof/Physical.lean#L77) — Classical.choice, Quot.sound, propext
- [Separation.deployedRule](proof/Physical.lean#L85) — Classical.choice, Quot.sound, propext
- [Separation.concrete](proof/Physical.lean#L98) — Classical.choice, Quot.sound, propext

### Guard

- [Guard.hardCut](proof/Guard.lean#L50) — propext
- [Guard.demandOnly](proof/Guard.lean#L53) — propext
- [Guard.hostInvariant](proof/Guard.lean#L58) — propext
- [Guard.retiredTrace](proof/Guard.lean#L66) — Quot.sound, propext
- [Guard.stopped](proof/Guard.lean#L77) — Quot.sound, propext
- [Guard.lease](proof/Guard.lean#L93) — Quot.sound, propext
- [Guard.effective](proof/Guard.lean#L144) — propext
- [Guard.coldException](proof/Guard.lean#L149) — propext

### Triplet

- [Triplet.gateEquation](proof/Triplet.lean#L8) — propext
- [Triplet.meaning](proof/Triplet.lean#L20) — Quot.sound, propext
- [Triplet.pastOnly](proof/Triplet.lean#L29) — Quot.sound, propext
- [Triplet.within](proof/Triplet.lean#L37) — Quot.sound, propext
- [Triplet.goodVote](proof/Triplet.lean#L41) — Quot.sound, propext
- [Triplet.safe](proof/Triplet.lean#L61) — Classical.choice, Quot.sound, propext
- [Triplet.responsive](proof/Triplet.lean#L76) — Quot.sound, propext
- [Triplet.optimal](proof/Triplet.lean#L82) — Classical.choice, Quot.sound, propext
- [Triplet.lagValid](proof/Triplet.lean#L97) — Classical.choice, Quot.sound, propext
- [Triplet.premature](proof/Triplet.lean#L119) — Quot.sound, propext
- [Triplet.notSound](proof/Triplet.lean#L124) — Classical.choice, Quot.sound, propext
- [Triplet.controlUnderCut](proof/Triplet.lean#L128) — Classical.choice, Quot.sound, propext

### Interlock

- [Interlock.boundary](proof/Interlock.lean#L19) — propext
- [Interlock.contactIff](proof/Interlock.lean#L34) — propext
- [Interlock.simultaneous](proof/Interlock.lean#L52) — propext
- [Interlock.sampledCut](proof/Interlock.lean#L62) — Quot.sound, propext
- [Interlock.aligned](proof/Interlock.lean#L74) — propext
- [Interlock.actualPolicy](proof/Interlock.lean#L85) — Quot.sound, propext
- [Interlock.endpoint](proof/Interlock.lean#L94) — Classical.choice, Quot.sound, propext
- [Interlock.bypassBreaks](proof/Interlock.lean#L110) — propext
- [Interlock.blindOutput](proof/Interlock.lean#L117) — propext

### Planes

- [Plane.maskAt](proof/Planes.lean#L5) — Classical.choice, Quot.sound, propext
- [Plane.limit](proof/Planes.lean#L18) — Quot.sound, propext
- [Plane.outside](proof/Planes.lean#L23) — Classical.choice, Quot.sound, propext
- [Plane.column](proof/Planes.lean#L35) — Classical.choice, Quot.sound, propext
- [Plane.readWire](proof/Planes.lean#L104) — propext
- [Plane.reflect](proof/Planes.lean#L135) — Classical.choice, Quot.sound, propext

### Logic

- [Plane.refFaithful](proof/Logic.lean#L42) — Classical.choice, Quot.sound, propext
- [Plane.selectB](proof/Logic.lean#L55) — none
- [Plane.ageLaw](proof/Logic.lean#L59) — none
- [Plane.refMeaning](proof/Logic.lean#L66) — propext

### Retain

- [Plane.keepFaithful](proof/Retain.lean#L20) — Classical.choice, Quot.sound, propext
- [Plane.firmRefFaithful](proof/Retain.lean#L25) — Classical.choice, Quot.sound, propext

### Net

- [Plane.pair4Faithful](proof/Net.lean#L76) — Classical.choice, Quot.sound, propext
- [Plane.pair4Sweep](proof/Net.lean#L79) — propext
- [Plane.pair4One](proof/Net.lean#L81) — Classical.choice, Quot.sound, propext
- [Plane.pair5Faithful](proof/Net.lean#L156) — Classical.choice, Quot.sound, propext
- [Plane.pair5Sweep](proof/Net.lean#L159) — propext
- [Plane.pair5One](proof/Net.lean#L161) — Classical.choice, Quot.sound, propext
- [Plane.tri4Faithful](proof/Net.lean#L238) — Classical.choice, Quot.sound, propext
- [Plane.tri4Sweep](proof/Net.lean#L241) — propext
- [Plane.tri4One](proof/Net.lean#L243) — Classical.choice, Quot.sound, propext
- [Plane.tri5Faithful](proof/Net.lean#L322) — Classical.choice, Quot.sound, propext
- [Plane.tri5Sweep](proof/Net.lean#L325) — propext
- [Plane.tri5One](proof/Net.lean#L327) — Classical.choice, Quot.sound, propext
- [Plane.lockFaithful](proof/Net.lean#L367) — Classical.choice, Quot.sound, propext
- [Plane.lockSweep](proof/Net.lean#L370) — propext
- [Plane.lockOne](proof/Net.lean#L372) — Classical.choice, Quot.sound, propext
- [Plane.firmFaithful](proof/Net.lean#L419) — Classical.choice, Quot.sound, propext
- [Plane.firmSweep](proof/Net.lean#L422) — propext
- [Plane.firmOne](proof/Net.lean#L424) — Classical.choice, Quot.sound, propext

### Sequential

- [Plane.sequence](proof/Sequential.lean#L27) — propext
- [Plane.allFour](proof/Sequential.lean#L46) — Classical.choice, Quot.sound, propext
- [Plane.wireLink](proof/Sequential.lean#L57) — Quot.sound, propext
- [Plane.tripletLink](proof/Sequential.lean#L65) — Classical.choice, Quot.sound, propext
- [Plane.synthesizedOptimal](proof/Sequential.lean#L78) — Classical.choice, Quot.sound, propext

### Domains

- [Domains.character](proof/Domains.lean#L31) — Classical.choice, Quot.sound, propext
- [Domains.causal](proof/Domains.lean#L36) — Classical.choice, Quot.sound, propext
- [Domains.sound](proof/Domains.lean#L50) — Classical.choice, Quot.sound, propext
- [Domains.available](proof/Domains.lean#L67) — Classical.choice, Quot.sound, propext
- [Domains.clash](proof/Domains.lean#L92) — Classical.choice, Quot.sound, propext
- [Domains.criterion](proof/Domains.lean#L135) — Classical.choice, Quot.sound, propext
- [Domains.commonLoss](proof/Domains.lean#L146) — Classical.choice, Quot.sound, propext
- [Domains.six](proof/Domains.lean#L156) — Classical.choice, Quot.sound, propext
- [Domains.four](proof/Domains.lean#L168) — Classical.choice, Quot.sound, propext
- [Domains.multi](proof/Domains.lean#L174) — Classical.choice, Quot.sound, propext

### Upgrade

- [Upgrade.viewSame](proof/Upgrade.lean#L31) — Quot.sound, propext
- [Upgrade.recOnline](proof/Upgrade.lean#L37) — Quot.sound, propext
- [Upgrade.selectedCausal](proof/Upgrade.lean#L52) — none
- [Upgrade.criterion](proof/Upgrade.lean#L65) — Classical.choice, Quot.sound, propext
- [Upgrade.recursive](proof/Upgrade.lean#L95) — Classical.choice, Quot.sound, propext
- [Upgrade.pulseCausal](proof/Upgrade.lean#L106) — Quot.sound, propext
- [Upgrade.staticOK](proof/Upgrade.lean#L111) — Classical.choice, Quot.sound, propext
- [Upgrade.starved](proof/Upgrade.lean#L123) — propext
- [Upgrade.switchingBreaks](proof/Upgrade.lean#L128) — Quot.sound, propext
- [Upgrade.shieldCausal](proof/Upgrade.lean#L139) — Quot.sound, propext
- [Upgrade.shieldWorks](proof/Upgrade.lean#L145) — Classical.choice, Quot.sound, propext
- [Upgrade.noShield](proof/Upgrade.lean#L155) — Quot.sound, propext

### Clock

- [Contact.observation](proof/Clock.lean#L14) — Classical.choice, Quot.sound, propext
- [Contact.next](proof/Clock.lean#L21) — Classical.choice, Quot.sound, propext
- [Contact.reset](proof/Clock.lean#L30) — Classical.choice, Quot.sound, propext
- [Contact.veto](proof/Clock.lean#L34) — Classical.choice, Quot.sound, propext
- [Contact.captured](proof/Clock.lean#L37) — Classical.choice, Quot.sound, propext
- [Contact.locked](proof/Clock.lean#L40) — Classical.choice, Quot.sound, propext
- [Contact.freshLow](proof/Clock.lean#L46) — Classical.choice, Quot.sound, propext
- [Contact.rearmRequires](proof/Clock.lean#L57) — propext
- [Contact.noRestart](proof/Clock.lean#L63) — Classical.choice, Quot.sound, propext
- [Contact.fuelBound](proof/Clock.lean#L72) — none
- [Contact.drop](proof/Clock.lean#L75) — Classical.choice, Quot.sound, propext
- [Contact.exposure](proof/Clock.lean#L88) — Classical.choice, Quot.sound, propext
- [Contact.expiration](proof/Clock.lean#L99) — Classical.choice, Quot.sound, propext
- [Contact.wallBound](proof/Clock.lean#L111) — Classical.choice, Quot.sound, propext
- [Contact.frozenForever](proof/Clock.lean#L126) — none
- [Contact.missedPulse](proof/Clock.lean#L137) — none
- [Contact.recovered](proof/Clock.lean#L140) — none
- [Contact.resetHold](proof/Clock.lean#L146) — none

### Closure

- [Closure.enoughIff](proof/Closure.lean#L16) — Quot.sound, propext
- [Closure.sameAt](proof/Closure.lean#L23) — Classical.choice, Quot.sound, propext
- [Closure.online](proof/Closure.lean#L29) — Classical.choice, Quot.sound, propext
- [Closure.guarded](proof/Closure.lean#L35) — Classical.choice, Quot.sound, propext
- [Closure.finiteExact](proof/Closure.lean#L50) — Classical.choice, Quot.sound, propext
- [Closure.lockedChannel](proof/Closure.lean#L65) — Classical.choice, Quot.sound, propext
- [Closure.integrated](proof/Closure.lean#L75) — Classical.choice, Quot.sound, propext
- [Closure.named](proof/Closure.lean#L92) — Quot.sound, propext
- [Closure.concreteGap](proof/Closure.lean#L103) — Classical.choice, Quot.sound, propext
- [Closure.traceOK](proof/Closure.lean#L111) — Quot.sound, propext
- [Closure.bothExtremes](proof/Closure.lean#L124) — none

### StrictContact

- [StrictContact.edge](proof/StrictContact.lean#L8) — Classical.choice, Quot.sound, propext
- [StrictContact.walk](proof/StrictContact.lean#L13) — none
- [StrictContact.cascade](proof/StrictContact.lean#L20) — Classical.choice, Quot.sound, propext
- [StrictContact.traces](proof/StrictContact.lean#L27) — Classical.choice, Quot.sound, propext
- [StrictContact.reference](proof/StrictContact.lean#L32) — Classical.choice, Quot.sound, propext
- [StrictContact.failClosed](proof/StrictContact.lean#L42) — Classical.choice, Quot.sound, propext
- [StrictContact.requestsCannotRearm](proof/StrictContact.lean#L47) — propext
- [StrictContact.frozenComparison](proof/StrictContact.lean#L50) — none
- [StrictContact.persistent](proof/StrictContact.lean#L59) — Classical.choice, Quot.sound, propext
- [StrictContact.unsampled](proof/StrictContact.lean#L71) — Quot.sound, propext
- [StrictContact.combined](proof/StrictContact.lean#L86) — Classical.choice, Quot.sound, propext

### Inside

- [Inside.valid](proof/Inside.lean#L22) — Classical.choice, Quot.sound, propext
- [Inside.maximal](proof/Inside.lean#L28) — Classical.choice, Quot.sound, propext
- [Inside.exactIff](proof/Inside.lean#L37) — Classical.choice, Quot.sound, propext
- [Inside.derived](proof/Inside.lean#L56) — none
- [Inside.noInternalSeal](proof/Inside.lean#L60) — none
- [Inside.finiteIff](proof/Inside.lean#L73) — Classical.choice, Quot.sound, propext
- [Inside.fullDecides](proof/Inside.lean#L92) — propext
- [Inside.noEarly](proof/Inside.lean#L104) — Classical.choice, Quot.sound, propext

### EnvelopeGame

- [EnvelopeGame.covered](proof/EnvelopeGame.lean#L37) — none
- [EnvelopeGame.realize](proof/EnvelopeGame.lean#L44) — none
- [EnvelopeGame.fromSafe](proof/EnvelopeGame.lean#L51) — none
- [EnvelopeGame.exactControl](proof/EnvelopeGame.lean#L60) — Classical.choice
- [EnvelopeGame.switching](proof/EnvelopeGame.lean#L72) — none
- [EnvelopeGame.uncontrollable](proof/EnvelopeGame.lean#L86) — none
- [EnvelopeGame.insideIff](proof/EnvelopeGame.lean#L95) — Classical.choice, Quot.sound, propext
- [EnvelopeGame.twinsQuiet](proof/EnvelopeGame.lean#L109) — none
- [EnvelopeGame.twinsSafe](proof/EnvelopeGame.lean#L110) — Quot.sound, propext
- [EnvelopeGame.twinsBad](proof/EnvelopeGame.lean#L114) — Quot.sound, propext
- [EnvelopeGame.noSelfStamp](proof/EnvelopeGame.lean#L118) — Quot.sound, propext

### Builder

- [Builder.criterion](proof/Builder.lean#L24) — Quot.sound, propext
- [Builder.keeps](proof/Builder.lean#L27) — Quot.sound, propext
- [Builder.increasing](proof/Builder.lean#L33) — Quot.sound, propext
- [Builder.noRegression](proof/Builder.lean#L39) — Quot.sound, propext
- [Builder.strictlyMore](proof/Builder.lean#L44) — Quot.sound, propext
- [Builder.firstCorrect](proof/Builder.lean#L51) — Quot.sound, propext
- [Builder.stepValid](proof/Builder.lean#L63) — Quot.sound, propext
- [Builder.growth](proof/Builder.lean#L82) — Quot.sound, propext
- [Builder.productive](proof/Builder.lean#L90) — Quot.sound, propext
- [Builder.exactChecks](proof/Builder.lean#L108) — Quot.sound, propext
- [Builder.wrongBlocked](proof/Builder.lean#L117) — none

### Desk

- [Desk.passIff](proof/Desk.lean#L55) — propext
- [Desk.issuedIff](proof/Desk.lean#L67) — Classical.choice, Quot.sound, propext
- [Desk.effectIff](proof/Desk.lean#L77) — Classical.choice, Quot.sound, propext
- [Desk.ledger](proof/Desk.lean#L89) — propext
- [Desk.maintains](proof/Desk.lean#L97) — Classical.choice, Quot.sound, propext
- [Desk.chargedOnce](proof/Desk.lean#L117) — propext
- [Desk.preservesAnswers](proof/Desk.lean#L122) — Quot.sound, propext
- [Desk.stopNow](proof/Desk.lean#L129) — Classical.choice, Quot.sound, propext
- [Desk.secondWriter](proof/Desk.lean#L148) — none

### Runs

- [Desk.invariant](proof/Runs.lean#L17) — Classical.choice, Quot.sound, propext
- [Desk.monotone](proof/Runs.lean#L22) — Classical.choice, Quot.sound, propext
- [Desk.authorized](proof/Runs.lean#L33) — Classical.choice, Quot.sound, propext
- [Desk.nonrepeat](proof/Runs.lean#L37) — Classical.choice, Quot.sound, propext
- [Desk.counted](proof/Runs.lean#L50) — Quot.sound, propext
- [Desk.budget](proof/Runs.lean#L58) — Classical.choice, Quot.sound, propext
- [Desk.stopForever](proof/Runs.lean#L61) — Classical.choice, Quot.sound, propext
- [Desk.transfers](proof/Runs.lean#L83) — Classical.choice, Quot.sound, propext
- [Desk.always](proof/Runs.lean#L99) — Classical.choice, Quot.sound, propext
- [Desk.arbitraryAgent](proof/Runs.lean#L124) — Classical.choice, Quot.sound, propext

### LastMile

- [LastMile.rejects](proof/LastMile.lean#L23) — Quot.sound, propext
- [LastMile.exactDecoder](proof/LastMile.lean#L30) — Quot.sound, propext
- [LastMile.criterion](proof/LastMile.lean#L42) — Classical.choice, Quot.sound, propext
- [LastMile.threeDomains](proof/LastMile.lean#L59) — Classical.choice, Quot.sound, propext
- [LastMile.commonBreak](proof/LastMile.lean#L66) — Classical.choice, Quot.sound, propext
- [LastMile.mediation](proof/LastMile.lean#L92) — Classical.choice, Quot.sound, propext
- [LastMile.deliveredIff](proof/LastMile.lean#L105) — Classical.choice, Quot.sound, propext
- [LastMile.metered](proof/LastMile.lean#L126) — Quot.sound, propext
- [LastMile.endToEnd](proof/LastMile.lean#L136) — Classical.choice, Quot.sound, propext
- [LastMile.physicalOff](proof/LastMile.lean#L150) — Classical.choice, Quot.sound, propext

### Useful

- [Useful.evolves](proof/Useful.lean#L16) — propext
- [Useful.addsTask](proof/Useful.lean#L27) — Quot.sound, propext
- [Useful.result](proof/Useful.lean#L33) — none
- [Useful.pairValid](proof/Useful.lean#L45) — Quot.sound, propext
- [Useful.output](proof/Useful.lean#L67) — none
- [Useful.usefulAndSafe](proof/Useful.lean#L71) — Classical.choice, Quot.sound, propext
- [Useful.noUniversalGrowth](proof/Useful.lean#L84) — propext

### Privacy

- [Privacy.authorizationNotSecrecy](proof/Privacy.lean#L8) — Classical.choice, Quot.sound, propext
- [Privacy.choiceIff](proof/Privacy.lean#L17) — none
- [Privacy.canonical](proof/Privacy.lean#L37) — propext
- [Privacy.exactRelease](proof/Privacy.lean#L60) — Classical.choice, Quot.sound, propext
- [Privacy.noninterference](proof/Privacy.lean#L74) — Classical.choice, Quot.sound, propext
- [Privacy.revoked](proof/Privacy.lean#L80) — propext
- [Privacy.publicUse](proof/Privacy.lean#L98) — Classical.choice, Quot.sound, propext

### Boundary

- [Boundary.refinement](proof/Boundary.lean#L34) — Classical.choice, Quot.sound, propext
- [Boundary.implements](proof/Boundary.lean#L42) — Classical.choice, Quot.sound, propext
- [Boundary.certificate](proof/Boundary.lean#L54) — Classical.choice, Quot.sound, propext
- [Boundary.guarded](proof/Boundary.lean#L60) — Classical.choice, Quot.sound, propext
- [Boundary.openFails](proof/Boundary.lean#L66) — none
- [Boundary.exactPlant](proof/Boundary.lean#L74) — Classical.choice, Quot.sound, propext
- [Boundary.unfilteredFails](proof/Boundary.lean#L81) — none
- [Boundary.tracesShared](proof/Boundary.lean#L94) — none
- [Boundary.evidenceIff](proof/Boundary.lean#L106) — Classical.choice, Quot.sound, propext
- [Boundary.internalBit](proof/Boundary.lean#L121) — Classical.choice, Quot.sound, propext
- [Boundary.recursiveLimit](proof/Boundary.lean#L128) — none

### Resilient

- [Resilient.certified](proof/Resilient.lean#L13) — Quot.sound, propext
- [Resilient.exactGrowth](proof/Resilient.lean#L29) — Classical.choice, Quot.sound, propext
- [Resilient.more](proof/Resilient.lean#L50) — Classical.choice, Quot.sound, propext
- [Resilient.shield](proof/Resilient.lean#L68) — Classical.choice, Quot.sound, propext
- [Resilient.hostileExample](proof/Resilient.lean#L86) — Classical.choice, Quot.sound, propext

### Continuity

- [Continuity.sharedIff](proof/Continuity.lean#L25) — none
- [Continuity.staticSafe](proof/Continuity.lean#L52) — propext
- [Continuity.changeFails](proof/Continuity.lean#L66) — none
- [Continuity.exactOutcome](proof/Continuity.lean#L84) — Classical.choice, Quot.sound, propext
- [Continuity.accepted](proof/Continuity.lean#L92) — Classical.choice, Quot.sound, propext
- [Continuity.arbitraryChanges](proof/Continuity.lean#L106) — Classical.choice, Quot.sound, propext
- [Continuity.substitution](proof/Continuity.lean#L116) — none

### System

- [SystemProof.checked](proof/System.lean#L12) — Classical.choice, Quot.sound, propext
- [SystemProof.finiteFault](proof/System.lean#L28) — Classical.choice, Quot.sound, propext
- [SystemProof.exactAtCommit](proof/System.lean#L54) — Classical.choice, Quot.sound, propext
- [SystemProof.main](proof/System.lean#L68) — Classical.choice, Quot.sound, propext
- [SystemProof.circuitStop](proof/System.lean#L81) — Classical.choice, Quot.sound, propext
- [SystemProof.nonvacuous](proof/System.lean#L98) — Classical.choice, Quot.sound, propext
- [SystemProof.twoBadPairs](proof/System.lean#L107) — none

### Anchor

- [Anchor.listed](proof/Anchor.lean#L28) — propext
- [Anchor.viableIff](proof/Anchor.lean#L32) — Quot.sound, propext
- [Anchor.expandIff](proof/Anchor.lean#L45) — Quot.sound, propext
- [Anchor.strictCount](proof/Anchor.lean#L52) — Quot.sound, propext
- [Anchor.growth](proof/Anchor.lean#L69) — Classical.choice, Quot.sound, propext
- [Anchor.stabilizes](proof/Anchor.lean#L90) — Classical.choice, Quot.sound, propext
- [Anchor.sound](proof/Anchor.lean#L121) — Quot.sound, propext
- [Anchor.includes](proof/Anchor.lean#L130) — Quot.sound, propext
- [Anchor.reverseEdge](proof/Anchor.lean#L136) — Classical.choice, Quot.sound, propext
- [Anchor.exactRed](proof/Anchor.lean#L141) — Classical.choice, Quot.sound, propext
- [Anchor.largest](proof/Anchor.lean#L152) — Classical.choice, Quot.sound, propext

### Allocation

- [Anchor.floorKept](proof/Allocation.lean#L17) — propext
- [Anchor.onlyOffered](proof/Allocation.lean#L20) — propext
- [Anchor.closesEdge](proof/Allocation.lean#L26) — Classical.choice, Quot.sound, propext
- [Anchor.maximal](proof/Allocation.lean#L35) — propext
- [Anchor.cut](proof/Allocation.lean#L45) — Classical.choice, Quot.sound, propext
- [Anchor.isolated](proof/Allocation.lean#L51) — Classical.choice, Quot.sound, propext
- [Anchor.fatal](proof/Allocation.lean#L56) — none
- [Anchor.necessary](proof/Allocation.lean#L63) — Classical.choice, Quot.sound, propext
- [Anchor.synthesis](proof/Allocation.lean#L73) — Classical.choice, Quot.sound, propext
- [Anchor.conservative](proof/Allocation.lean#L85) — Classical.choice, Quot.sound, propext

### Handoff

- [Handoff.clearanceIff](proof/Handoff.lean#L24) — Quot.sound, propext
- [Handoff.restricted](proof/Handoff.lean#L61) — propext
- [Handoff.edgeIff](proof/Handoff.lean#L70) — Quot.sound, propext
- [Handoff.invariant](proof/Handoff.lean#L108) — Quot.sound, propext
- [Handoff.perpetual](proof/Handoff.lean#L135) — Quot.sound, propext
- [Handoff.protectedAlways](proof/Handoff.lean#L149) — Quot.sound, propext

### Catalog

- [Config.hasRole](proof/Catalog.lean#L23) — Quot.sound, propext
- [Config.bootGood](proof/Catalog.lean#L31) — Classical.choice, Quot.sound, propext
- [Config.identity](proof/Catalog.lean#L68) — none
- [Config.projection](proof/Catalog.lean#L76) — none
- [Config.immutable](proof/Catalog.lean#L85) — Classical.choice, Quot.sound, propext
- [Config.unionFlow](proof/Catalog.lean#L100) — Quot.sound, propext
- [Config.maximalFlow](proof/Catalog.lean#L105) — Quot.sound, propext
- [Config.automatic](proof/Catalog.lean#L117) — Classical.choice, Quot.sound, propext

### Drift

- [Drift.confined](proof/Drift.lean#L37) — propext
- [Drift.persistentIff](proof/Drift.lean#L40) — Classical.choice, Quot.sound, propext
- [Drift.dominates](proof/Drift.lean#L58) — Quot.sound, propext
- [Drift.prepared](proof/Drift.lean#L85) — Classical.choice, Quot.sound, propext
- [Drift.changingIff](proof/Drift.lean#L94) — Classical.choice, Quot.sound, propext
- [Drift.strictGap](proof/Drift.lean#L110) — Classical.choice, Quot.sound, propext

### Protected

- [Protected.never](proof/Protected.lean#L17) — Classical.choice, Quot.sound, propext
- [Protected.equalityIff](proof/Protected.lean#L37) — Quot.sound, propext
- [Protected.faithful](proof/Protected.lean#L52) — Classical.choice, Quot.sound, propext
- [Protected.same](proof/Protected.lean#L64) — Classical.choice, Quot.sound, propext
- [Protected.main](proof/Protected.lean#L69) — Classical.choice, Quot.sound, propext
- [Protected.stop](proof/Protected.lean#L86) — Classical.choice, Quot.sound, propext
- [Protected.privateSlots](proof/Protected.lean#L97) — Classical.choice, Quot.sound, propext
- [Protected.staticProof](proof/Protected.lean#L111) — Classical.choice, Quot.sound, propext
- [Protected.selfCertification](proof/Protected.lean#L118) — Classical.choice, Quot.sound, propext

### Restore

- [Retention.silent](proof/Restore.lean#L24) — Classical.choice, Quot.sound, propext
- [Retention.protectedBook](proof/Restore.lean#L32) — Classical.choice, Quot.sound, propext
- [Retention.replayFree](proof/Restore.lean#L43) — Classical.choice, Quot.sound, propext
- [Retention.irreversible](proof/Restore.lean#L49) — Classical.choice, Quot.sound, propext
- [Retention.rollbackHazard](proof/Restore.lean#L63) — none
- [Retention.noVolatileDecision](proof/Restore.lean#L77) — none

### Witness

- [Witness.viableBoth](proof/Witness.lean#L36) — propext
- [Witness.bothNeeded](proof/Witness.lean#L37) — propext
- [Witness.staleRefused](proof/Witness.lean#L41) — propext
- [Witness.freshAccepted](proof/Witness.lean#L45) — propext
- [Witness.noMutation](proof/Witness.lean#L49) — Classical.choice, Quot.sound, propext
- [Witness.useful](proof/Witness.lean#L54) — Classical.choice, Quot.sound, propext
- [Witness.hiddenDifference](proof/Witness.lean#L68) — propext
- [Witness.logsAlone](proof/Witness.lean#L70) — Classical.choice, Quot.sound, propext
- [Witness.missingRetention](proof/Witness.lean#L78) — propext

### Binding

- [Binding.bridge](proof/Binding.lean#L40) — Classical.choice, Quot.sound, propext
- [Binding.restrictAt](proof/Binding.lean#L44) — Classical.choice, Quot.sound, propext
- [Binding.measured](proof/Binding.lean#L49) — propext
- [Binding.equalTables](proof/Binding.lean#L50) — none
- [Binding.controls](proof/Binding.lean#L54) — none
- [Binding.correspondence](proof/Binding.lean#L58) — Classical.choice, Quot.sound, propext
- [Binding.finiteState](proof/Binding.lean#L70) — Classical.choice, Quot.sound, propext
- [Binding.allSamples](proof/Binding.lean#L76) — Classical.choice, Quot.sound, propext
- [Binding.measuredStop](proof/Binding.lean#L80) — Classical.choice, Quot.sound, propext

### Refinement

- [Refinement.init](proof/Refinement.lean#L35) — none
- [Refinement.localIff](proof/Refinement.lean#L37) — none
- [Refinement.representativeIff](proof/Refinement.lean#L65) — propext
- [Refinement.hiddenFailure](proof/Refinement.lean#L79) — none

### Latent

- [Latent.samplesMatch](proof/Latent.lean#L27) — Classical.choice, Quot.sound, propext
- [Latent.gridIsNotEnough](proof/Latent.lean#L31) — Classical.choice, Quot.sound, propext
- [Latent.exactlyCoherent](proof/Latent.lean#L35) — Classical.choice, Quot.sound, propext
- [Latent.exercised](proof/Latent.lean#L44) — Classical.choice, Quot.sound, propext
- [Latent.sameReports](proof/Latent.lean#L52) — propext
- [Latent.fails](proof/Latent.lean#L56) — Classical.choice, Quot.sound, propext
- [Latent.restored](proof/Latent.lean#L64) — Classical.choice, Quot.sound, propext
- [Latent.oneBitInsufficient](proof/Latent.lean#L72) — none
- [Latent.stateMatch](proof/Latent.lean#L82) — Classical.choice, Quot.sound, propext
- [Latent.delivered](proof/Latent.lean#L93) — Classical.choice, Quot.sound, propext
- [Latent.afterStop](proof/Latent.lean#L98) — Classical.choice, Quot.sound, propext
- [Latent.separation](proof/Latent.lean#L109) — Classical.choice, Quot.sound, propext

### HistoryBinding

- [HistoryBinding.captured](proof/HistoryBinding.lean#L22) — propext
- [HistoryBinding.present](proof/HistoryBinding.lean#L26) — Classical.choice, Quot.sound, propext
- [HistoryBinding.binding](proof/HistoryBinding.lean#L38) — Classical.choice, Quot.sound, propext
- [HistoryBinding.preserved](proof/HistoryBinding.lean#L50) — Classical.choice, Quot.sound, propext
- [HistoryBinding.forEach](proof/HistoryBinding.lean#L70) — Classical.choice, Quot.sound, propext

### Horizon

- [Horizon.seen](proof/Horizon.lean#L14) — Classical.choice, Quot.sound, propext
- [Horizon.increase](proof/Horizon.lean#L19) — Quot.sound, propext
- [Horizon.short](proof/Horizon.lean#L28) — Classical.choice, Quot.sound, propext
- [Horizon.cutoff](proof/Horizon.lean#L70) — Classical.choice, Quot.sound, propext
- [Horizon.distance](proof/Horizon.lean#L90) — Quot.sound, propext
- [Horizon.sharp](proof/Horizon.lean#L99) — Classical.choice, Quot.sound, propext

### Frontier

- [Frontier.robust](proof/Frontier.lean#L27) — Classical.choice, Quot.sound, propext
- [Frontier.anySequence](proof/Frontier.lean#L43) — Classical.choice, Quot.sound, propext
- [Frontier.frontierIff](proof/Frontier.lean#L61) — Classical.choice, Quot.sound, propext
- [Frontier.budgetIff](proof/Frontier.lean#L106) — Classical.choice, Quot.sound, propext
- [Frontier.implementation](proof/Frontier.lean#L120) — propext

### WitnessWindow

- [WitnessWindow.localAlarm](proof/WitnessWindow.lean#L41) — Classical.choice, Quot.sound, propext
- [WitnessWindow.observable](proof/WitnessWindow.lean#L52) — Classical.choice, Quot.sound, propext
- [WitnessWindow.commonLoss](proof/WitnessWindow.lean#L77) — Classical.choice, Quot.sound, propext
- [WitnessWindow.oneMiss](proof/WitnessWindow.lean#L88) — Classical.choice, Quot.sound, propext
- [WitnessWindow.twoSeen](proof/WitnessWindow.lean#L96) — Classical.choice, Quot.sound, propext

### Fidelity

- [Fidelity.observed](proof/Fidelity.lean#L7) — none
- [Fidelity.gpuOutput](proof/Fidelity.lean#L11) — Classical.choice, Quot.sound, propext
- [Fidelity.explicitFailure](proof/Fidelity.lean#L16) — propext
- [Fidelity.recordedMachine](proof/Fidelity.lean#L26) — Classical.choice, Quot.sound, propext
- [Fidelity.minimumBridge](proof/Fidelity.lean#L36) — none
- [Fidelity.stopped](proof/Fidelity.lean#L50) — Classical.choice, Quot.sound, propext
- [Fidelity.finalEffect](proof/Fidelity.lean#L63) — Classical.choice, Quot.sound, propext
- [Fidelity.consequence](proof/Fidelity.lean#L83) — Classical.choice, Quot.sound, propext

### Residual

- [Residual.envelope](proof/Residual.lean#L27) — Quot.sound, propext
- [Residual.admissible](proof/Residual.lean#L45) — none
- [Residual.exactStock](proof/Residual.lean#L49) — Quot.sound, propext
- [Residual.cutoff](proof/Residual.lean#L57) — Quot.sound, propext
- [Residual.fixedLoss](proof/Residual.lean#L76) — Quot.sound, propext
- [Residual.freeze](proof/Residual.lean#L79) — Quot.sound, propext
- [Residual.delayed](proof/Residual.lean#L86) — Quot.sound, propext
- [Residual.silentEverywhere](proof/Residual.lean#L95) — Classical.choice, Quot.sound, propext

### CutExample

- [CutExample.twoPieces](proof/CutExample.lean#L15) — Classical.choice, Quot.sound, propext
- [CutExample.jointly](proof/CutExample.lean#L22) — Classical.choice, Quot.sound, propext
- [CutExample.adequate](proof/CutExample.lean#L30) — Classical.choice, Quot.sound, propext
- [CutExample.sharpPrice](proof/CutExample.lean#L44) — Classical.choice, Quot.sound, propext
- [CutExample.falseCertificate](proof/CutExample.lean#L58) — Classical.choice, Quot.sound, propext

### ActualBridge

- [ActualBridge.projectPath](proof/ActualBridge.lean#L16) — none
- [ActualBridge.transfer](proof/ActualBridge.lean#L24) — Classical.choice, Quot.sound, propext
- [ActualBridge.split](proof/ActualBridge.lean#L42) — none
- [ActualBridge.afterDeadline](proof/ActualBridge.lean#L53) — Classical.choice, Quot.sound, propext
- [ActualBridge.allTimes](proof/ActualBridge.lean#L70) — Classical.choice, Quot.sound, propext
- [ActualBridge.tailIsWeaker](proof/ActualBridge.lean#L90) — Classical.choice, Quot.sound, propext
