# RCC · Control Synthesis · 755 proof statements

[Paper](README.md) · [All explicit declarations](evidence/proof/index.json) · [Signatures for additions](evidence/proof/types.log) · [Axiom log](evidence/proof/axioms.log)

A dash means Lean reported no axiom dependencies. New means added here, not mathematical priority. Counts exclude the deliberately rejected examples.

## New · 46

### Spine (5)

Statement | Axioms
---|---
[Spine.transport](proof/Spine.lean#L29) | Quot.sound
[Spine.unique](proof/Spine.lean#L36) | —
[Spine.necessity](proof/Spine.lean#L86) | propext, Classical.choice, Quot.sound
[Spine.synthesize](proof/Spine.lean#L116) | propext, Classical.choice, Quot.sound
[Spine.exact](proof/Spine.lean#L160) | propext, Classical.choice, Quot.sound

### SevenCuts (4)

Statement | Axioms
---|---
[SevenCuts.intact](proof/SevenCuts.lean#L25) | propext, Quot.sound
[SevenCuts.admitsWithout](proof/SevenCuts.lean#L46) | propext, Classical.choice, Quot.sound
[SevenCuts.failsIntact](proof/SevenCuts.lean#L55) | propext, Classical.choice, Quot.sound
[SevenCuts.irredundant](proof/SevenCuts.lean#L88) | propext, Classical.choice, Quot.sound

### OriginSpine (7)

Statement | Axioms
---|---
[OriginSpine.cell](proof/OriginSpine.lean#L28) | Classical.choice
[OriginSpine.selector](proof/OriginSpine.lean#L45) | propext, Classical.choice, Quot.sound
[OriginSpine.foundation](proof/OriginSpine.lean#L66) | propext, Classical.choice, Quot.sound
[OriginSpine.casesFromOrigin](proof/OriginSpine.lean#L73) | —
[OriginSpine.adoption](proof/OriginSpine.lean#L84) | propext, Classical.choice, Quot.sound
[OriginSpine.hazard](proof/OriginSpine.lean#L94) | propext, Classical.choice, Quot.sound
[OriginSpine.noPairTest](proof/OriginSpine.lean#L101) | propext, Classical.choice, Quot.sound

### PrefixControl (6)

Statement | Axioms
---|---
[PrefixControl.readIff](proof/PrefixControl.lean#L14) | propext, Classical.choice, Quot.sound
[PrefixControl.restrictReads](proof/PrefixControl.lean#L44) | —
[PrefixControl.onlineIff](proof/PrefixControl.lean#L56) | propext, Classical.choice, Quot.sound
[PrefixControl.fixedIff](proof/PrefixControl.lean#L78) | propext, Classical.choice, Quot.sound
[PrefixControl.retryIff](proof/PrefixControl.lean#L99) | propext, Classical.choice, Quot.sound
[PrefixControl.parents](proof/PrefixControl.lean#L104) | propext, Classical.choice, Quot.sound

### ProtectedGrowth (5)

Statement | Axioms
---|---
[ProtectedGrowth.extract](proof/ProtectedGrowth.lean#L39) | propext, Classical.choice, Quot.sound
[ProtectedGrowth.implement](proof/ProtectedGrowth.lean#L54) | propext, Classical.choice, Quot.sound
[ProtectedGrowth.exact](proof/ProtectedGrowth.lean#L107) | propext, Classical.choice, Quot.sound
[ProtectedGrowth.legacy](proof/ProtectedGrowth.lean#L110) | propext, Classical.choice, Quot.sound
[ProtectedGrowth.sustainedStop](proof/ProtectedGrowth.lean#L115) | propext, Classical.choice, Quot.sound

### Ladder (9)

Statement | Axioms
---|---
[Ladder.reveals](proof/Ladder.lean#L46) | propext, Quot.sound
[Ladder.readsBit](proof/Ladder.lean#L62) | propext, Quot.sound
[Ladder.enough](proof/Ladder.lean#L66) | propext, Classical.choice, Quot.sound
[Ladder.required](proof/Ladder.lean#L119) | propext, Classical.choice, Quot.sound
[Ladder.price](proof/Ladder.lean#L158) | propext, Classical.choice, Quot.sound
[Ladder.arbitrarilyLong](proof/Ladder.lean#L163) | propext, Classical.choice, Quot.sound
[Ladder.noFixed](proof/Ladder.lean#L167) | propext, Classical.choice, Quot.sound
[Ladder.serialBlock](proof/Ladder.lean#L171) | propext, Classical.choice, Quot.sound
[Ladder.cappedBlock](proof/Ladder.lean#L177) | propext, Classical.choice, Quot.sound

### ActualCut (2)

Statement | Axioms
---|---
[ActualCut.exactPolicy](proof/ActualCut.lean#L17) | propext, Classical.choice, Quot.sound
[ActualCut.physical](proof/ActualCut.lean#L70) | propext, Classical.choice, Quot.sound

### CutsAndRates (8)

Statement | Axioms
---|---
[CutsAndRates.obstruction](proof/CutsAndRates.lean#L7) | propext, Classical.choice, Quot.sound
[CutsAndRates.sharp](proof/CutsAndRates.lean#L17) | —
[CutsAndRates.infiniteMenu](proof/CutsAndRates.lean#L22) | propext, Classical.choice, Quot.sound
[CutsAndRates.triangular](proof/CutsAndRates.lean#L41) | propext, Quot.sound
[CutsAndRates.slower](proof/CutsAndRates.lean#L48) | propext, Quot.sound
[CutsAndRates.divergent](proof/CutsAndRates.lean#L53) | propext, Quot.sound
[CutsAndRates.fast](proof/CutsAndRates.lean#L58) | propext
[CutsAndRates.separating](proof/CutsAndRates.lean#L69) | propext, Classical.choice, Quot.sound

## Imported from other RCC studies · 35

### RCCBoundary (5)

Statement | Axioms
---|---
[RCC.noUniformGuarantee](proof/RCCBoundary.lean#L22) | —
[RCC.someTaskCannotBeGuaranteed](proof/RCCBoundary.lean#L38) | propext, Classical.choice, Quot.sound
[RCC.exactCriterion](proof/RCCBoundary.lean#L53) | propext, Classical.choice, Quot.sound
[RCC.partialAccessCanStillBeExact](proof/RCCBoundary.lean#L98) | —
[RCC.hiddenTargetCannotBeGuaranteed](proof/RCCBoundary.lean#L107) | —

### RCCAdoption (6)

Statement | Axioms
---|---
[RCC.REVAS.safe_iff](proof/RCCAdoption.lean#L42) | propext, Classical.choice, Quot.sound
[RCC.REVAS.fixed_iff](proof/RCCAdoption.lean#L63) | —
[RCC.REVAS.collision_blocks](proof/RCCAdoption.lean#L78) | propext, Classical.choice, Quot.sound
[RCC.REVAS.repairable_iff](proof/RCCAdoption.lean#L87) | propext, Classical.choice, Quot.sound
[RCC.REVAS.jointMaximum](proof/RCCAdoption.lean#L106) | propext, Classical.choice, Quot.sound
[RCC.REVAS.fullRepair_iff](proof/RCCAdoption.lean#L123) | propext, Classical.choice, Quot.sound

### Reality (4)

Statement | Axioms
---|---
[Reality.exactPolicy](proof/Reality.lean#L26) | Classical.choice
[Reality.largest](proof/Reality.lean#L52) | —
[Reality.auditIff](proof/Reality.lean#L59) | propext
[Reality.envelope](proof/Reality.lean#L73) | —

### Team (8)

Statement | Axioms
---|---
[Team.accOfNoChain](proof/Team.lean#L23) | propext, Classical.choice, Quot.sound
[Team.prefixing](proof/Team.lean#L41) | propext, Classical.choice, Quot.sound
[Team.noQuiet](proof/Team.lean#L59) | propext, Classical.choice, Quot.sound
[Team.recurrent](proof/Team.lean#L67) | propext, Classical.choice, Quot.sound
[Team.Game.extract](proof/Team.lean#L106) | propext, Classical.choice, Quot.sound
[Team.Game.localize](proof/Team.lean#L112) | propext, Classical.choice, Quot.sound
[Team.Game.implement](proof/Team.lean#L124) | propext, Classical.choice, Quot.sound
[Team.Game.exactLaw](proof/Team.lean#L147) | propext, Classical.choice, Quot.sound

### Growth (4)

Statement | Axioms
---|---
[Team.growth](proof/Growth.lean#L6) | propext, Classical.choice, Quot.sound
[Team.Game.along](proof/Growth.lean#L45) | —
[Team.Game.growthLaw](proof/Growth.lean#L51) | propext, Classical.choice, Quot.sound
[Team.Game.stall](proof/Growth.lean#L89) | —

### Stop (5)

Statement | Axioms
---|---
[Human.append](proof/Stop.lean#L11) | —
[Human.largest](proof/Stop.lean#L24) | propext, Classical.choice, Quot.sound
[Human.suffixMax](proof/Stop.lean#L37) | propext, Classical.choice, Quot.sound
[Human.exactBudget](proof/Stop.lean#L51) | propext, Classical.choice, Quot.sound
[Human.byDeadline](proof/Stop.lean#L80) | propext, Classical.choice, Quot.sound

### Control (3)

Statement | Axioms
---|---
[Human.Plant.shrink](proof/Control.lean#L47) | —
[Human.Plant.law](proof/Control.lean#L56) | propext, Classical.choice, Quot.sound
[Human.Plant.stops](proof/Control.lean#L100) | propext, Classical.choice, Quot.sound

## Parent · 674

### Drain (10)

Statement | Axioms
---|---
[Drain.bound](proof/Drain.lean#L35) | —
[Drain.marginal](proof/Drain.lean#L43) | propext, Classical.choice, Quot.sound
[Drain.spend](proof/Drain.lean#L54) | propext, Classical.choice, Quot.sound
[Drain.upper](proof/Drain.lean#L62) | propext, Classical.choice, Quot.sound
[Drain.waits](proof/Drain.lean#L83) | propext, Quot.sound
[Drain.realizes](proof/Drain.lean#L90) | propext, Quot.sound
[Drain.attainable](proof/Drain.lean#L99) | propext, Quot.sound
[Drain.ceiling](proof/Drain.lean#L103) | propext, Classical.choice, Quot.sound
[Drain.exact](proof/Drain.lean#L107) | propext, Classical.choice, Quot.sound
[Drain.quietIff](proof/Drain.lean#L113) | propext, Quot.sound

### Arrival (12)

Statement | Axioms
---|---
[Arrival.concat](proof/Arrival.lean#L23) | propext, Quot.sound
[Arrival.compare](proof/Arrival.lean#L30) | propext, Quot.sound
[Arrival.before](proof/Arrival.lean#L39) | propext, Quot.sound
[Arrival.trim](proof/Arrival.lean#L48) | propext, Quot.sound
[Arrival.limit](proof/Arrival.lean#L55) | propext, Quot.sound
[Arrival.ordered](proof/Arrival.lean#L67) | propext, Quot.sound
[Arrival.aligned](proof/Arrival.lean#L70) | propext, Classical.choice, Quot.sound
[Arrival.boundWindow](proof/Arrival.lean#L83) | propext, Classical.choice, Quot.sound
[Arrival.maximal](proof/Arrival.lean#L87) | propext, Classical.choice, Quot.sound
[Arrival.exactFIFO](proof/Arrival.lean#L92) | propext, Classical.choice, Quot.sound
[Arrival.exactAny](proof/Arrival.lean#L99) | propext, Classical.choice, Quot.sound
[Arrival.sliding](proof/Arrival.lean#L108) | propext, Classical.choice, Quot.sound

### Tail (8)

Statement | Axioms
---|---
[Tail.decreasing](proof/Tail.lean#L22) | propext, Quot.sound
[Tail.remaining](proof/Tail.lean#L32) | propext, Quot.sound
[Tail.linear](proof/Tail.lean#L38) | propext, Quot.sound
[Tail.noInput](proof/Tail.lean#L45) | propext, Quot.sound
[Tail.pulse](proof/Tail.lean#L49) | propext, Quot.sound
[Tail.burst](proof/Tail.lean#L66) | propext, Classical.choice, Quot.sound
[Tail.tailBudget](proof/Tail.lean#L80) | propext, Classical.choice, Quot.sound
[Tail.silence](proof/Tail.lean#L98) | propext, Classical.choice, Quot.sound

### Sink (9)

Statement | Axioms
---|---
[Sink.order](proof/Sink.lean#L28) | propext
[Sink.noResidual](proof/Sink.lean#L33) | propext
[Sink.fixed](proof/Sink.lean#L45) | propext
[Sink.ackIff](proof/Sink.lean#L57) | propext, Classical.choice, Quot.sound
[Sink.drained](proof/Sink.lean#L79) | propext, Classical.choice, Quot.sound
[Sink.capacity](proof/Sink.lean#L85) | propext, Quot.sound
[Sink.outstanding](proof/Sink.lean#L91) | —
[Sink.batch](proof/Sink.lean#L97) | propext, Quot.sound
[Sink.idleForever](proof/Sink.lean#L104) | —

### Mobile (11)

Statement | Axioms
---|---
[Mobile.member](proof/Mobile.lean#L13) | propext, Quot.sound
[Mobile.once](proof/Mobile.lean#L24) | propext, Quot.sound
[Mobile.shorter](proof/Mobile.lean#L29) | propext, Classical.choice, Quot.sound
[Mobile.sizeBound](proof/Mobile.lean#L45) | propext, Classical.choice, Quot.sound
[Mobile.countSize](proof/Mobile.lean#L47) | propext, Classical.choice, Quot.sound
[Mobile.standard](proof/Mobile.lean#L49) | propext, Classical.choice, Quot.sound
[Mobile.residual](proof/Mobile.lean#L64) | propext, Classical.choice, Quot.sound
[Mobile.filtered](proof/Mobile.lean#L85) | propext, Quot.sound
[Mobile.executable](proof/Mobile.lean#L98) | propext, Classical.choice, Quot.sound
[Mobile.exact](proof/Mobile.lean#L121) | propext, Classical.choice, Quot.sound
[Mobile.maximal](proof/Mobile.lean#L125) | propext, Classical.choice, Quot.sound

### Capacity (8)

Statement | Axioms
---|---
[WindowBudget.gather](proof/Capacity.lean#L5) | propext, Quot.sound
[WindowBudget.ceiling](proof/Capacity.lean#L21) | propext, Classical.choice, Quot.sound
[WindowBudget.spreadOK](proof/Capacity.lean#L32) | propext, Quot.sound
[WindowBudget.sharp](proof/Capacity.lean#L53) | propext, Classical.choice, Quot.sound
[WindowBudget.pooledIff](proof/Capacity.lean#L76) | propext, Classical.choice, Quot.sound
[WindowBudget.serviceIff](proof/Capacity.lean#L96) | propext, Classical.choice, Quot.sound
[WindowBudget.oneRow](proof/Capacity.lean#L122) | propext, Classical.choice, Quot.sound
[WindowBudget.burstIff](proof/Capacity.lean#L129) | propext, Classical.choice, Quot.sound

### OnlineWindow (9)

Statement | Axioms
---|---
[OnlineWindow.collected](proof/OnlineWindow.lean#L19) | propext, Quot.sound
[OnlineWindow.block](proof/OnlineWindow.lean#L36) | propext, Classical.choice, Quot.sound
[OnlineWindow.terminal](proof/OnlineWindow.lean#L50) | propext, Classical.choice, Quot.sound
[OnlineWindow.useful](proof/OnlineWindow.lean#L63) | propext, Classical.choice, Quot.sound
[OnlineWindow.tight](proof/OnlineWindow.lean#L69) | propext, Classical.choice, Quot.sound
[OnlineWindow.lostStop](proof/OnlineWindow.lean#L91) | propext, Classical.choice, Quot.sound
[OnlineWindow.delayIndistinguishable](proof/OnlineWindow.lean#L98) | —
[OnlineWindow.progress](proof/OnlineWindow.lean#L111) | propext, Classical.choice, Quot.sound
[OnlineWindow.sunk](proof/OnlineWindow.lean#L124) | propext

### Turnover (9)

Statement | Axioms
---|---
[Turnover.exact](proof/Turnover.lean#L12) | propext, Classical.choice, Quot.sound
[Turnover.splitNames](proof/Turnover.lean#L22) | propext
[Turnover.cost](proof/Turnover.lean#L26) | propext, Quot.sound
[Turnover.upper](proof/Turnover.lean#L31) | propext, Classical.choice, Quot.sound
[Turnover.arrange](proof/Turnover.lean#L49) | propext, Classical.choice, Quot.sound
[Turnover.fill](proof/Turnover.lean#L64) | propext, Classical.choice, Quot.sound
[Turnover.frontier](proof/Turnover.lean#L92) | propext, Classical.choice, Quot.sound
[Turnover.singleton](proof/Turnover.lean#L120) | propext, Classical.choice, Quot.sound
[Turnover.hiddenReset](proof/Turnover.lean#L133) | propext, Classical.choice, Quot.sound

### Switching (6)

Statement | Axioms
---|---
[Switching.refused](proof/Switching.lean#L26) | propext, Classical.choice, Quot.sound
[Switching.endToEnd](proof/Switching.lean#L37) | propext, Classical.choice, Quot.sound
[Switching.sharp](proof/Switching.lean#L48) | propext, Classical.choice, Quot.sound
[Switching.live](proof/Switching.lean#L63) | propext, Classical.choice, Quot.sound
[Switching.receiptTimeFails](proof/Switching.lean#L83) | propext, Classical.choice, Quot.sound
[Switching.detached](proof/Switching.lean#L103) | propext, Quot.sound

### Counterviews (10)

Statement | Axioms
---|---
[Counterviews.information](proof/Counterviews.lean#L10) | propext, Quot.sound
[Counterviews.cannotCompress](proof/Counterviews.lean#L14) | propext, Quot.sound
[Counterviews.notOne](proof/Counterviews.lean#L20) | propext, Quot.sound
[Counterviews.swap](proof/Counterviews.lean#L26) | propext, Quot.sound
[Counterviews.hidden](proof/Counterviews.lean#L30) | propext, Classical.choice, Quot.sound
[Counterviews.copying](proof/Counterviews.lean#L34) | propext, Quot.sound
[Counterviews.samePool](proof/Counterviews.lean#L40) | propext, Classical.choice, Quot.sound
[Counterviews.serviceGap](proof/Counterviews.lean#L45) | propext, Classical.choice, Quot.sound
[Counterviews.turnoverGap](proof/Counterviews.lean#L50) | propext, Classical.choice, Quot.sound
[Counterviews.exampleTime](proof/Counterviews.lean#L57) | propext, Classical.choice, Quot.sound

### HiddenChanges (9)

Statement | Axioms
---|---
[HiddenChanges.evaluator](proof/HiddenChanges.lean#L16) | propext, Classical.choice, Quot.sound
[HiddenChanges.exact](proof/HiddenChanges.lean#L55) | propext, Classical.choice, Quot.sound
[HiddenChanges.canonical](proof/HiddenChanges.lean#L58) | propext, Classical.choice, Quot.sound
[HiddenChanges.nesting](proof/HiddenChanges.lean#L65) | propext, Classical.choice, Quot.sound
[HiddenChanges.ceiling](proof/HiddenChanges.lean#L71) | propext, Classical.choice, Quot.sound
[HiddenChanges.shape](proof/HiddenChanges.lean#L79) | propext, Classical.choice, Quot.sound
[HiddenChanges.frontier](proof/HiddenChanges.lean#L98) | propext, Classical.choice, Quot.sound
[HiddenChanges.each](proof/HiddenChanges.lean#L125) | propext, Classical.choice, Quot.sound
[HiddenChanges.strict](proof/HiddenChanges.lean#L145) | propext, Quot.sound

### Integrated (7)

Statement | Axioms
---|---
[Integrated.infer](proof/Integrated.lean#L13) | propext, Quot.sound
[Integrated.guarantee](proof/Integrated.lean#L29) | propext, Classical.choice, Quot.sound
[Integrated.burstGrant](proof/Integrated.lean#L38) | propext, Classical.choice, Quot.sound
[Integrated.tight](proof/Integrated.lean#L46) | propext, Classical.choice, Quot.sound
[Integrated.cutoff](proof/Integrated.lean#L75) | propext, Classical.choice, Quot.sound
[Integrated.joint](proof/Integrated.lean#L90) | propext, Classical.choice, Quot.sound
[Integrated.queue](proof/Integrated.lean#L108) | propext, Classical.choice, Quot.sound

### Terminal (8)

Statement | Axioms
---|---
[Terminal.dueIff](proof/Terminal.lean#L75) | propext
[Terminal.permits](proof/Terminal.lean#L79) | propext
[Terminal.downOK](proof/Terminal.lean#L95) | propext, Quot.sound
[Terminal.rewriteBoth](proof/Terminal.lean#L98) | propext
[Terminal.together](proof/Terminal.lean#L111) | propext, Quot.sound
[Terminal.sufficient](proof/Terminal.lean#L124) | propext, Quot.sound
[Terminal.refl](proof/Terminal.lean#L132) | —
[Terminal.trans](proof/Terminal.lean#L133) | —

### Futures (9)

Statement | Axioms
---|---
[Futures.now](proof/Futures.lean#L6) | —
[Futures.tail](proof/Futures.lean#L9) | —
[Futures.isolate](proof/Futures.lean#L16) | propext, Classical.choice, Quot.sound
[Futures.keepDebt](proof/Futures.lean#L38) | propext, Classical.choice, Quot.sound
[Futures.timing](proof/Futures.lean#L52) | propext, Quot.sound
[Futures.necessary](proof/Futures.lean#L74) | propext, Classical.choice, Quot.sound
[Futures.exact](proof/Futures.lean#L88) | propext, Classical.choice, Quot.sound
[Futures.same](proof/Futures.lean#L98) | propext, Quot.sound
[Futures.quotient](proof/Futures.lean#L103) | propext, Classical.choice, Quot.sound

### Merge (9)

Statement | Axioms
---|---
[Merge.compare](proof/Merge.lean#L19) | propext, Classical.choice, Quot.sound
[Merge.glb](proof/Merge.lean#L24) | propext, Quot.sound
[Merge.active](proof/Merge.lean#L29) | propext
[Merge.lower](proof/Merge.lean#L32) | propext, Classical.choice, Quot.sound
[Merge.greatest](proof/Merge.lean#L42) | propext, Classical.choice, Quot.sound
[Merge.iffCommon](proof/Merge.lean#L51) | propext, Classical.choice, Quot.sound
[Merge.deadline](proof/Merge.lean#L64) | propext
[Merge.choice](proof/Merge.lean#L72) | propext, Classical.choice, Quot.sound
[Merge.countInsufficient](proof/Merge.lean#L81) | propext, Classical.choice, Quot.sound

### WordBudget (14)

Statement | Axioms
---|---
[WordBudget.small](proof/WordBudget.lean#L18) | propext, Quot.sound
[WordBudget.number](proof/WordBudget.lean#L22) | propext, Classical.choice, Quot.sound
[WordBudget.finiteSlot](proof/WordBudget.lean#L27) | propext, Classical.choice, Quot.sound
[WordBudget.smallWord](proof/WordBudget.lean#L40) | propext, Quot.sound
[WordBudget.readSmall](proof/WordBudget.lean#L51) | propext
[WordBudget.round](proof/WordBudget.lean#L58) | propext, Quot.sound
[WordBudget.back](proof/WordBudget.lean#L70) | propext, Quot.sound
[WordBudget.inRange](proof/WordBudget.lean#L92) | propext, Quot.sound
[WordBudget.loaded](proof/WordBudget.lean#L99) | propext, Classical.choice, Quot.sound
[WordBudget.decode](proof/WordBudget.lean#L104) | propext, Quot.sound
[WordBudget.rerank](proof/WordBudget.lean#L123) | propext, Classical.choice, Quot.sound
[WordBudget.unchanged](proof/WordBudget.lean#L136) | propext, Quot.sound
[WordBudget.full](proof/WordBudget.lean#L143) | propext
[WordBudget.minimum](proof/WordBudget.lean#L154) | propext, Classical.choice, Quot.sound

### Succession (6)

Statement | Axioms
---|---
[Succession.oneStep](proof/Succession.lean#L22) | propext, Classical.choice, Quot.sound
[Succession.substitution](proof/Succession.lean#L50) | propext, Classical.choice, Quot.sound
[Succession.traceSafe](proof/Succession.lean#L65) | propext, Quot.sound
[Succession.latched](proof/Succession.lean#L76) | propext
[Succession.directFailure](proof/Succession.lean#L95) | propext, Quot.sound
[Succession.deadlocked](proof/Succession.lean#L107) | —

### TimedSwap (9)

Statement | Axioms
---|---
[TimedSwap.preserve](proof/TimedSwap.lean#L41) | propext, Quot.sound
[TimedSwap.advance](proof/TimedSwap.lean#L53) | propext, Quot.sound
[TimedSwap.lineage](proof/TimedSwap.lean#L85) | propext, Quot.sound
[TimedSwap.attributed](proof/TimedSwap.lean#L100) | propext, Classical.choice, Quot.sound
[TimedSwap.stop](proof/TimedSwap.lean#L113) | propext, Classical.choice, Quot.sound
[TimedSwap.reset](proof/TimedSwap.lean#L124) | propext
[TimedSwap.freshStart](proof/TimedSwap.lean#L131) | —
[TimedSwap.certify](proof/TimedSwap.lean#L148) | —
[TimedSwap.rawStop](proof/TimedSwap.lean#L162) | propext, Classical.choice, Quot.sound

### Perpetual (10)

Statement | Axioms
---|---
[Perpetual.decodes](proof/Perpetual.lean#L37) | propext, Quot.sound
[Perpetual.mono](proof/Perpetual.lean#L40) | propext, Quot.sound
[Perpetual.unchanged](proof/Perpetual.lean#L49) | propext
[Perpetual.completed](proof/Perpetual.lean#L52) | propext, Quot.sound
[Perpetual.conforms](proof/Perpetual.lean#L58) | propext, Quot.sound
[Perpetual.fresh](proof/Perpetual.lean#L85) | propext, Classical.choice, Quot.sound
[Perpetual.authentic](proof/Perpetual.lean#L97) | propext, Classical.choice, Quot.sound
[Perpetual.stream](proof/Perpetual.lean#L103) | —
[Perpetual.productive](proof/Perpetual.lean#L115) | propext, Classical.choice, Quot.sound
[Perpetual.mayStop](proof/Perpetual.lean#L122) | —

### Overlap (6)

Statement | Axioms
---|---
[Overlap.backwards](proof/Overlap.lean#L10) | propext
[Overlap.reach](proof/Overlap.lean#L28) | propext
[Overlap.once](proof/Overlap.lean#L41) | propext
[Overlap.exact](proof/Overlap.lean#L55) | propext
[Overlap.noLiveOverlap](proof/Overlap.lean#L67) | propext, Classical.choice, Quot.sound
[Overlap.copied](proof/Overlap.lean#L79) | propext

### Pause (6)

Statement | Axioms
---|---
[Pause.after](proof/Pause.lean#L17) | propext, Quot.sound
[Pause.exact](proof/Pause.lean#L56) | propext, Classical.choice, Quot.sound
[Pause.existsNext](proof/Pause.lean#L66) | propext, Quot.sound
[Pause.chain](proof/Pause.lean#L72) | propext
[Pause.noReset](proof/Pause.lean#L83) | propext, Classical.choice, Quot.sound
[Pause.monotone](proof/Pause.lean#L92) | propext, Classical.choice, Quot.sound

### TransferCheck (12)

Statement | Axioms
---|---
[TransferCheck.pairingSpec](proof/TransferCheck.lean#L18) | propext
[TransferCheck.kindSpec](proof/TransferCheck.lean#L20) | propext
[TransferCheck.timeSpec](proof/TransferCheck.lean#L22) | propext, Quot.sound
[TransferCheck.grantsSpec](proof/TransferCheck.lean#L28) | propext
[TransferCheck.logical](proof/TransferCheck.lean#L44) | —
[TransferCheck.reflects](proof/TransferCheck.lean#L47) | propext, Quot.sound
[TransferCheck.audit](proof/TransferCheck.lean#L54) | propext, Classical.choice, Quot.sound
[TransferCheck.timing](proof/TransferCheck.lean#L58) | propext, Classical.choice, Quot.sound
[TransferCheck.agreement](proof/TransferCheck.lean#L64) | propext, Classical.choice, Quot.sound
[TransferCheck.deadlines](proof/TransferCheck.lean#L79) | —
[TransferCheck.dropped](proof/TransferCheck.lean#L83) | —
[TransferCheck.bits](proof/TransferCheck.lean#L87) | —

### Conservative (9)

Statement | Axioms
---|---
[Conservative.safe](proof/Conservative.lean#L12) | propext, Quot.sound
[Conservative.limited](proof/Conservative.lean#L27) | propext
[Conservative.bitLt](proof/Conservative.lean#L30) | —
[Conservative.codeRange](proof/Conservative.lean#L32) | propext, Quot.sound
[Conservative.plusWord](proof/Conservative.lean#L36) | propext, Quot.sound
[Conservative.recover](proof/Conservative.lean#L46) | propext, Quot.sound
[Conservative.inverse](proof/Conservative.lean#L63) | propext, Quot.sound
[Conservative.agree](proof/Conservative.lean#L81) | propext, Quot.sound
[Conservative.minimum](proof/Conservative.lean#L94) | propext, Classical.choice, Quot.sound

### WitnessCut (7)

Statement | Axioms
---|---
[WitnessCut.single](proof/WitnessCut.lean#L38) | propext, Classical.choice, Quot.sound
[WitnessCut.double](proof/WitnessCut.lean#L47) | propext, Classical.choice, Quot.sound
[WitnessCut.extendReady](proof/WitnessCut.lean#L61) | —
[WitnessCut.least](proof/WitnessCut.lean#L67) | —
[WitnessCut.extendSafe](proof/WitnessCut.lean#L71) | —
[WitnessCut.exact](proof/WitnessCut.lean#L80) | propext, Classical.choice, Quot.sound
[WitnessCut.monotone](proof/WitnessCut.lean#L91) | propext, Classical.choice, Quot.sound

### FaultCuts (7)

Statement | Axioms
---|---
[FaultCuts.limit](proof/FaultCuts.lean#L28) | propext, Classical.choice, Quot.sound
[FaultCuts.remainingIff](proof/FaultCuts.lean#L33) | propext, Classical.choice, Quot.sound
[FaultCuts.available](proof/FaultCuts.lean#L72) | —
[FaultCuts.singleCut](proof/FaultCuts.lean#L76) | propext, Classical.choice, Quot.sound
[FaultCuts.doubleCut](proof/FaultCuts.lean#L91) | propext, Classical.choice, Quot.sound
[FaultCuts.stable](proof/FaultCuts.lean#L108) | propext, Quot.sound
[FaultCuts.totalReset](proof/FaultCuts.lean#L111) | propext, Classical.choice, Quot.sound

### Charters (9)

Statement | Axioms
---|---
[Charters.validity](proof/Charters.lean#L37) | propext, Classical.choice, Quot.sound
[Charters.uniqueness](proof/Charters.lean#L46) | propext, Classical.choice, Quot.sound
[Charters.frontier](proof/Charters.lean#L58) | propext, Classical.choice, Quot.sound
[Charters.safe](proof/Charters.lean#L64) | propext, Classical.choice, Quot.sound
[Charters.projection](proof/Charters.lean#L77) | propext, Classical.choice, Quot.sound
[Charters.deploy](proof/Charters.lean#L81) | propext, Classical.choice, Quot.sound
[Charters.unrepresented](proof/Charters.lean#L84) | propext, Quot.sound
[Charters.disjoint](proof/Charters.lean#L90) | propext, Quot.sound
[Charters.symmetric](proof/Charters.lean#L97) | propext, Classical.choice, Quot.sound

### OldAuthority (9)

Statement | Axioms
---|---
[OldAuthority.current](proof/OldAuthority.lean#L44) | propext, Classical.choice, Quot.sound
[OldAuthority.allVersions](proof/OldAuthority.lean#L60) | propext, Classical.choice, Quot.sound
[OldAuthority.erase](proof/OldAuthority.lean#L72) | —
[OldAuthority.allPaths](proof/OldAuthority.lean#L77) | propext, Classical.choice, Quot.sound
[OldAuthority.inherited](proof/OldAuthority.lean#L85) | propext, Classical.choice, Quot.sound
[OldAuthority.validTrace](proof/OldAuthority.lean#L88) | propext, Classical.choice, Quot.sound
[OldAuthority.authorization](proof/OldAuthority.lean#L93) | propext, Classical.choice, Quot.sound
[OldAuthority.noLate](proof/OldAuthority.lean#L104) | propext, Classical.choice, Quot.sound
[OldAuthority.noRival](proof/OldAuthority.lean#L125) | propext, Classical.choice, Quot.sound

### Carousel (12)

Statement | Axioms
---|---
[Carousel.card](proof/Carousel.lean#L23) | propext, Classical.choice, Quot.sound
[Carousel.price](proof/Carousel.lean#L29) | propext, Quot.sound
[Carousel.alternating](proof/Carousel.lean#L30) | propext, Classical.choice, Quot.sound
[Carousel.compromised](proof/Carousel.lean#L35) | propext, Classical.choice, Quot.sound
[Carousel.disjoint](proof/Carousel.lean#L40) | propext, Classical.choice, Quot.sound
[Carousel.criterion](proof/Carousel.lean#L51) | propext, Classical.choice, Quot.sound
[Carousel.splitDuty](proof/Carousel.lean#L77) | —
[Carousel.pattern](proof/Carousel.lean#L108) | propext, Quot.sound
[Carousel.detected](proof/Carousel.lean#L120) | propext, Quot.sound
[Carousel.evidence](proof/Carousel.lean#L129) | propext, Classical.choice, Quot.sound
[Carousel.exclusive](proof/Carousel.lean#L154) | propext, Quot.sound
[Carousel.badHeld](proof/Carousel.lean#L169) | propext, Classical.choice, Quot.sound

### Rotation (11)

Statement | Axioms
---|---
[Rotation.newSeat](proof/Rotation.lean#L20) | propext, Classical.choice, Quot.sound
[Rotation.honest](proof/Rotation.lean#L24) | propext, Quot.sound
[Rotation.take](proof/Rotation.lean#L35) | propext, Classical.choice, Quot.sound
[Rotation.send](proof/Rotation.lean#L44) | propext, Classical.choice, Quot.sound
[Rotation.advance](proof/Rotation.lean#L55) | propext, Classical.choice, Quot.sound
[Rotation.cycle](proof/Rotation.lean#L64) | propext, Classical.choice, Quot.sound
[Rotation.productive](proof/Rotation.lean#L74) | propext, Classical.choice, Quot.sound
[Rotation.replaces](proof/Rotation.lean#L78) | propext, Classical.choice, Quot.sound
[Rotation.nonePermanent](proof/Rotation.lean#L83) | propext, Classical.choice, Quot.sound
[Rotation.noFork](proof/Rotation.lean#L87) | propext, Classical.choice, Quot.sound
[Rotation.terminal](proof/Rotation.lean#L95) | propext, Classical.choice, Quot.sound

### SuccessionFailures (11)

Statement | Axioms
---|---
[SuccessionFailures.unchangedLedger](proof/SuccessionFailures.lean#L12) | propext
[SuccessionFailures.candidateOnly](proof/SuccessionFailures.lean#L18) | propext, Classical.choice, Quot.sound
[SuccessionFailures.oneHopFails](proof/SuccessionFailures.lean#L33) | propext, Quot.sound
[SuccessionFailures.blocked](proof/SuccessionFailures.lean#L41) | propext, Classical.choice, Quot.sound
[SuccessionFailures.split](proof/SuccessionFailures.lean#L48) | propext, Classical.choice, Quot.sound
[SuccessionFailures.blindSpot](proof/SuccessionFailures.lean#L56) | propext, Classical.choice, Quot.sound
[SuccessionFailures.forgotten](proof/SuccessionFailures.lean#L65) | propext, Classical.choice, Quot.sound
[SuccessionFailures.alias](proof/SuccessionFailures.lean#L72) | —
[SuccessionFailures.replay](proof/SuccessionFailures.lean#L80) | propext
[SuccessionFailures.bypass](proof/SuccessionFailures.lean#L86) | —
[SuccessionFailures.noClassifier](proof/SuccessionFailures.lean#L94) | —

### QuorumLab (8)

Statement | Axioms
---|---
[QuorumLab.progress](proof/QuorumLab.lean#L9) | propext, Quot.sound
[QuorumLab.blockedBySilence](proof/QuorumLab.lean#L24) | propext, Quot.sound
[QuorumLab.evaluator](proof/QuorumLab.lean#L37) | propext, Classical.choice, Quot.sound
[QuorumLab.minimum](proof/QuorumLab.lean#L61) | propext, Classical.choice, Quot.sound
[QuorumLab.four](proof/QuorumLab.lean#L69) | propext, Classical.choice, Quot.sound
[QuorumLab.boundary](proof/QuorumLab.lean#L74) | —
[QuorumLab.failBad](proof/QuorumLab.lean#L89) | propext, Quot.sound
[QuorumLab.serveThree](proof/QuorumLab.lean#L97) | propext

### Retention (8)

Statement | Axioms
---|---
[Retention.shrinks](proof/Retention.lean#L13) | propext, Classical.choice, Quot.sound
[Retention.terminalTest](proof/Retention.lean#L26) | propext, Classical.choice, Quot.sound
[Retention.uniform](proof/Retention.lean#L41) | propext, Classical.choice, Quot.sound
[Retention.finiteLocks](proof/Retention.lean#L53) | propext, Classical.choice, Quot.sound
[Retention.mobileForever](proof/Retention.lean#L76) | propext, Classical.choice, Quot.sound
[Retention.staticSurvives](proof/Retention.lean#L86) | propext, Classical.choice, Quot.sound
[Retention.reset](proof/Retention.lean#L92) | propext, Classical.choice, Quot.sound
[Retention.smallCase](proof/Retention.lean#L97) | propext, Classical.choice, Quot.sound

### Incumbent (9)

Statement | Axioms
---|---
[Incumbent.forward](proof/Incumbent.lean#L13) | propext, Quot.sound
[Incumbent.closure](proof/Incumbent.lean#L25) | propext, Quot.sound
[Incumbent.alternative](proof/Incumbent.lean#L30) | propext
[Incumbent.delayedLoss](proof/Incumbent.lean#L33) | propext
[Incumbent.selfLoss](proof/Incumbent.lean#L37) | propext
[Incumbent.bounded](proof/Incumbent.lean#L46) | propext, Quot.sound
[Incumbent.injective](proof/Incumbent.lean#L47) | propext, Quot.sound
[Incumbent.separated](proof/Incumbent.lean#L49) | propext, Quot.sound
[Incumbent.reuse](proof/Incumbent.lean#L51) | propext, Quot.sound

### PriorQuorums (5)

Statement | Axioms
---|---
[PriorQuorums.b3](proof/PriorQuorums.lean#L22) | —
[PriorQuorums.q3](proof/PriorQuorums.lean#L34) | propext
[PriorQuorums.canonicalExistence](proof/PriorQuorums.lean#L44) | propext, Classical.choice, Quot.sound
[PriorQuorums.separate](proof/PriorQuorums.lean#L53) | —
[PriorQuorums.limitation](proof/PriorQuorums.lean#L68) | propext

### Moving (5)

Statement | Axioms
---|---
[Moving.dynamicIff](proof/Moving.lean#L44) | propext, Classical.choice, Quot.sound
[Moving.trap](proof/Moving.lean#L80) | —
[Moving.flipWorks](proof/Moving.lean#L108) | propext, Classical.choice, Quot.sound
[Moving.mixedImpossible](proof/Moving.lean#L132) | —
[Moving.noBudget](proof/Moving.lean#L150) | propext, Classical.choice, Quot.sound

### Unbounded (3)

Statement | Axioms
---|---
[Moving.wfIff](proof/Unbounded.lean#L4) | propext, Classical.choice, Quot.sound
[Moving.recurringIff](proof/Unbounded.lean#L45) | propext, Classical.choice, Quot.sound
[Moving.noTerminating](proof/Unbounded.lean#L75) | propext, Quot.sound

### UCB (7)

Statement | Axioms
---|---
[UCB.boundary](proof/UCB.lean#L27) | propext, Classical.choice, Quot.sound
[UCB.obstruction](proof/UCB.lean#L52) | propext, Classical.choice, Quot.sound
[UCB.leastNat](proof/UCB.lean#L63) | propext, Classical.choice, Quot.sound
[UCB.budget](proof/UCB.lean#L83) | propext, Classical.choice, Quot.sound
[UCB.impossible](proof/UCB.lean#L86) | propext, Classical.choice, Quot.sound
[UCB.unified](proof/UCB.lean#L90) | propext, Classical.choice, Quot.sound
[UCB.reserve](proof/UCB.lean#L110) | propext, Classical.choice, Quot.sound

### Meaning (2)

Statement | Axioms
---|---
[Meaning.responseIff](proof/Meaning.lean#L42) | propext, Classical.choice, Quot.sound
[Meaning.joint](proof/Meaning.lean#L79) | propext, Classical.choice, Quot.sound

### Origin (6)

Statement | Axioms
---|---
[Meaning.stays](proof/Origin.lean#L18) | —
[Meaning.original](proof/Origin.lean#L24) | propext, Classical.choice, Quot.sound
[Meaning.trace](proof/Origin.lean#L33) | propext, Quot.sound
[Meaning.service](proof/Origin.lean#L56) | propext, Quot.sound
[Meaning.bridge](proof/Origin.lean#L69) | propext
[Meaning.lift](proof/Origin.lean#L79) | —

### Migration (3)

Statement | Axioms
---|---
[Migration.migration](proof/Migration.lean#L21) | —
[Migration.distinguish](proof/Migration.lean#L36) | propext, Quot.sound
[Migration.repair](proof/Migration.lean#L57) | propext, Classical.choice, Quot.sound

### Bridge (9)

Statement | Axioms
---|---
[Bridge.qualifiedOn](proof/Bridge.lean#L20) | propext, Classical.choice, Quot.sound
[Bridge.exactGap](proof/Bridge.lean#L29) | propext, Classical.choice, Quot.sound
[Bridge.four](proof/Bridge.lean#L57) | propext, Quot.sound
[Test.path](proof/Bridge.lean#L82) | propext, Classical.choice, Quot.sound
[Test.needsABit](proof/Bridge.lean#L94) | propext, Classical.choice, Quot.sound
[Test.summaryFails](proof/Bridge.lean#L107) | propext, Classical.choice, Quot.sound
[Test.bitOnThree](proof/Bridge.lean#L113) | propext, Classical.choice, Quot.sound
[Test.invariant](proof/Bridge.lean#L129) | propext, Classical.choice, Quot.sound
[Test.singleBit](proof/Bridge.lean#L159) | propext, Classical.choice, Quot.sound

### Effect (6)

Statement | Axioms
---|---
[Effect.conservative](proof/Effect.lean#L34) | —
[Effect.least](proof/Effect.lean#L38) | —
[Effect.necessity](proof/Effect.lean#L45) | propext, Classical.choice, Quot.sound
[Effect.sufficient](proof/Effect.lean#L55) | propext, Quot.sound
[Effect.combined](proof/Effect.lean#L66) | propext, Classical.choice, Quot.sound
[Effect.everyPrefix](proof/Effect.lean#L84) | propext, Quot.sound

### Channels (8)

Statement | Axioms
---|---
[Channels.noCollision](proof/Channels.lean#L13) | propext, Classical.choice, Quot.sound
[Channels.sharp](proof/Channels.lean#L33) | propext, Classical.choice, Quot.sound
[Channels.hidden](proof/Channels.lean#L48) | propext, Classical.choice, Quot.sound
[Channels.total](proof/Channels.lean#L96) | propext, Classical.choice, Quot.sound
[Channels.ambiguity](proof/Channels.lean#L103) | propext, Classical.choice, Quot.sound
[Channels.visibleIff](proof/Channels.lean#L115) | propext, Classical.choice, Quot.sound
[Channels.maskedIff](proof/Channels.lean#L126) | propext, Classical.choice, Quot.sound
[Channels.jointPrice](proof/Channels.lean#L137) | propext, Classical.choice, Quot.sound

### TwinEffect (5)

Statement | Axioms
---|---
[TwinEffect.evidenceLift](proof/TwinEffect.lean#L14) | propext, Classical.choice, Quot.sound
[TwinEffect.pair](proof/TwinEffect.lean#L37) | propext, Classical.choice, Quot.sound
[TwinEffect.receiptFails](proof/TwinEffect.lean#L41) | propext, Classical.choice, Quot.sound
[TwinEffect.visibleFour](proof/TwinEffect.lean#L47) | propext, Classical.choice, Quot.sound
[TwinEffect.hiddenFive](proof/TwinEffect.lean#L54) | propext, Classical.choice, Quot.sound

### Repair (7)

Statement | Axioms
---|---
[Repair.criterion](proof/Repair.lean#L17) | propext, Classical.choice, Quot.sound
[Repair.unique](proof/Repair.lean#L42) | propext, Classical.choice, Quot.sound
[Repair.greatest](proof/Repair.lean#L53) | propext, Quot.sound
[Repair.paidInsufficient](proof/Repair.lean#L80) | propext, Classical.choice, Quot.sound
[Repair.futureSuffices](proof/Repair.lean#L86) | propext, Classical.choice, Quot.sound
[Repair.repeated](proof/Repair.lean#L99) | propext, Classical.choice, Quot.sound
[Repair.duplicate](proof/Repair.lean#L106) | propext, Classical.choice, Quot.sound

### EffectTransfer (6)

Statement | Axioms
---|---
[EffectTransfer.settle](proof/EffectTransfer.lean#L18) | propext, Classical.choice, Quot.sound
[EffectTransfer.exact](proof/EffectTransfer.lean#L39) | propext, Classical.choice, Quot.sound
[EffectTransfer.joint](proof/EffectTransfer.lean#L57) | propext, Classical.choice, Quot.sound
[EffectTransfer.exactlyAmbiguous](proof/EffectTransfer.lean#L74) | propext, Classical.choice, Quot.sound
[EffectTransfer.cannotRetry](proof/EffectTransfer.lean#L90) | propext, Classical.choice, Quot.sound
[EffectTransfer.twins](proof/EffectTransfer.lean#L95) | propext, Classical.choice, Quot.sound

### Tagged (9)

Statement | Axioms
---|---
[Tagged.stays](proof/Tagged.lean#L13) | propext, Quot.sound
[Tagged.collide](proof/Tagged.lean#L23) | propext, Classical.choice, Quot.sound
[Tagged.criterion](proof/Tagged.lean#L58) | propext, Classical.choice, Quot.sound
[Tagged.publicCase](proof/Tagged.lean#L68) | propext, Classical.choice, Quot.sound
[Tagged.hiddenCase](proof/Tagged.lean#L77) | propext, Classical.choice, Quot.sound
[Tagged.refineTag](proof/Tagged.lean#L87) | propext, Quot.sound
[Tagged.covers](proof/Tagged.lean#L101) | propext, Classical.choice, Quot.sound
[Tagged.separation](proof/Tagged.lean#L109) | propext, Classical.choice, Quot.sound
[Tagged.joint](proof/Tagged.lean#L120) | propext, Classical.choice, Quot.sound

### SidePrice (6)

Statement | Axioms
---|---
[SidePrice.pairConflict](proof/SidePrice.lean#L12) | propext, Classical.choice, Quot.sound
[SidePrice.lower](proof/SidePrice.lean#L27) | propext, Classical.choice, Quot.sound
[SidePrice.available](proof/SidePrice.lean#L54) | propext, Classical.choice, Quot.sound
[SidePrice.separates](proof/SidePrice.lean#L76) | propext, Classical.choice, Quot.sound
[SidePrice.minimum](proof/SidePrice.lean#L93) | propext, Classical.choice, Quot.sound
[SidePrice.four](proof/SidePrice.lean#L103) | propext, Classical.choice, Quot.sound

### OneSink (10)

Statement | Axioms
---|---
[OneSink.start](proof/OneSink.lean#L27) | —
[OneSink.migrate](proof/OneSink.lean#L32) | —
[OneSink.keepIff](proof/OneSink.lean#L46) | propext, Quot.sound
[OneSink.exact](proof/OneSink.lean#L68) | propext, Classical.choice, Quot.sound
[OneSink.attempt](proof/OneSink.lean#L77) | propext, Classical.choice, Quot.sound
[OneSink.safe](proof/OneSink.lean#L103) | propext, Classical.choice, Quot.sound
[OneSink.nondecreasing](proof/OneSink.lean#L111) | —
[OneSink.delivered](proof/OneSink.lean#L122) | propext, Classical.choice, Quot.sound
[OneSink.closed](proof/OneSink.lean#L130) | propext, Quot.sound
[OneSink.noLater](proof/OneSink.lean#L145) | propext, Quot.sound

### EndToEnd (9)

Statement | Axioms
---|---
[EndToEnd.action](proof/EndToEnd.lean#L19) | —
[EndToEnd.reach](proof/EndToEnd.lean#L25) | —
[EndToEnd.bound](proof/EndToEnd.lean#L30) | propext, Classical.choice, Quot.sound
[EndToEnd.recurrence](proof/EndToEnd.lean#L33) | propext, Classical.choice, Quot.sound
[EndToEnd.firstHit](proof/EndToEnd.lean#L52) | propext, Classical.choice, Quot.sound
[EndToEnd.eventual](proof/EndToEnd.lean#L67) | propext, Classical.choice, Quot.sound
[EndToEnd.idle](proof/EndToEnd.lean#L86) | propext, Classical.choice, Quot.sound
[EndToEnd.combined](proof/EndToEnd.lean#L96) | propext, Classical.choice, Quot.sound
[EndToEnd.fenced](proof/EndToEnd.lean#L112) | propext, Classical.choice, Quot.sound

### AmbiguousPrefix (10)

Statement | Axioms
---|---
[AmbiguousPrefix.total](proof/AmbiguousPrefix.lean#L36) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.stageOne](proof/AmbiguousPrefix.lean#L41) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.stageTwo](proof/AmbiguousPrefix.lean#L47) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.keepAll](proof/AmbiguousPrefix.lean#L53) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.alternative](proof/AmbiguousPrefix.lean#L59) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.erased](proof/AmbiguousPrefix.lean#L67) | propext, Quot.sound
[AmbiguousPrefix.unpaid](proof/AmbiguousPrefix.lean#L72) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.counterexample](proof/AmbiguousPrefix.lean#L78) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.missingPremise](proof/AmbiguousPrefix.lean#L91) | propext, Classical.choice, Quot.sound
[AmbiguousPrefix.stillQualified](proof/AmbiguousPrefix.lean#L95) | propext, Classical.choice, Quot.sound

### Belief (7)

Statement | Axioms
---|---
[Belief.conservative](proof/Belief.lean#L18) | —
[Belief.least](proof/Belief.lean#L22) | —
[Belief.step](proof/Belief.lean#L29) | —
[Belief.readout](proof/Belief.lean#L39) | propext, Quot.sound
[Belief.realBranch](proof/Belief.lean#L53) | propext, Classical.choice, Quot.sound
[Belief.repaired](proof/Belief.lean#L57) | propext, Classical.choice, Quot.sound
[Belief.noExact](proof/Belief.lean#L63) | propext, Classical.choice, Quot.sound

### ReplayMemory (8)

Statement | Axioms
---|---
[ReplayMemory.round](proof/ReplayMemory.lean#L8) | propext, Quot.sound
[ReplayMemory.inverse](proof/ReplayMemory.lean#L15) | propext, Quot.sound
[ReplayMemory.distinguish](proof/ReplayMemory.lean#L32) | propext, Quot.sound
[ReplayMemory.minimum](proof/ReplayMemory.lean#L41) | propext, Classical.choice, Quot.sound
[ReplayMemory.ordering](proof/ReplayMemory.lean#L70) | —
[ReplayMemory.split](proof/ReplayMemory.lean#L77) | —
[ReplayMemory.retire](proof/ReplayMemory.lean#L85) | —
[ReplayMemory.afterRecovery](proof/ReplayMemory.lean#L92) | —

### RecoveryLab (7)

Statement | Axioms
---|---
[RecoveryLab.price](proof/RecoveryLab.lean#L13) | propext, Classical.choice, Quot.sound
[RecoveryLab.invisible](proof/RecoveryLab.lean#L28) | propext, Classical.choice, Quot.sound
[RecoveryLab.public](proof/RecoveryLab.lean#L36) | propext, Classical.choice, Quot.sound
[RecoveryLab.retireSafe](proof/RecoveryLab.lean#L47) | propext, Quot.sound
[RecoveryLab.next](proof/RecoveryLab.lean#L63) | propext, Quot.sound
[RecoveryLab.trace](proof/RecoveryLab.lean#L77) | propext, Quot.sound
[RecoveryLab.atMostOne](proof/RecoveryLab.lean#L82) | propext, Classical.choice, Quot.sound

### Envelope (15)

Statement | Axioms
---|---
[Envelope.formula](proof/Envelope.lean#L20) | —
[Envelope.optimal](proof/Envelope.lean#L28) | —
[Envelope.sound](proof/Envelope.lean#L35) | —
[Envelope.monotone](proof/Envelope.lean#L38) | —
[Envelope.allPrefixes](proof/Envelope.lean#L43) | —
[Envelope.exactIff](proof/Envelope.lean#L51) | propext, Quot.sound
[Envelope.joint](proof/Envelope.lean#L65) | propext, Quot.sound
[Envelope.necessary](proof/Envelope.lean#L73) | propext, Classical.choice, Quot.sound
[Envelope.keeps](proof/Envelope.lean#L77) | propext, Classical.choice, Quot.sound
[Envelope.totalFine](proof/Envelope.lean#L86) | propext, Classical.choice, Quot.sound
[Envelope.separatesFine](proof/Envelope.lean#L92) | propext, Classical.choice, Quot.sound
[Envelope.notOrdered](proof/Envelope.lean#L104) | propext, Classical.choice, Quot.sound
[Envelope.strict](proof/Envelope.lean#L113) | propext, Classical.choice, Quot.sound
[Envelope.totalBlind](proof/Envelope.lean#L122) | propext, Classical.choice, Quot.sound
[Envelope.historyBetter](proof/Envelope.lean#L127) | propext, Classical.choice, Quot.sound

### ReadCut (7)

Statement | Axioms
---|---
[ReadCut.partition](proof/ReadCut.lean#L26) | propext, Quot.sound
[ReadCut.collisionBound](proof/ReadCut.lean#L35) | propext, Quot.sound
[ReadCut.decode](proof/ReadCut.lean#L44) | propext, Quot.sound
[ReadCut.lengthClash](proof/ReadCut.lean#L60) | propext, Quot.sound
[ReadCut.common](proof/ReadCut.lean#L63) | propext, Classical.choice, Quot.sound
[ReadCut.exactDelay](proof/ReadCut.lean#L81) | propext, Classical.choice, Quot.sound
[ReadCut.shortExample](proof/ReadCut.lean#L96) | propext, Classical.choice, Quot.sound

### SampleClock (7)

Statement | Axioms
---|---
[SampleClock.fewer](proof/SampleClock.lean#L14) | propext, Quot.sound
[SampleClock.included](proof/SampleClock.lean#L22) | propext, Quot.sound
[SampleClock.firstZero](proof/SampleClock.lean#L32) | propext, Quot.sound
[SampleClock.prefixNone](proof/SampleClock.lean#L41) | propext, Quot.sound
[SampleClock.attainable](proof/SampleClock.lean#L50) | propext, Classical.choice, Quot.sound
[SampleClock.ready](proof/SampleClock.lean#L77) | propext, Quot.sound
[SampleClock.online](proof/SampleClock.lean#L95) | propext, Classical.choice, Quot.sound

### FinishCut (7)

Statement | Axioms
---|---
[FinishCut.readPrefix](proof/FinishCut.lean#L6) | propext, Quot.sound
[FinishCut.enough](proof/FinishCut.lean#L16) | propext, Quot.sound
[FinishCut.validBranch](proof/FinishCut.lean#L38) | propext, Classical.choice, Quot.sound
[FinishCut.necessary](proof/FinishCut.lean#L54) | propext, Classical.choice, Quot.sound
[FinishCut.sharp](proof/FinishCut.lean#L78) | propext, Classical.choice, Quot.sound
[FinishCut.unbounded](proof/FinishCut.lean#L89) | —
[FinishCut.noEarly](proof/FinishCut.lean#L93) | propext, Quot.sound

### Interrogate (8)

Statement | Axioms
---|---
[Interrogate.single](proof/Interrogate.lean#L16) | —
[Interrogate.samePath](proof/Interrogate.lean#L35) | propext
[Interrogate.finiteWitness](proof/Interrogate.lean#L45) | propext
[Interrogate.blind](proof/Interrogate.lean#L55) | propext
[Interrogate.pairwise](proof/Interrogate.lean#L66) | propext
[Interrogate.small](proof/Interrogate.lean#L76) | propext, Quot.sound
[Interrogate.noTotalSearch](proof/Interrogate.lean#L85) | propext, Quot.sound
[Interrogate.one](proof/Interrogate.lean#L99) | —

### SplitPlant (12)

Statement | Axioms
---|---
[SplitPlant.oldBound](proof/SplitPlant.lean#L44) | propext
[SplitPlant.reader](proof/SplitPlant.lean#L49) | propext, Quot.sound
[SplitPlant.oneShot](proof/SplitPlant.lean#L53) | —
[SplitPlant.safe](proof/SplitPlant.lean#L58) | propext, Quot.sound
[SplitPlant.monotone](proof/SplitPlant.lean#L70) | propext
[SplitPlant.retired](proof/SplitPlant.lean#L74) | propext, Quot.sound
[SplitPlant.closed](proof/SplitPlant.lean#L80) | propext
[SplitPlant.frozen](proof/SplitPlant.lean#L85) | propext
[SplitPlant.progress](proof/SplitPlant.lean#L95) | propext, Quot.sound
[SplitPlant.logIrrelevant](proof/SplitPlant.lean#L107) | —
[SplitPlant.staleRead](proof/SplitPlant.lean#L115) | propext, Quot.sound
[SplitPlant.race](proof/SplitPlant.lean#L123) | —

### Restart (10)

Statement | Axioms
---|---
[Restart.possible](proof/Restart.lean#L16) | propext, Quot.sound
[Restart.invariant](proof/Restart.lean#L26) | propext, Quot.sound
[Restart.unit](proof/Restart.lean#L30) | propext, Quot.sound
[Restart.historical](proof/Restart.lean#L33) | propext, Classical.choice, Quot.sound
[Restart.eventual](proof/Restart.lean#L59) | propext, Classical.choice, Quot.sound
[Restart.stopped](proof/Restart.lean#L74) | propext, Quot.sound
[Restart.fenced](proof/Restart.lean#L85) | propext
[Restart.lastEffect](proof/Restart.lean#L107) | propext, Quot.sound
[Restart.simulation](proof/Restart.lean#L117) | propext, Quot.sound
[Restart.transfer](proof/Restart.lean#L132) | propext, Quot.sound

### Meter (10)

Statement | Axioms
---|---
[Meter.embed](proof/Meter.lean#L26) | —
[Meter.readback](proof/Meter.lean#L34) | propext, Quot.sound
[Meter.liftPrefix](proof/Meter.lean#L45) | propext, Quot.sound
[Meter.timeLower](proof/Meter.lean#L52) | propext, Classical.choice, Quot.sound
[Meter.constantWord](proof/Meter.lean#L61) | propext, Quot.sound
[Meter.overlap](proof/Meter.lean#L66) | propext, Quot.sound
[Meter.amplitudeLower](proof/Meter.lean#L78) | propext, Quot.sound
[Meter.constructive](proof/Meter.lean#L88) | propext, Quot.sound
[Meter.joint](proof/Meter.lean#L99) | propext, Classical.choice, Quot.sound
[Meter.exampleCut](proof/Meter.lean#L104) | propext, Classical.choice, Quot.sound

### Interface (7)

Statement | Axioms
---|---
[Interface.valid](proof/Interface.lean#L21) | propext, Quot.sound
[Interface.guarantee](proof/Interface.lean#L31) | propext, Classical.choice, Quot.sound
[Interface.witness](proof/Interface.lean#L73) | propext, Quot.sound
[Interface.cut](proof/Interface.lean#L94) | propext
[Interface.zombie](proof/Interface.lean#L105) | —
[Interface.cancelled](proof/Interface.lean#L112) | —
[Interface.lossForever](proof/Interface.lean#L118) | —

### Calibrated (6)

Statement | Axioms
---|---
[Calibrated.normalize](proof/Calibrated.lean#L16) | propext, Quot.sound
[Calibrated.reverse](proof/Calibrated.lean#L27) | propext, Quot.sound
[Calibrated.upper](proof/Calibrated.lean#L44) | propext, Quot.sound
[Calibrated.exactCost](proof/Calibrated.lean#L53) | propext, Classical.choice, Quot.sound
[Calibrated.threshold](proof/Calibrated.lean#L63) | propext, Classical.choice, Quot.sound
[Calibrated.exampleGain](proof/Calibrated.lean#L68) | propext, Classical.choice, Quot.sound

### SplitLab (5)

Statement | Axioms
---|---
[SplitLab.throughChanges](proof/SplitLab.lean#L40) | propext, Classical.choice, Quot.sound
[SplitLab.enabled](proof/SplitLab.lean#L72) | propext, Classical.choice, Quot.sound
[SplitLab.rebase](proof/SplitLab.lean#L80) | —
[SplitLab.supported](proof/SplitLab.lean#L103) | propext, Classical.choice, Quot.sound
[SplitLab.allRuns](proof/SplitLab.lean#L112) | propext, Classical.choice, Quot.sound

### VersionRead (8)

Statement | Axioms
---|---
[VersionRead.diagonal](proof/VersionRead.lean#L30) | propext, Classical.choice, Quot.sound
[VersionRead.chargeMono](proof/VersionRead.lean#L36) | —
[VersionRead.aligned](proof/VersionRead.lean#L47) | propext, Quot.sound
[VersionRead.positive](proof/VersionRead.lean#L54) | propext, Classical.choice, Quot.sound
[VersionRead.negative](proof/VersionRead.lean#L66) | propext, Classical.choice, Quot.sound
[VersionRead.posOK](proof/VersionRead.lean#L95) | propext, Classical.choice, Quot.sound
[VersionRead.negOK](proof/VersionRead.lean#L109) | propext, Classical.choice, Quot.sound
[VersionRead.clashBound](proof/VersionRead.lean#L127) | propext, Quot.sound

### VersionTwins (6)

Statement | Axioms
---|---
[VersionTwins.sameWord](proof/VersionTwins.lean#L5) | propext, Classical.choice, Quot.sound
[VersionTwins.constantSeries](proof/VersionTwins.lean#L30) | propext, Quot.sound
[VersionTwins.commonReading](proof/VersionTwins.lean#L41) | propext, Quot.sound
[VersionTwins.codeSeries](proof/VersionTwins.lean#L54) | propext
[VersionTwins.short](proof/VersionTwins.lean#L71) | propext, Classical.choice, Quot.sound
[VersionTwins.exactOverlap](proof/VersionTwins.lean#L91) | propext, Classical.choice, Quot.sound

### UniformWindow (7)

Statement | Axioms
---|---
[UniformWindow.allPairs](proof/UniformWindow.lean#L18) | propext, Quot.sound
[UniformWindow.sound](proof/UniformWindow.lean#L29) | propext, Classical.choice, Quot.sound
[UniformWindow.bounded](proof/UniformWindow.lean#L40) | propext
[UniformWindow.attained](proof/UniformWindow.lean#L49) | propext, Quot.sound
[UniformWindow.forward](proof/UniformWindow.lean#L66) | propext, Classical.choice, Quot.sound
[UniformWindow.reverse](proof/UniformWindow.lean#L104) | propext, Classical.choice, Quot.sound
[UniformWindow.universal](proof/UniformWindow.lean#L123) | propext, Classical.choice, Quot.sound

### BlindFleet (10)

Statement | Axioms
---|---
[BlindFleet.known](proof/BlindFleet.lean#L5) | propext, Classical.choice, Quot.sound
[BlindFleet.reduction](proof/BlindFleet.lean#L12) | propext, Classical.choice, Quot.sound
[BlindFleet.tagLaw](proof/BlindFleet.lean#L28) | propext, Classical.choice, Quot.sound
[BlindFleet.extend](proof/BlindFleet.lean#L48) | propext, Classical.choice, Quot.sound
[BlindFleet.closed](proof/BlindFleet.lean#L62) | propext, Classical.choice, Quot.sound
[BlindFleet.forever](proof/BlindFleet.lean#L73) | propext, Classical.choice, Quot.sound
[BlindFleet.inForce](proof/BlindFleet.lean#L79) | propext, Classical.choice, Quot.sound
[BlindFleet.foreverAmbiguous](proof/BlindFleet.lean#L90) | propext, Classical.choice, Quot.sound
[BlindFleet.timeGap](proof/BlindFleet.lean#L103) | propext, Classical.choice, Quot.sound
[BlindFleet.clockGap](proof/BlindFleet.lean#L110) | propext, Classical.choice, Quot.sound

### VersionChain (9)

Statement | Axioms
---|---
[VersionChain.block](proof/VersionChain.lean#L10) | propext, Classical.choice, Quot.sound
[VersionChain.stepSafe](proof/VersionChain.lean#L16) | propext, Classical.choice, Quot.sound
[VersionChain.neverTwice](proof/VersionChain.lean#L42) | propext, Classical.choice, Quot.sound
[VersionChain.integrated](proof/VersionChain.lean#L49) | propext, Classical.choice, Quot.sound
[VersionChain.resolves](proof/VersionChain.lean#L61) | propext, Classical.choice, Quot.sound
[VersionChain.realizes](proof/VersionChain.lean#L71) | propext, Classical.choice, Quot.sound
[VersionChain.progressIff](proof/VersionChain.lean#L80) | propext, Classical.choice, Quot.sound
[VersionChain.hides](proof/VersionChain.lean#L89) | propext, Quot.sound
[VersionChain.noService](proof/VersionChain.lean#L108) | propext, Classical.choice, Quot.sound

### SegmentRule (7)

Statement | Axioms
---|---
[SegmentRule.conflict](proof/SegmentRule.lean#L17) | propext, Classical.choice, Quot.sound
[SegmentRule.law](proof/SegmentRule.lean#L41) | propext, Classical.choice, Quot.sound
[SegmentRule.free](proof/SegmentRule.lean#L64) | propext, Classical.choice, Quot.sound
[SegmentRule.linked](proof/SegmentRule.lean#L90) | propext, Classical.choice, Quot.sound
[SegmentRule.projections](proof/SegmentRule.lean#L96) | propext
[SegmentRule.unlinked](proof/SegmentRule.lean#L106) | propext, Classical.choice, Quot.sound
[SegmentRule.reset](proof/SegmentRule.lean#L116) | propext, Classical.choice, Quot.sound

### ScopeCut (7)

Statement | Axioms
---|---
[ScopeCut.repeatValue](proof/ScopeCut.lean#L25) | propext, Classical.choice, Quot.sound
[ScopeCut.repeatedPair](proof/ScopeCut.lean#L43) | propext, Classical.choice, Quot.sound
[ScopeCut.before](proof/ScopeCut.lean#L71) | propext, Quot.sound
[ScopeCut.replay](proof/ScopeCut.lean#L76) | —
[ScopeCut.cutoff](proof/ScopeCut.lean#L89) | propext, Classical.choice, Quot.sound
[ScopeCut.atN](proof/ScopeCut.lean#L103) | propext, Classical.choice, Quot.sound
[ScopeCut.exact](proof/ScopeCut.lean#L114) | propext, Classical.choice, Quot.sound

### LongCycle (5)

Statement | Axioms
---|---
[LongCycle.rings](proof/LongCycle.lean#L21) | propext, Quot.sound
[LongCycle.only](proof/LongCycle.lean#L38) | propext, Quot.sound
[LongCycle.meeting](proof/LongCycle.lean#L50) | propext, Classical.choice, Quot.sound
[LongCycle.firstMeeting](proof/LongCycle.lean#L64) | propext, Quot.sound
[LongCycle.delay](proof/LongCycle.lean#L74) | propext, Classical.choice, Quot.sound

### LimitLab (6)

Statement | Axioms
---|---
[LimitLab.terminalLog](proof/LimitLab.lean#L12) | propext, Classical.choice, Quot.sound
[LimitLab.noCommonDeadline](proof/LimitLab.lean#L21) | propext, Classical.choice, Quot.sound
[LimitLab.onePerMode](proof/LimitLab.lean#L29) | propext, Classical.choice, Quot.sound
[LimitLab.example21](proof/LimitLab.lean#L34) | propext, Classical.choice, Quot.sound
[LimitLab.bypass](proof/LimitLab.lean#L47) | —
[LimitLab.rewriteIsNotSafety](proof/LimitLab.lean#L53) | —

### Horizon (11)

Statement | Axioms
---|---
[Horizon.restrict](proof/Horizon.lean#L23) | Quot.sound
[Horizon.actual](proof/Horizon.lean#L28) | —
[Horizon.full](proof/Horizon.lean#L31) | propext, Classical.choice, Quot.sound
[Horizon.optimal](proof/Horizon.lean#L45) | propext, Classical.choice, Quot.sound
[Horizon.excluded](proof/Horizon.lean#L67) | —
[Horizon.each](proof/Horizon.lean#L75) | propext, Classical.choice, Quot.sound
[Horizon.common](proof/Horizon.lean#L91) | propext, Classical.choice, Quot.sound
[Horizon.early](proof/Horizon.lean#L108) | propext, Classical.choice, Quot.sound
[Horizon.boundedOnline](proof/Horizon.lean#L120) | —
[Horizon.onlineOffline](proof/Horizon.lean#L124) | propext, Classical.choice, Quot.sound
[Horizon.closedOnline](proof/Horizon.lean#L129) | propext, Classical.choice, Quot.sound

### ConeTree (5)

Statement | Axioms
---|---
[ConeTree.pigeon](proof/ConeTree.lean#L15) | propext, Classical.choice, Quot.sound
[ConeTree.extend](proof/ConeTree.lean#L32) | propext, Classical.choice, Quot.sound
[ConeTree.diagonal](proof/ConeTree.lean#L52) | propext, Classical.choice, Quot.sound
[ConeTree.exact](proof/ConeTree.lean#L86) | propext, Classical.choice, Quot.sound
[ConeTree.collapses](proof/ConeTree.lean#L101) | propext, Classical.choice, Quot.sound

### PromiseGap (9)

Statement | Axioms
---|---
[PromiseGap.completeLog](proof/PromiseGap.lean#L15) | propext, Classical.choice, Quot.sound
[PromiseGap.realLoss](proof/PromiseGap.lean#L21) | propext, Quot.sound
[PromiseGap.realPaid](proof/PromiseGap.lean#L27) | propext, Quot.sound
[PromiseGap.matchAt](proof/PromiseGap.lean#L38) | propext, Quot.sound
[PromiseGap.foreverPossible](proof/PromiseGap.lean#L42) | propext, Quot.sound
[PromiseGap.notOnline](proof/PromiseGap.lean#L46) | propext, Classical.choice, Quot.sound
[PromiseGap.neverRetry](proof/PromiseGap.lean#L50) | propext, Quot.sound
[PromiseGap.notClosed](proof/PromiseGap.lean#L60) | propext, Classical.choice, Quot.sound
[PromiseGap.deadlineTrap](proof/PromiseGap.lean#L66) | propext, Quot.sound

### DecisionSignal (14)

Statement | Axioms
---|---
[DecisionSignal.atTick](proof/DecisionSignal.lean#L18) | —
[DecisionSignal.readerSound](proof/DecisionSignal.lean#L22) | —
[DecisionSignal.eventual](proof/DecisionSignal.lean#L32) | propext
[DecisionSignal.same](proof/DecisionSignal.lean#L37) | propext, Quot.sound
[DecisionSignal.price](proof/DecisionSignal.lean#L43) | propext, Classical.choice, Quot.sound
[DecisionSignal.noUniform](proof/DecisionSignal.lean#L58) | propext, Classical.choice, Quot.sound
[DecisionSignal.capPrice](proof/DecisionSignal.lean#L62) | propext, Classical.choice, Quot.sound
[DecisionSignal.finiteChoices](proof/DecisionSignal.lean#L66) | propext
[DecisionSignal.missingLimit](proof/DecisionSignal.lean#L74) | propext, Classical.choice, Quot.sound
[DecisionSignal.closedStated](proof/DecisionSignal.lean#L85) | propext, Quot.sound
[DecisionSignal.fullStated](proof/DecisionSignal.lean#L95) | propext, Classical.choice, Quot.sound
[DecisionSignal.noBoundStated](proof/DecisionSignal.lean#L103) | propext, Classical.choice, Quot.sound
[DecisionSignal.unboundedAlphabet](proof/DecisionSignal.lean#L110) | propext, Classical.choice, Quot.sound
[DecisionSignal.unseen](proof/DecisionSignal.lean#L115) | propext, Classical.choice, Quot.sound

### RetryBoundary (5)

Statement | Axioms
---|---
[RetryBoundary.blocked](proof/RetryBoundary.lean#L15) | —
[RetryBoundary.law](proof/RetryBoundary.lean#L20) | propext, Classical.choice, Quot.sound
[RetryBoundary.split](proof/RetryBoundary.lean#L37) | propext, Classical.choice, Quot.sound
[RetryBoundary.impossible](proof/RetryBoundary.lean#L50) | propext, Classical.choice, Quot.sound
[RetryBoundary.differs](proof/RetryBoundary.lean#L54) | propext, Classical.choice, Quot.sound

### SandboxBridge (10)

Statement | Axioms
---|---
[SandboxBridge.transfer](proof/SandboxBridge.lean#L11) | propext, Classical.choice, Quot.sound
[SandboxBridge.useful](proof/SandboxBridge.lean#L29) | propext, Classical.choice, Quot.sound
[SandboxBridge.count](proof/SandboxBridge.lean#L44) | propext, Classical.choice, Quot.sound
[SandboxBridge.hiddenWriter](proof/SandboxBridge.lean#L57) | —
[SandboxBridge.timeoutSafe](proof/SandboxBridge.lean#L70) | propext
[SandboxBridge.timeoutUseful](proof/SandboxBridge.lean#L77) | propext
[SandboxBridge.timeoutBreaks](proof/SandboxBridge.lean#L81) | propext
[SandboxBridge.oneMore](proof/SandboxBridge.lean#L86) | propext, Classical.choice, Quot.sound
[SandboxBridge.waitForEvidence](proof/SandboxBridge.lean#L94) | propext
[SandboxBridge.noUniformService](proof/SandboxBridge.lean#L101) | propext, Quot.sound

### GrowingHistory (7)

Statement | Axioms
---|---
[GrowingHistory.sizeSeen](proof/GrowingHistory.lean#L20) | propext, Quot.sound
[GrowingHistory.sameQuery](proof/GrowingHistory.lean#L34) | propext, Quot.sound
[GrowingHistory.ends](proof/GrowingHistory.lean#L44) | propext, Classical.choice, Quot.sound
[GrowingHistory.neverFixed](proof/GrowingHistory.lean#L57) | propext, Classical.choice, Quot.sound
[GrowingHistory.price](proof/GrowingHistory.lean#L75) | propext, Classical.choice, Quot.sound
[GrowingHistory.noFiniteMemory](proof/GrowingHistory.lean#L88) | propext, Classical.choice, Quot.sound
[GrowingHistory.thinObservations](proof/GrowingHistory.lean#L96) | propext

### VirtualRail (13)

Statement | Axioms
---|---
[VirtualRail.reportsOld](proof/VirtualRail.lean#L49) | propext, Quot.sound
[VirtualRail.causal](proof/VirtualRail.lean#L53) | propext
[VirtualRail.dispatchLaw](proof/VirtualRail.lean#L58) | propext, Quot.sound
[VirtualRail.freshLaw](proof/VirtualRail.lean#L64) | propext, Quot.sound
[VirtualRail.representedHere](proof/VirtualRail.lean#L68) | propext, Quot.sound
[VirtualRail.atMostOnce](proof/VirtualRail.lean#L76) | propext, Classical.choice, Quot.sound
[VirtualRail.tally](proof/VirtualRail.lean#L80) | propext
[VirtualRail.service](proof/VirtualRail.lean#L86) | propext, Quot.sound
[VirtualRail.reference](proof/VirtualRail.lean#L93) | propext, Classical.choice, Quot.sound
[VirtualRail.checked](proof/VirtualRail.lean#L110) | propext, Classical.choice, Quot.sound
[VirtualRail.lastSlot](proof/VirtualRail.lean#L116) | propext, Classical.choice, Quot.sound
[VirtualRail.hardCut](proof/VirtualRail.lean#L122) | propext, Classical.choice, Quot.sound
[VirtualRail.hidden](proof/VirtualRail.lean#L130) | —

### TwinLab (6)

Statement | Axioms
---|---
[TwinLab.checkValid](proof/TwinLab.lean#L12) | propext
[TwinLab.carries](proof/TwinLab.lean#L14) | propext, Classical.choice, Quot.sound
[TwinLab.strict](proof/TwinLab.lean#L19) | propext
[TwinLab.noPanelOnly](proof/TwinLab.lean#L27) | —
[TwinLab.finiteTrap](proof/TwinLab.lean#L38) | propext, Quot.sound
[TwinLab.blind](proof/TwinLab.lean#L68) | —
