# Proof atlas · Robust Observer Design

[Paper](README.md) · [한국어](REPORT.ko.md) · [Reproduce](VERIFY.md) · [All explicit declarations](evidence/index.json) · [Axioms](evidence/axioms.log)

67 new and 240 inherited statements. The table lists theorem and lemma commands. “—” means no axiom dependency reported. C = Classical.choice, P = propext, Q = Quot.sound.

## New statements


### ReadGame.lean

| Statement | Axioms |
|---|---|
| [ReadGame.triangle](proof/ReadGame.lean#L15) | P Q |
| [ReadGame.across](proof/ReadGame.lean#L25) | P |
| [ReadGame.permutation](proof/ReadGame.lean#L31) | P Q |
| [ReadGame.lengthCap](proof/ReadGame.lean#L39) | P Q |
| [ReadGame.aligned](proof/ReadGame.lean#L44) | P Q |
| [ReadGame.noConfusion](proof/ReadGame.lean#L71) | P C Q |
| [ReadGame.necessity](proof/ReadGame.lean#L103) | P C Q |

### Policy.lean

| Statement | Axioms |
|---|---|
| [ReadGame.single](proof/Policy.lean#L22) | P C Q |
| [ReadGame.pick](proof/Policy.lean#L40) | P C Q |
| [ReadGame.answer](proof/Policy.lean#L71) | P Q |
| [ReadGame.hole](proof/Policy.lean#L94) | P Q |
| [ReadGame.finish](proof/Policy.lean#L109) | P C Q |
| [ReadGame.budgetIff](proof/Policy.lean#L126) | P C Q |

### Fork.lean

| Statement | Axioms |
|---|---|
| [ReadGame.lower](proof/Fork.lean#L12) | P C Q |
| [ReadGame.forkBound](proof/Fork.lean#L39) | P C Q |
| [ReadGame.sharp](proof/Fork.lean#L43) | P C Q |

### RingRead.lean

| Statement | Axioms |
|---|---|
| [Panel.injective](proof/RingRead.lean#L11) | P C Q |
| [Panel.noSlack](proof/RingRead.lean#L20) | P C Q |
| [Panel.ringFork](proof/RingRead.lean#L29) | P C Q |
| [Panel.frontier](proof/RingRead.lean#L53) | P C Q |

### Lift.lean

| Statement | Axioms |
|---|---|
| [Panel.size](proof/Lift.lean#L12) | P |
| [Panel.member](proof/Lift.lean#L17) | P |
| [Panel.separate](proof/Lift.lean#L32) | P |
| [Panel.cap](proof/Lift.lean#L43) | P Q |
| [Panel.double](proof/Lift.lean#L64) | P Q |
| [Panel.wide](proof/Lift.lean#L87) | P Q |
| [Panel.fourWitness](proof/Lift.lean#L97) | P Q |

### Array.lean

| Statement | Axioms |
|---|---|
| [Panel.contained](proof/Array.lean#L13) | P Q |
| [Panel.geometry](proof/Array.lean#L25) | P C Q |
| [Panel.rowWorks](proof/Array.lean#L44) | P C Q |
| [Panel.separation](proof/Array.lean#L78) | P C Q |

### Critical.lean

| Statement | Axioms |
|---|---|
| [Panel.columnLaw](proof/Critical.lean#L7) | P C Q |
| [Panel.identify](proof/Critical.lean#L47) | P Q |
| [Panel.tightColumn](proof/Critical.lean#L57) | P C Q |
| [Panel.indispensable](proof/Critical.lean#L72) | P C Q |
| [Panel.design](proof/Critical.lean#L85) | P C Q |

### Economy.lean

| Statement | Axioms |
|---|---|
| [Panel.forkSize](proof/Economy.lean#L8) | P Q |
| [Panel.insideLine](proof/Economy.lean#L28) | P C Q |
| [Panel.plain](proof/Economy.lean#L39) | P C Q |
| [Panel.nearPair](proof/Economy.lean#L57) | P C Q |
| [Panel.lineGap](proof/Economy.lean#L83) | P C Q |
| [Panel.finCap](proof/Economy.lean#L94) | P C Q |
| [Panel.economic](proof/Economy.lean#L113) | P C Q |

### Static.lean

| Statement | Axioms |
|---|---|
| [ReadGame.forget](proof/Static.lean#L15) | — |
| [ReadGame.readAll](proof/Static.lean#L23) | P C Q |
| [ReadGame.fixedIff](proof/Static.lean#L51) | P C Q |
| [ReadGame.availability](proof/Static.lean#L54) | P C Q |
| [ReadGame.restricted](proof/Static.lean#L62) | — |

### Residue.lean

| Statement | Axioms |
|---|---|
| [Panel.weightPerm](proof/Residue.lean#L11) | P Q |
| [Panel.modDiff](proof/Residue.lean#L24) | P Q |
| [Panel.diffMod](proof/Residue.lean#L32) | P Q |
| [Panel.pressure](proof/Residue.lean#L40) | P C Q |
| [Panel.matchClass](proof/Residue.lean#L62) | P C Q |
| [Panel.residueIff](proof/Residue.lean#L90) | P C Q |

### Ceiling.lean

| Statement | Axioms |
|---|---|
| [Panel.uniqueHeavy](proof/Ceiling.lean#L7) | P C Q |
| [Panel.bound](proof/Ceiling.lean#L25) | P Q |
| [Panel.assigned](proof/Ceiling.lean#L47) | P Q |
| [Panel.ceiling](proof/Ceiling.lean#L64) | P C Q |

### DesignLaw.lean

| Statement | Axioms |
|---|---|
| [Panel.joint](proof/DesignLaw.lean#L7) | P C Q |
| [Panel.fixedGap](proof/DesignLaw.lean#L14) | P C Q |
| [Panel.liftBasis](proof/DesignLaw.lean#L28) | P |
| [Panel.smallBasis](proof/DesignLaw.lean#L37) | P Q |
| [Panel.medium](proof/DesignLaw.lean#L50) | P Q |
| [Panel.example240](proof/DesignLaw.lean#L55) | P C Q |

### Limits.lean

| Statement | Axioms |
|---|---|
| [Limits.everyBit](proof/Limits.lean#L12) | P Q |
| [Limits.noConstant](proof/Limits.lean#L44) | P C Q |
| [Limits.plainIff](proof/Limits.lean#L72) | P C Q |

## Retained without modification


### RCCBoundary.lean

| Statement | Axioms |
|---|---|
| [RCC.noUniformGuarantee](proof/RCCBoundary.lean#L22) | — |
| [RCC.someTaskCannotBeGuaranteed](proof/RCCBoundary.lean#L38) | P C Q |
| [RCC.exactCriterion](proof/RCCBoundary.lean#L53) | P C Q |
| [RCC.partialAccessCanStillBeExact](proof/RCCBoundary.lean#L98) | — |
| [RCC.hiddenTargetCannotBeGuaranteed](proof/RCCBoundary.lean#L107) | — |

### Mind.lean

| Statement | Axioms |
|---|---|
| [AtlasMind.DLCA.row_balance](proof/Mind.lean#L15) | P Q |
| [AtlasMind.DLCA.threshold](proof/Mind.lean#L24) | P C Q |
| [AtlasMind.DLCA.critical](proof/Mind.lean#L54) | P Q |
| [AtlasMind.DLCA.supercritical](proof/Mind.lean#L63) | P Q |
| [AtlasMind.DLCA.common_factor](proof/Mind.lean#L72) | P Q |
| [AtlasMind.DLCA.row_bound](proof/Mind.lean#L101) | P Q |
| [AtlasMind.DLCA.iterate_bound](proof/Mind.lean#L112) | P Q |
| [AtlasMind.DLCA.transient](proof/Mind.lean#L127) | P C Q |
| [AtlasMind.DLCA.decaying_direction](proof/Mind.lean#L138) | P Q |
| [AtlasMind.ISEI.suffix_eq](proof/Mind.lean#L172) | — |
| [AtlasMind.ISEI.necessary](proof/Mind.lean#L180) | — |
| [AtlasMind.ISEI.reboot_iff](proof/Mind.lean#L189) | — |
| [AtlasMind.ISEI.reboot_local_iff](proof/Mind.lean#L200) | P |
| [AtlasMind.ISEI.additive_collision](proof/Mind.lean#L211) | — |
| [AtlasMind.ISEI.insufficient_present](proof/Mind.lean#L219) | — |
| [AtlasMind.ISEI.fixed_anchor_fails](proof/Mind.lean#L230) | — |
| [AtlasMind.Talek.unit_phase](proof/Mind.lean#L245) | — |
| [AtlasMind.Talek.envelope](proof/Mind.lean#L250) | P |
| [AtlasMind.Talek.fixed_count_decay](proof/Mind.lean#L259) | P |
| [AtlasMind.Talek.copies_sum](proof/Mind.lean#L267) | P |
| [AtlasMind.Talek.union_sum](proof/Mind.lean#L275) | P |
| [AtlasMind.Talek.same_count](proof/Mind.lean#L284) | P Q |
| [AtlasMind.Talek.synchronized_mass](proof/Mind.lean#L288) | P |
| [AtlasMind.Talek.unbounded](proof/Mind.lean#L293) | P Q |
| [AtlasMind.Talek.cancellation](proof/Mind.lean#L299) | P |
| [AtlasMind.Talek.arbitrary_divergence](proof/Mind.lean#L306) | P Q |

### Cosmos.lean

| Statement | Axioms |
|---|---|
| [AtlasCosmos.retains_trans](proof/Cosmos.lean#L13) | — |
| [AtlasCosmos.joint_retains](proof/Cosmos.lean#L19) | — |
| [AtlasCosmos.least_joint](proof/Cosmos.lean#L23) | — |
| [AtlasCosmos.same_view](proof/Cosmos.lean#L31) | — |
| [AtlasCosmos.hypothesis_criterion](proof/Cosmos.lean#L38) | P C Q |
| [AtlasCosmos.coexists_not_fused](proof/Cosmos.lean#L60) | — |
| [AtlasCosmos.joint_blind_spot](proof/Cosmos.lean#L72) | — |
| [AtlasCosmos.richer_frame_not_minimal](proof/Cosmos.lean#L77) | — |
| [AtlasCosmos.agreement_readable](proof/Cosmos.lean#L85) | — |
| [AtlasCosmos.no_binary_joint](proof/Cosmos.lean#L89) | P |
| [AtlasCosmos.two_updates_iff](proof/Cosmos.lean#L115) | — |
| [AtlasCosmos.compatibility_forces_separation](proof/Cosmos.lean#L127) | — |
| [AtlasCosmos.full_reset_freezes_samples](proof/Cosmos.lean#L143) | — |
| [AtlasCosmos.no_two_cycle_under_erasure](proof/Cosmos.lean#L150) | — |
| [AtlasCosmos.driven_after_full_reset](proof/Cosmos.lean#L162) | — |
| [AtlasCosmos.open_closed_mismatch](proof/Cosmos.lean#L184) | — |
| [AtlasCosmos.no_automatic_reignition](proof/Cosmos.lean#L187) | — |
| [AtlasCosmos.reignition_without_sample_motion](proof/Cosmos.lean#L191) | — |
| [AtlasCosmos.purpose_not_necessarily_minimal](proof/Cosmos.lean#L198) | — |
| [AtlasCosmos.gap_balance](proof/Cosmos.lean#L227) | P Q |
| [AtlasCosmos.row_balance](proof/Cosmos.lean#L239) | P Q |
| [AtlasCosmos.spread_balance](proof/Cosmos.lean#L248) | P Q |
| [AtlasCosmos.gap_zero_iff](proof/Cosmos.lean#L257) | P C Q |
| [AtlasCosmos.row_zero_iff](proof/Cosmos.lean#L261) | P C Q |
| [AtlasCosmos.spread_zero_iff](proof/Cosmos.lean#L267) | P C Q |
| [AtlasCosmos.quadratic_floor](proof/Cosmos.lean#L284) | P C Q |
| [AtlasCosmos.complexity_order](proof/Cosmos.lean#L290) | P C Q |
| [AtlasCosmos.equal_totals_distinct_complexity](proof/Cosmos.lean#L299) | — |
| [AtlasCosmos.pair_cancel](proof/Cosmos.lean#L313) | P Q |
| [AtlasCosmos.pair_growth](proof/Cosmos.lean#L321) | P Q |
| [AtlasCosmos.growth_without_amplification](proof/Cosmos.lean#L329) | P Q |

### HorizonR.lean

| Statement | Axioms |
|---|---|
| [Nine.RCC.cutoffIff](proof/HorizonR.lean#L13) | P C Q |
| [Nine.RCC.recurringIff](proof/HorizonR.lean#L34) | P C Q |
| [Nine.RCC.finiteMax](proof/HorizonR.lean#L58) | P Q |
| [Nine.RCC.countable](proof/HorizonR.lean#L69) | P C Q |
| [Nine.RCC.pairwise](proof/HorizonR.lean#L94) | P C Q |
| [Nine.RCC.actual](proof/HorizonR.lean#L110) | P Q |
| [Nine.RCC.everyTick](proof/HorizonR.lean#L123) | P Q |
| [Nine.RCC.splitBoundary](proof/HorizonR.lean#L130) | P C Q |

### Rhythm.lean

| Statement | Axioms |
|---|---|
| [Nine.ISEI.block](proof/Rhythm.lean#L7) | P Q |
| [Nine.ISEI.periodic](proof/Rhythm.lean#L20) | P |
| [Nine.ISEI.fill](proof/Rhythm.lean#L24) | P Q |
| [Nine.ISEI.shrink](proof/Rhythm.lean#L44) | P Q |
| [Nine.ISEI.fineWilf](proof/Rhythm.lean#L68) | P Q |
| [Nine.ISEI.reconstruct](proof/Rhythm.lean#L90) | P Q |
| [Nine.ISEI.repeatRhythm](proof/Rhythm.lean#L99) | P |
| [Nine.ISEI.short](proof/Rhythm.lean#L102) | P Q |
| [Nine.ISEI.sameIdle](proof/Rhythm.lean#L112) | — |
| [Nine.ISEI.challenge](proof/Rhythm.lean#L124) | — |

### Separation.lean

| Statement | Axioms |
|---|---|
| [Nine.Sep.translate](proof/Separation.lean#L6) | — |
| [Nine.Sep.cycles](proof/Separation.lean#L11) | P |
| [Nine.Sep.modulo](proof/Separation.lean#L17) | P |
| [Nine.Sep.shiftedNe](proof/Separation.lean#L23) | P Q |
| [Nine.Sep.sym](proof/Separation.lean#L43) | P |
| [Nine.Sep.join](proof/Separation.lean#L48) | P |
| [Nine.Sep.mono](proof/Separation.lean#L56) | P |
| [Nine.Sep.charge](proof/Separation.lean#L62) | P |
| [Nine.Sep.clean](proof/Separation.lean#L65) | P Q |
| [Nine.Sep.double](proof/Separation.lean#L73) | P Q |
| [Nine.Sep.triple](proof/Separation.lean#L86) | P C Q |
| [Nine.Sep.rotate](proof/Separation.lean#L99) | P C Q |
| [Nine.Sep.pairBlocks](proof/Separation.lean#L133) | P C Q |

### ThreeBlocks.lean

| Statement | Axioms |
|---|---|
| [Nine.Sep.threeResidues](proof/ThreeBlocks.lean#L6) | P C Q |
| [Nine.Sep.tripleBlocks](proof/ThreeBlocks.lean#L24) | P C Q |
| [Nine.Sep.kBlocks](proof/ThreeBlocks.lean#L77) | P C Q |
| [Nine.Sep.separate](proof/ThreeBlocks.lean#L92) | P C Q |

### RepairCode.lean

| Statement | Axioms |
|---|---|
| [Nine.Sep.budget](proof/RepairCode.lean#L14) | P Q |
| [Nine.Sep.patch](proof/RepairCode.lean#L27) | P Q |
| [Nine.Sep.overlapIff](proof/RepairCode.lean#L45) | P Q |
| [Nine.Sep.periodicPulse](proof/RepairCode.lean#L87) | P |
| [Nine.Sep.periodicFlat](proof/RepairCode.lean#L90) | — |
| [Nine.Sep.before](proof/RepairCode.lean#L92) | P Q |
| [Nine.Sep.countPulse](proof/RepairCode.lean#L99) | P Q |
| [Nine.Sep.noisyLength](proof/RepairCode.lean#L119) | P C Q |

### AtlasBridge.lean

| Statement | Axioms |
|---|---|
| [Nine.Bridge.shortBound](proof/AtlasBridge.lean#L7) | P Q |
| [Nine.Bridge.edgeAgreement](proof/AtlasBridge.lean#L17) | P C Q |
| [Nine.Bridge.prefixZero](proof/AtlasBridge.lean#L43) | P Q |
| [Nine.Bridge.cleanLength](proof/AtlasBridge.lean#L50) | P C Q |
| [Nine.Bridge.locality](proof/AtlasBridge.lean#L84) | P Q |
| [Nine.Bridge.decoderIff](proof/AtlasBridge.lean#L96) | P C Q |
| [Nine.Bridge.exactWindow](proof/AtlasBridge.lean#L112) | P C Q |
| [Nine.Bridge.noUniform](proof/AtlasBridge.lean#L123) | P Q |

### Renewal.lean

| Statement | Axioms |
|---|---|
| [Nine.TDR.least](proof/Renewal.lean#L6) | P C Q |
| [Nine.TDR.optimize](proof/Renewal.lean#L19) | P C Q |
| [Nine.TDR.shift](proof/Renewal.lean#L34) | — |
| [Nine.TDR.add](proof/Renewal.lean#L40) | — |
| [Nine.TDR.countdown](proof/Renewal.lean#L46) | P C Q |
| [Nine.TDR.recurrenceIff](proof/Renewal.lean#L60) | P C Q |
| [Nine.TDR.positive](proof/Renewal.lean#L88) | P C Q |
| [Nine.TDR.wait](proof/Renewal.lean#L95) | P Q |
| [Nine.TDR.firstReturn](proof/Renewal.lean#L103) | P Q |
| [Nine.TDR.notUniform](proof/Renewal.lean#L115) | P Q |

### Circulation.lean

| Statement | Axioms |
|---|---|
| [Arrow.symmetric](proof/Circulation.lean#L25) | P |
| [Arrow.neighbors](proof/Circulation.lean#L28) | P C Q |
| [Arrow.inv](proof/Circulation.lean#L31) | P Q |
| [Arrow.different](proof/Circulation.lean#L41) | P C Q |
| [Arrow.stepMod](proof/Circulation.lean#L45) | P Q |
| [Arrow.successor](proof/Circulation.lean#L51) | P Q |
| [Arrow.advance](proof/Circulation.lean#L58) | P C Q |
| [Arrow.ordered](proof/Circulation.lean#L93) | P Q |
| [Arrow.moves](proof/Circulation.lean#L108) | P C Q |
| [Arrow.orbit](proof/Circulation.lean#L128) | P C Q |
| [Arrow.repeats](proof/Circulation.lean#L139) | P C Q |

### Birth.lean

| Statement | Axioms |
|---|---|
| [Arrow.nearby](proof/Birth.lean#L13) | P C Q |
| [Arrow.frontAdvance](proof/Birth.lean#L20) | P C Q |
| [Arrow.lone](proof/Birth.lean#L45) | P C Q |
| [Arrow.fade](proof/Birth.lean#L58) | P C Q |
| [Arrow.noTrigger](proof/Birth.lean#L64) | P C Q |
| [Arrow.seed](proof/Birth.lean#L80) | P C Q |
| [Arrow.combined](proof/Birth.lean#L96) | P C Q |
| [Arrow.visits](proof/Birth.lean#L100) | P C Q |
| [Arrow.interactionIff](proof/Birth.lean#L114) | P C Q |

### Sight.lean

| Statement | Axioms |
|---|---|
| [Arrow.hot](proof/Sight.lean#L12) | P |
| [Arrow.actual](proof/Sight.lean#L17) | P C Q |
| [Arrow.atOrigin](proof/Sight.lean#L24) | P |
| [Arrow.traces](proof/Sight.lean#L34) | P C Q |
| [Arrow.blindSpot](proof/Sight.lean#L49) | P C Q |
| [Arrow.noOne](proof/Sight.lean#L59) | P C Q |
| [Arrow.uniquePhase](proof/Sight.lean#L67) | P Q |
| [Arrow.oneFire](proof/Sight.lean#L86) | P C Q |

### Tape.lean

| Statement | Axioms |
|---|---|
| [Arrow.even](proof/Tape.lean#L10) | P |
| [Arrow.odd](proof/Tape.lean#L12) | P Q |
| [Arrow.decompose](proof/Tape.lean#L16) | P Q |
| [Arrow.prefixCost](proof/Tape.lean#L29) | P C Q |
| [Arrow.window](proof/Tape.lean#L48) | P C Q |
| [Arrow.correctIff](proof/Tape.lean#L76) | P C Q |

### Spacing.lean

| Statement | Axioms |
|---|---|
| [Arrow.arith](proof/Spacing.lean#L23) | P C Q |
| [Arrow.joint](proof/Spacing.lean#L29) | P C Q |
| [Arrow.stepCases](proof/Spacing.lean#L37) | P Q |
| [Arrow.wrap](proof/Spacing.lean#L46) | P Q |
| [Arrow.hidden](proof/Spacing.lean#L56) | P Q |
| [Arrow.lower](proof/Spacing.lean#L75) | P Q |
| [Arrow.align](proof/Spacing.lean#L103) | P Q |
| [Arrow.tight](proof/Spacing.lean#L141) | P C Q |

### Deadline.lean

| Statement | Axioms |
|---|---|
| [Arrow.pairwise](proof/Deadline.lean#L16) | P C Q |
| [Arrow.threshold](proof/Deadline.lean#L35) | P C Q |
| [Arrow.deadlineIff](proof/Deadline.lean#L52) | P C Q |
| [Arrow.synced](proof/Deadline.lean#L69) | P C Q |
| [Arrow.errors](proof/Deadline.lean#L75) | P Q |
| [Arrow.oddErrors](proof/Deadline.lean#L80) | P Q |
| [Arrow.sensorBridge](proof/Deadline.lean#L89) | P C Q |
| [Arrow.dynamicsIff](proof/Deadline.lean#L110) | P C Q |

### Calibration.lean

| Statement | Axioms |
|---|---|
| [Arrow.splitBand](proof/Calibration.lean#L14) | P Q |
| [Arrow.leastCut](proof/Calibration.lean#L20) | P C Q |
| [Arrow.goodBill](proof/Calibration.lean#L38) | P C Q |
| [Arrow.collision](proof/Calibration.lean#L53) | P C Q |
| [Arrow.blindBand](proof/Calibration.lean#L73) | P C Q |
| [Arrow.robustIff](proof/Calibration.lean#L83) | P C Q |
| [Arrow.transfer](proof/Calibration.lean#L90) | P C Q |

### Design.lean

| Statement | Axioms |
|---|---|
| [Arrow.enoughRoom](proof/Design.lean#L9) | P C Q |
| [Arrow.feasible](proof/Design.lean#L16) | P C Q |
| [Arrow.maximum](proof/Design.lean#L20) | P Q |
| [Arrow.fastest](proof/Design.lean#L26) | P C Q |
| [Arrow.third](proof/Design.lean#L37) | P C Q |
| [Arrow.quarter](proof/Design.lean#L52) | P C Q |
| [Arrow.reversal](proof/Design.lean#L71) | P C Q |

### Trains.lean

| Statement | Axioms |
|---|---|
| [Arrow.Trains.fires](proof/Trains.lean#L14) | — |
| [Arrow.Trains.advance](proof/Trains.lean#L21) | P Q |
| [Arrow.Trains.nextTime](proof/Trains.lean#L44) | P Q |
| [Arrow.Trains.prevTime](proof/Trains.lean#L50) | P Q |
| [Arrow.Trains.localRule](proof/Trains.lean#L56) | P C Q |
| [Arrow.Trains.propagates](proof/Trains.lean#L79) | P C Q |
| [Arrow.Trains.tap](proof/Trains.lean#L89) | P C Q |
| [Arrow.Trains.shifted](proof/Trains.lean#L97) | P Q |

### Coalition.lean

| Statement | Axioms |
|---|---|
| [Arrow.Trains.primitive](proof/Coalition.lean#L8) | P C Q |
| [Arrow.Trains.scale](proof/Coalition.lean#L37) | P |
| [Arrow.Trains.regularPeriod](proof/Coalition.lean#L44) | P |
| [Arrow.Trains.legalRegular](proof/Coalition.lean#L47) | P Q |
| [Arrow.Trains.projection](proof/Coalition.lean#L74) | P C Q |
| [Arrow.Trains.sound](proof/Coalition.lean#L89) | P C Q |
| [Arrow.Trains.everlasting](proof/Coalition.lean#L111) | P C Q |
| [Arrow.Trains.coalitionIff](proof/Coalition.lean#L128) | P C Q |

### Higher.lean

| Statement | Axioms |
|---|---|
| [Arrow.Higher.located](proof/Higher.lean#L19) | — |
| [Arrow.Higher.allWork](proof/Higher.lean#L24) | P C Q |
| [Arrow.Higher.anyOmission](proof/Higher.lean#L33) | P C Q |
| [Arrow.Higher.irreducible](proof/Higher.lean#L50) | P C Q |
| [Arrow.Higher.distinct](proof/Higher.lean#L67) | P C Q |
| [Arrow.Higher.threeWay](proof/Higher.lean#L143) | P C Q |

### Orders.lean

| Statement | Axioms |
|---|---|
| [Arrow.Higher.enclosed](proof/Orders.lean#L9) | P Q |
| [Arrow.Higher.force](proof/Orders.lean#L23) | P Q |
| [Arrow.Higher.erase](proof/Orders.lean#L51) | P |
| [Arrow.Higher.arbitraryOrder](proof/Orders.lean#L88) | P C Q |

### Distrust.lean

| Statement | Axioms |
|---|---|
| [Arrow.Trains.hidden](proof/Distrust.lean#L16) | P C Q |
| [Arrow.Trains.maskLaw](proof/Distrust.lean#L27) | P C Q |
| [Arrow.Trains.resonant](proof/Distrust.lean#L60) | P C Q |
| [Arrow.Trains.priceOfSpeed](proof/Distrust.lean#L73) | P C Q |
| [Arrow.Trains.adjacent](proof/Distrust.lean#L80) | P C Q |

### Adaptive.lean

| Statement | Axioms |
|---|---|
| [Arrow.Trains.determines](proof/Adaptive.lean#L8) | P C Q |
| [Arrow.Trains.discriminator](proof/Adaptive.lean#L26) | P C Q |
| [Arrow.Trains.adaptiveIff](proof/Adaptive.lean#L55) | P C Q |
| [Arrow.Trains.oneReadFails](proof/Adaptive.lean#L73) | P C Q |
| [Arrow.Trains.unboundedGap](proof/Adaptive.lean#L89) | P C Q |
| [Arrow.Trains.online](proof/Adaptive.lean#L102) | P C Q |

### Reset.lean

| Statement | Axioms |
|---|---|
| [Arrow.Trains.possibleRotation](proof/Reset.lean#L16) | P Q |
| [Arrow.Trains.center](proof/Reset.lean#L22) | P C Q |
| [Arrow.Trains.resetTrap](proof/Reset.lean#L41) | P C Q |
| [Arrow.Trains.noSerial](proof/Reset.lean#L48) | P C Q |
| [Arrow.Trains.concurrent](proof/Reset.lean#L57) | P C Q |

### Drift.lean

| Statement | Axioms |
|---|---|
| [Arrow.Drift.decision](proof/Drift.lean#L33) | P C Q |
| [Arrow.Drift.one](proof/Drift.lean#L48) | — |
| [Arrow.Drift.two](proof/Drift.lean#L53) | P C Q |
| [Arrow.Drift.badRegime](proof/Drift.lean#L65) | P C Q |
| [Arrow.Drift.requiresPair](proof/Drift.lean#L84) | P C Q |
| [Arrow.Drift.three](proof/Drift.lean#L92) | P C Q |
| [Arrow.Drift.trichotomy](proof/Drift.lean#L105) | P C Q |

### Thousand.lean

| Statement | Axioms |
|---|---|
| [Arrow.Drift.boundedEdge](proof/Thousand.lean#L21) | — |
| [Arrow.Drift.pairs](proof/Thousand.lean#L29) | — |
| [Arrow.Drift.needThree](proof/Thousand.lean#L31) | P C Q |
| [Arrow.Drift.cleanTwo](proof/Thousand.lean#L43) | P C Q |

