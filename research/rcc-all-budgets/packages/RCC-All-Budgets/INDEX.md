# RCC all-budget proof atlas

[Paper](README.md) · [한국어](REPORT.ko.md) · [Reproduce](VERIFY.md) · [All explicit declarations](evidence/index.json) · [Axioms](evidence/axioms.log)

86 additions and 430 inherited statements. The table lists theorem and lemma commands. “—” means no axiom dependency reported. C = Classical.choice, P = propext, Q = Quot.sound.

## New statements


### Rivals.lean

| Statement | Axioms |
|---|---|
| [Depth.singletons](proof/Rivals.lean#L23) | P C Q |
| [Depth.supports](proof/Rivals.lean#L35) | P C Q |
| [Depth.updateTotal](proof/Rivals.lean#L53) | P Q |
| [Depth.constant](proof/Rivals.lean#L67) | P Q |
| [Depth.survives](proof/Rivals.lean#L75) | P C Q |
| [Depth.zeroCharge](proof/Rivals.lean#L90) | P Q |
| [Depth.hitCharge](proof/Rivals.lean#L94) | P Q |
| [Depth.fullCharge](proof/Rivals.lean#L110) | P Q |
| [Depth.soloCharge](proof/Rivals.lean#L115) | P C Q |

### TailLower.lean

| Statement | Axioms |
|---|---|
| [Depth.sustain](proof/TailLower.lean#L9) | P Q |
| [Depth.stalled](proof/TailLower.lean#L15) | P C Q |
| [Depth.necessary](proof/TailLower.lean#L69) | P C Q |

### Bank.lean

| Statement | Axioms |
|---|---|
| [Depth.toll](proof/Bank.lean#L9) | P C Q |
| [Depth.bankInit](proof/Bank.lean#L55) | P C Q |
| [Depth.bankStep](proof/Bank.lean#L63) | P C Q |
| [Depth.bankHole](proof/Bank.lean#L78) | P C Q |
| [Depth.crowd](proof/Bank.lean#L91) | P C Q |

### Rectangle.lean

| Statement | Axioms |
|---|---|
| [Depth.balance](proof/Rectangle.lean#L27) | P C Q |
| [Depth.spendSlot](proof/Rectangle.lean#L50) | P C Q |
| [Depth.plusSlot](proof/Rectangle.lean#L81) | P C Q |
| [Depth.usable](proof/Rectangle.lean#L100) | P C Q |

### BoundaryLower.lean

| Statement | Axioms |
|---|---|
| [Depth.jamLoses](proof/BoundaryLower.lean#L7) | P C Q |
| [Depth.noJam](proof/BoundaryLower.lean#L48) | P C Q |
| [Depth.cross](proof/BoundaryLower.lean#L54) | P C Q |

### BoundaryUpper.lean

| Statement | Axioms |
|---|---|
| [Depth.shieldStart](proof/BoundaryUpper.lean#L15) | P C Q |
| [Depth.shieldHole](proof/BoundaryUpper.lean#L25) | P C Q |
| [Depth.pattern](proof/BoundaryUpper.lean#L34) | P C Q |
| [Depth.shieldStep](proof/BoundaryUpper.lean#L67) | P C Q |

### AllDepth.lean

| Statement | Axioms |
|---|---|
| [Depth.flipEdge](proof/AllDepth.lean#L8) | P Q |
| [Depth.representative](proof/AllDepth.lean#L14) | P C Q |
| [Depth.singleCut](proof/AllDepth.lean#L45) | P C Q |
| [Depth.cutAll](proof/AllDepth.lean#L62) | P C Q |
| [Depth.select](proof/AllDepth.lean#L81) | P C Q |
| [Depth.run](proof/AllDepth.lean#L105) | P C Q |
| [Depth.allSlack](proof/AllDepth.lean#L129) | P C Q |
| [Depth.allBudgets](proof/AllDepth.lean#L139) | P C Q |

### Price.lean

| Statement | Axioms |
|---|---|
| [Depth.feeIff](proof/Price.lean#L11) | P C Q |
| [Depth.feeCap](proof/Price.lean#L17) | P C Q |
| [Depth.priceForm](proof/Price.lean#L31) | P C Q |
| [Depth.top](proof/Price.lean#L60) | P C Q |
| [Depth.increase](proof/Price.lean#L64) | P C Q |
| [Depth.existsFee](proof/Price.lean#L73) | P C Q |
| [Depth.optimum](proof/Price.lean#L79) | P C Q |
| [Depth.globalLaw](proof/Price.lean#L90) | P C Q |
| [Depth.inverse](proof/Price.lean#L96) | P C Q |

### Histogram.lean

| Statement | Axioms |
|---|---|
| [Depth.monoCount](proof/Histogram.lean#L8) | P C Q |
| [Depth.paid](proof/Histogram.lean#L21) | P C Q |
| [Depth.noShared](proof/Histogram.lean#L38) | P C Q |
| [Depth.countMatches](proof/Histogram.lean#L54) | P C Q |
| [Depth.hist](proof/Histogram.lean#L67) | P C Q |

### MatchingDepth.lean

| Statement | Axioms |
|---|---|
| [Depth.matchLaw](proof/MatchingDepth.lean#L13) | P C Q |
| [Depth.compressed](proof/MatchingDepth.lean#L44) | P C Q |
| [Depth.oldOpening](proof/MatchingDepth.lean#L58) | P C Q |
| [Depth.oldTriples](proof/MatchingDepth.lean#L65) | P C Q |

### ResiduePrice.lean

| Statement | Axioms |
|---|---|
| [Depth.simple](proof/ResiduePrice.lean#L12) | P C Q |
| [Depth.shrink](proof/ResiduePrice.lean#L43) | P C Q |
| [Depth.extension](proof/ResiduePrice.lean#L57) | P C Q |
| [RingPrice.exactSpread](proof/ResiduePrice.lean#L87) | P C Q |
| [RingPrice.law](proof/ResiduePrice.lean#L129) | P C Q |

### Rounds.lean

| Statement | Axioms |
|---|---|
| [Rounds.stage](proof/Rounds.lean#L14) | P C Q |
| [Rounds.honest](proof/Rounds.lean#L24) | P |
| [Rounds.scheduleIff](proof/Rounds.lean#L62) | P C Q |
| [Rounds.contractIff](proof/Rounds.lean#L88) | P |
| [Rounds.invariant](proof/Rounds.lean#L103) | P |
| [Rounds.exactGate](proof/Rounds.lean#L115) | P C Q |

### Version.lean

| Statement | Axioms |
|---|---|
| [Rounds.known](proof/Version.lean#L14) | P C Q |
| [Rounds.unsignaled](proof/Version.lean#L51) | P C Q |
| [Rounds.viable](proof/Version.lean#L69) | P C Q |
| [Rounds.bypassBoundary](proof/Version.lean#L81) | — |
| [Rounds.vetoIff](proof/Version.lean#L90) | P C Q |

### PriceThree.lean

| Statement | Axioms |
|---|---|
| [RingPrice.twoCount](proof/PriceThree.lean#L7) | P C Q |
| [RingPrice.firstCount](proof/PriceThree.lean#L21) | P C Q |
| [RingPrice.tri](proof/PriceThree.lean#L35) | P C Q |
| [RingPrice.concrete](proof/PriceThree.lean#L71) | P C Q |
| [RingPrice.basis27](proof/PriceThree.lean#L94) | P Q |
| [RingPrice.exactTwelve](proof/PriceThree.lean#L103) | P C Q |
| [RingPrice.milestones](proof/PriceThree.lean#L130) | P C Q |

### LimitsAll.lean

| Statement | Axioms |
|---|---|
| [Depth.universalLower](proof/LimitsAll.lean#L8) | P C Q |
| [Depth.constantLabel](proof/LimitsAll.lean#L19) | P C Q |
| [Depth.interval](proof/LimitsAll.lean#L27) | P C Q |
| [Depth.allTables](proof/LimitsAll.lean#L43) | P C Q |
| [Depth.wideFailure](proof/LimitsAll.lean#L57) | P C Q |

### Statistics.lean

| Statement | Axioms |
|---|---|
| [Depth.splitCounts](proof/Statistics.lean#L11) | P C Q |
| [Depth.statistic](proof/Statistics.lean#L47) | P C Q |
| [Depth.positive](proof/Statistics.lean#L56) | P C Q |
| [Depth.policy](proof/Statistics.lean#L74) | P C Q |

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

### NoCopies.lean

| Statement | Axioms |
|---|---|
| [Panel.privatePair](proof/NoCopies.lean#L15) | P C Q |
| [Panel.minimumWithoutCopies](proof/NoCopies.lean#L48) | P C Q |

### NoRepeat.lean

| Statement | Axioms |
|---|---|
| [Panel.Small.signal](proof/NoRepeat.lean#L14) | P C Q |
| [Panel.Small.paired](proof/NoRepeat.lean#L25) | P C Q |
| [Panel.Small.bridge](proof/NoRepeat.lean#L37) | P Q |
| [Panel.Small.common](proof/NoRepeat.lean#L48) | P C Q |
| [Panel.Small.constant](proof/NoRepeat.lean#L53) | P C Q |
| [Panel.Small.blocked](proof/NoRepeat.lean#L70) | P C Q |
| [Panel.Small.six](proof/NoRepeat.lean#L94) | P C Q |

### Gate.lean

| Statement | Axioms |
|---|---|
| [Inverse.shift](proof/Gate.lean#L17) | P Q |
| [Inverse.discard](proof/Gate.lean#L25) | P Q |
| [Inverse.spend](proof/Gate.lean#L32) | P Q |
| [Inverse.spent](proof/Gate.lean#L44) | P C Q |
| [Inverse.splitSite](proof/Gate.lean#L51) | P C Q |
| [Inverse.anySite](proof/Gate.lean#L60) | P C Q |
| [Inverse.mono](proof/Gate.lean#L70) | P C Q |
| [Inverse.mandatory](proof/Gate.lean#L88) | P C Q |

### Three.lean

| Statement | Axioms |
|---|---|
| [Inverse.relax](proof/Three.lean#L19) | P Q |
| [Inverse.threeStep](proof/Three.lean#L46) | P Q |
| [Inverse.threeErase](proof/Three.lean#L62) | P Q |
| [Inverse.threePolicy](proof/Three.lean#L67) | P C Q |
| [Inverse.threeWin](proof/Three.lean#L88) | P C Q |
| [Inverse.tripleLaw](proof/Three.lean#L103) | P C Q |

### CoverPair.lean

| Statement | Axioms |
|---|---|
| [Inverse.erasedLower](proof/CoverPair.lean#L15) | P C Q |
| [Inverse.necessaryEscape](proof/CoverPair.lean#L46) | P C Q |
| [Inverse.unpack](proof/CoverPair.lean#L56) | P Q |
| [Inverse.otherLabel](proof/CoverPair.lean#L66) | P |
| [Inverse.sumIdentity](proof/CoverPair.lean#L72) | P Q |

### Moment.lean

| Statement | Axioms |
|---|---|
| [Inverse.beginAt](proof/Moment.lean#L17) | P Q |
| [Inverse.twoLoss](proof/Moment.lean#L26) | P Q |
| [Inverse.moreLoss](proof/Moment.lean#L30) | P Q |
| [Inverse.dropOne](proof/Moment.lean#L37) | P Q |
| [Inverse.addOne](proof/Moment.lean#L47) | P Q |

### OneLess.lean

| Statement | Axioms |
|---|---|
| [Inverse.reverseUrgent](proof/OneLess.lean#L8) | P Q |
| [Inverse.star](proof/OneLess.lean#L11) | P C Q |
| [Inverse.tension](proof/OneLess.lean#L28) | P C Q |
| [Inverse.leaves](proof/OneLess.lean#L36) | P C Q |
| [Inverse.select](proof/OneLess.lean#L48) | P C Q |
| [Inverse.attain](proof/OneLess.lean#L93) | P C Q |
| [Inverse.oneLess](proof/OneLess.lean#L108) | P C Q |
| [Inverse.spectrum](proof/OneLess.lean#L115) | P C Q |
| [Inverse.sharpIff](proof/OneLess.lean#L132) | P C Q |

### Exposure.lean

| Statement | Axioms |
|---|---|
| [Inverse.hit](proof/Exposure.lean#L11) | P C Q |
| [Inverse.fail](proof/Exposure.lean#L12) | P C Q |
| [Inverse.atMost](proof/Exposure.lean#L14) | P C Q |
| [Inverse.cut](proof/Exposure.lean#L20) | P C Q |
| [Inverse.obtainSite](proof/Exposure.lean#L24) | P C Q |
| [Inverse.many](proof/Exposure.lean#L45) | P C Q |
| [Inverse.findOther](proof/Exposure.lean#L67) | — |
| [Inverse.fullNecessary](proof/Exposure.lean#L73) | P C Q |
| [Inverse.localNecessary](proof/Exposure.lean#L83) | P C Q |

### Last.lean

| Statement | Axioms |
|---|---|
| [Inverse.harder](proof/Last.lean#L7) | — |
| [Inverse.meet](proof/Last.lean#L17) | P C Q |
| [Inverse.remDist](proof/Last.lean#L33) | P C Q |
| [Inverse.endGame](proof/Last.lean#L49) | P C Q |

### OneFault.lean

| Statement | Axioms |
|---|---|
| [Inverse.lastChoice](proof/OneFault.lean#L7) | P C Q |
| [Inverse.secondChoice](proof/OneFault.lean#L51) | P C Q |
| [Inverse.firstReply](proof/OneFault.lean#L71) | P C Q |
| [Inverse.firstChoice](proof/OneFault.lean#L111) | P C Q |
| [Inverse.threeReads](proof/OneFault.lean#L137) | P C Q |
| [Inverse.allOne](proof/OneFault.lean#L145) | P C Q |

### InverseTree.lean

| Statement | Axioms |
|---|---|
| [Blueprint.semantics](proof/InverseTree.lean#L43) | P C Q |
| [Blueprint.exactDemand](proof/InverseTree.lean#L92) | P C Q |
| [Blueprint.inverse](proof/InverseTree.lean#L142) | P C Q |

### Compile.lean

| Statement | Axioms |
|---|---|
| [Blueprint.prune](proof/Compile.lean#L11) | — |
| [Blueprint.dual](proof/Compile.lean#L26) | P C Q |
| [Blueprint.label](proof/Compile.lean#L56) | P C Q |
| [Blueprint.removal](proof/Compile.lean#L69) | P Q |
| [Blueprint.compile](proof/Compile.lean#L80) | P C Q |
| [Blueprint.recover](proof/Compile.lean#L105) | P C Q |
| [Blueprint.target](proof/Compile.lean#L117) | P C Q |

### TwoResidues.lean

| Statement | Axioms |
|---|---|
| [Geometry.singleClass](proof/TwoResidues.lean#L12) | P C Q |
| [Geometry.twoPhases](proof/TwoResidues.lean#L59) | P C Q |
| [Geometry.weightLE](proof/TwoResidues.lean#L80) | — |
| [Geometry.equalFace](proof/TwoResidues.lean#L86) | P C Q |
| [Geometry.equivalence](proof/TwoResidues.lean#L94) | P C Q |

### RingInverse.lean

| Statement | Axioms |
|---|---|
| [Geometry.realTask](proof/RingInverse.lean#L7) | P Q |
| [Geometry.notFull](proof/RingInverse.lean#L11) | P C Q |
| [Geometry.noOpening](proof/RingInverse.lean#L17) | P C Q |
| [Geometry.fastBand](proof/RingInverse.lean#L26) | P C Q |
| [Geometry.allDeadlines](proof/RingInverse.lean#L32) | P C Q |
| [Geometry.installIff](proof/RingInverse.lean#L43) | P C Q |

### Trade.lean

| Statement | Axioms |
|---|---|
| [Geometry.basis9](proof/Trade.lean#L7) | P Q |
| [Geometry.budgets3](proof/Trade.lean#L17) | P C Q |
| [Geometry.sizeFloor](proof/Trade.lean#L32) | P C Q |
| [Geometry.fastFloor](proof/Trade.lean#L39) | P C Q |
| [Geometry.mod3](proof/Trade.lean#L50) | P Q |
| [Geometry.fastNine](proof/Trade.lean#L60) | P Q |
| [Geometry.exchange](proof/Trade.lean#L71) | P C Q |

### Triad.lean

| Statement | Axioms |
|---|---|
| [Triangular.sameCondition](proof/Triad.lean#L11) | P Q |
| [Triangular.init](proof/Triad.lean#L52) | P Q |
| [Triangular.charges](proof/Triad.lean#L62) | P Q |
| [Triangular.carry](proof/Triad.lean#L73) | P Q |
| [Triangular.update](proof/Triad.lean#L84) | P Q |

### Star.lean

| Statement | Axioms |
|---|---|
| [Triangular.touch](proof/Star.lean#L7) | P C Q |
| [Triangular.forcedCosts](proof/Star.lean#L23) | P C Q |
| [Triangular.chooseBoth](proof/Star.lean#L31) | P C Q |
| [Triangular.selectSite](proof/Star.lean#L78) | P C Q |
| [Triangular.finish](proof/Star.lean#L106) | P C Q |

### ExactCost.lean

| Statement | Axioms |
|---|---|
| [Triangular.counter](proof/ExactCost.lean#L10) | P C Q |
| [Triangular.forced](proof/ExactCost.lean#L59) | P C Q |
| [Triangular.exactCost](proof/ExactCost.lean#L69) | P C Q |
| [Triangular.endpoint](proof/ExactCost.lean#L74) | P C Q |

### Distances.lean

| Statement | Axioms |
|---|---|
| [Triangular.threeDistances](proof/Distances.lean#L7) | P C Q |
| [Triangular.reduction](proof/Distances.lean#L35) | P C Q |
| [Triangular.deadlineIff](proof/Distances.lean#L47) | P C Q |
| [Triangular.synthesize](proof/Distances.lean#L53) | P C Q |

### Frontier.lean

| Statement | Axioms |
|---|---|
| [Inverse.cleanFirst](proof/Frontier.lean#L7) | P C Q |
| [Inverse.allClean](proof/Frontier.lean#L17) | P C Q |
| [Inverse.inverseOne](proof/Frontier.lean#L37) | P C Q |
| [Examples.mixed](proof/Frontier.lean#L63) | P Q |
| [Examples.weaker](proof/Frontier.lean#L72) | P Q |
| [Examples.passDistance](proof/Frontier.lean#L78) | — |
| [Examples.hardFive](proof/Frontier.lean#L83) | P C Q |
| [Examples.easyFour](proof/Frontier.lean#L92) | P C Q |

### Reduction.lean

| Statement | Axioms |
|---|---|
| [Reduction.agree](proof/Reduction.lean#L34) | P |
| [Reduction.start](proof/Reduction.lean#L45) | P |
| [Reduction.existsWord](proof/Reduction.lean#L55) | P Q |
| [Reduction.terminal](proof/Reduction.lean#L72) | P Q |
| [Reduction.update](proof/Reduction.lean#L82) | P C Q |
| [Reduction.emptyErase](proof/Reduction.lean#L120) | P Q |
| [Reduction.preservation](proof/Reduction.lean#L132) | P C Q |
| [Reduction.toDFEP](proof/Reduction.lean#L154) | P C Q |

