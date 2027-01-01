# Nine repairs · proof index

[Paper](README.md) · [한국어](REPORT.ko.md) · [349 declarations](evidence/index.json) · [New types](evidence/types.log) · [Axioms](evidence/axioms.log)

A dash denotes no reported axiom dependencies. Counts include proof helpers.

## Added · 124

### HorizonR.lean

Statement | Dependencies
---|---
[Nine.RCC.cutoffIff](proof/HorizonR.lean#L13) | propext, Classical.choice, Quot.sound
[Nine.RCC.recurringIff](proof/HorizonR.lean#L34) | propext, Classical.choice, Quot.sound
[Nine.RCC.finiteMax](proof/HorizonR.lean#L58) | propext, Quot.sound
[Nine.RCC.countable](proof/HorizonR.lean#L69) | propext, Classical.choice, Quot.sound
[Nine.RCC.pairwise](proof/HorizonR.lean#L94) | propext, Classical.choice, Quot.sound
[Nine.RCC.actual](proof/HorizonR.lean#L110) | propext, Quot.sound
[Nine.RCC.everyTick](proof/HorizonR.lean#L123) | propext, Quot.sound
[Nine.RCC.splitBoundary](proof/HorizonR.lean#L130) | propext, Classical.choice, Quot.sound

### WindowD.lean

Statement | Dependencies
---|---
[Nine.DLCA.within](proof/WindowD.lean#L21) | propext
[Nine.DLCA.robust](proof/WindowD.lean#L27) | propext, Classical.choice, Quot.sound
[Nine.DLCA.indistinguishable](proof/WindowD.lean#L63) | —
[Nine.DLCA.localOnly](proof/WindowD.lean#L68) | propext
[Nine.DLCA.outside](proof/WindowD.lean#L73) | propext, Quot.sound
[Nine.DLCA.transfer](proof/WindowD.lean#L91) | —

### Carrier.lean

Statement | Dependencies
---|---
[Nine.UCEQ.quadrature](proof/Carrier.lean#L10) | propext, Quot.sound
[Nine.UCEQ.recover](proof/Carrier.lean#L17) | propext, Quot.sound
[Nine.UCEQ.observed](proof/Carrier.lean#L24) | propext, Quot.sound
[Nine.UCEQ.geom](proof/Carrier.lean#L27) | propext, Quot.sound
[Nine.UCEQ.pos](proof/Carrier.lean#L45) | propext, Quot.sound
[Nine.UCEQ.power](proof/Carrier.lean#L51) | propext, Quot.sound
[Nine.UCEQ.sign](proof/Carrier.lean#L57) | propext, Classical.choice, Quot.sound
[Nine.UCEQ.twoNotEnough](proof/Carrier.lean#L71) | —
[Nine.UCEQ.silentPositive](proof/Carrier.lean#L74) | propext, Quot.sound
[Nine.UCEQ.neutralPlateau](proof/Carrier.lean#L82) | propext, Quot.sound

### Modulated.lean

Statement | Dependencies
---|---
[Nine.UCT.riseIff](proof/Modulated.lean#L14) | propext, Classical.choice, Quot.sound
[Nine.UCT.fallIff](proof/Modulated.lean#L28) | propext, Classical.choice, Quot.sound
[Nine.UCT.transition](proof/Modulated.lean#L44) | propext, Classical.choice, Quot.sound
[Nine.UCT.phaseLimit](proof/Modulated.lean#L56) | propext, Quot.sound
[Nine.UCT.phaseIII](proof/Modulated.lean#L69) | propext, Quot.sound
[Nine.UCT.positiveCollision](proof/Modulated.lean#L92) | propext, Quot.sound

### Frames.lean

Statement | Dependencies
---|---
[Nine.OUFT.oneValue](proof/Frames.lean#L18) | Classical.choice
[Nine.OUFT.allValues](proof/Frames.lean#L35) | Classical.choice, Quot.sound
[Nine.OUFT.unique](proof/Frames.lean#L42) | Quot.sound
[Nine.OUFT.triangle](proof/Frames.lean#L50) | —
[Nine.OUFT.twice](proof/Frames.lean#L63) | —
[Nine.OUFT.oneNotAll](proof/Frames.lean#L81) | Classical.choice, Quot.sound
[Nine.OUFT.noExtra](proof/Frames.lean#L91) | —

### Renewal.lean

Statement | Dependencies
---|---
[Nine.TDR.least](proof/Renewal.lean#L6) | propext, Classical.choice, Quot.sound
[Nine.TDR.optimize](proof/Renewal.lean#L19) | propext, Classical.choice, Quot.sound
[Nine.TDR.shift](proof/Renewal.lean#L34) | —
[Nine.TDR.add](proof/Renewal.lean#L40) | —
[Nine.TDR.countdown](proof/Renewal.lean#L46) | propext, Classical.choice, Quot.sound
[Nine.TDR.recurrenceIff](proof/Renewal.lean#L60) | propext, Classical.choice, Quot.sound
[Nine.TDR.positive](proof/Renewal.lean#L88) | propext, Classical.choice, Quot.sound
[Nine.TDR.wait](proof/Renewal.lean#L95) | propext, Quot.sound
[Nine.TDR.firstReturn](proof/Renewal.lean#L103) | propext, Quot.sound
[Nine.TDR.notUniform](proof/Renewal.lean#L115) | propext, Quot.sound

### Rhythm.lean

Statement | Dependencies
---|---
[Nine.ISEI.block](proof/Rhythm.lean#L7) | propext, Quot.sound
[Nine.ISEI.periodic](proof/Rhythm.lean#L20) | propext
[Nine.ISEI.fill](proof/Rhythm.lean#L24) | propext, Quot.sound
[Nine.ISEI.shrink](proof/Rhythm.lean#L44) | propext, Quot.sound
[Nine.ISEI.fineWilf](proof/Rhythm.lean#L68) | propext, Quot.sound
[Nine.ISEI.reconstruct](proof/Rhythm.lean#L90) | propext, Quot.sound
[Nine.ISEI.repeatRhythm](proof/Rhythm.lean#L99) | propext
[Nine.ISEI.short](proof/Rhythm.lean#L102) | propext, Quot.sound
[Nine.ISEI.sameIdle](proof/Rhythm.lean#L112) | —
[Nine.ISEI.challenge](proof/Rhythm.lean#L124) | —

### Cohort.lean

Statement | Dependencies
---|---
[Nine.TALEK.envelope](proof/Cohort.lean#L14) | propext, Quot.sound
[Nine.TALEK.difference](proof/Cohort.lean#L27) | propext, Quot.sound
[Nine.TALEK.criterion](proof/Cohort.lean#L34) | propext, Quot.sound
[Nine.TALEK.decayIff](proof/Cohort.lean#L54) | propext, Quot.sound
[Nine.TALEK.oneNew](proof/Cohort.lean#L88) | propext, Quot.sound
[Nine.TALEK.amplification](proof/Cohort.lean#L97) | propext, Quot.sound
[Nine.TALEK.cancel](proof/Cohort.lean#L104) | propext

### Resolution.lean

Statement | Dependencies
---|---
[Nine.Cosmology.linear](proof/Resolution.lean#L17) | —
[Nine.Cosmology.splitBill](proof/Resolution.lean#L25) | propext, Quot.sound
[Nine.Cosmology.resolution](proof/Resolution.lean#L31) | propext, Quot.sound
[Nine.Cosmology.exactEquality](proof/Resolution.lean#L42) | propext, Classical.choice, Quot.sound
[Nine.Cosmology.multiscale](proof/Resolution.lean#L59) | propext, Quot.sound
[Nine.Cosmology.minimum](proof/Resolution.lean#L68) | propext, Classical.choice, Quot.sound
[Nine.Cosmology.telescopes](proof/Resolution.lean#L98) | propext, Quot.sound
[Nine.Cosmology.localFlux](proof/Resolution.lean#L104) | propext, Quot.sound
[Nine.Cosmology.balancedFlux](proof/Resolution.lean#L113) | propext, Classical.choice, Quot.sound

### Separation.lean

Statement | Dependencies
---|---
[Nine.Sep.translate](proof/Separation.lean#L6) | —
[Nine.Sep.cycles](proof/Separation.lean#L11) | propext
[Nine.Sep.modulo](proof/Separation.lean#L17) | propext
[Nine.Sep.shiftedNe](proof/Separation.lean#L23) | propext, Quot.sound
[Nine.Sep.sym](proof/Separation.lean#L43) | propext
[Nine.Sep.join](proof/Separation.lean#L48) | propext
[Nine.Sep.mono](proof/Separation.lean#L56) | propext
[Nine.Sep.charge](proof/Separation.lean#L62) | propext
[Nine.Sep.clean](proof/Separation.lean#L65) | propext, Quot.sound
[Nine.Sep.double](proof/Separation.lean#L73) | propext, Quot.sound
[Nine.Sep.triple](proof/Separation.lean#L86) | propext, Classical.choice, Quot.sound
[Nine.Sep.rotate](proof/Separation.lean#L99) | propext, Classical.choice, Quot.sound
[Nine.Sep.pairBlocks](proof/Separation.lean#L133) | propext, Classical.choice, Quot.sound

### ThreeBlocks.lean

Statement | Dependencies
---|---
[Nine.Sep.threeResidues](proof/ThreeBlocks.lean#L6) | propext, Classical.choice, Quot.sound
[Nine.Sep.tripleBlocks](proof/ThreeBlocks.lean#L24) | propext, Classical.choice, Quot.sound
[Nine.Sep.kBlocks](proof/ThreeBlocks.lean#L77) | propext, Classical.choice, Quot.sound
[Nine.Sep.separate](proof/ThreeBlocks.lean#L92) | propext, Classical.choice, Quot.sound

### RepairCode.lean

Statement | Dependencies
---|---
[Nine.Sep.budget](proof/RepairCode.lean#L14) | propext, Quot.sound
[Nine.Sep.patch](proof/RepairCode.lean#L27) | propext, Quot.sound
[Nine.Sep.overlapIff](proof/RepairCode.lean#L45) | propext, Quot.sound
[Nine.Sep.periodicPulse](proof/RepairCode.lean#L87) | propext
[Nine.Sep.periodicFlat](proof/RepairCode.lean#L90) | —
[Nine.Sep.before](proof/RepairCode.lean#L92) | propext, Quot.sound
[Nine.Sep.countPulse](proof/RepairCode.lean#L99) | propext, Quot.sound
[Nine.Sep.noisyLength](proof/RepairCode.lean#L119) | propext, Classical.choice, Quot.sound

### AtlasBridge.lean

Statement | Dependencies
---|---
[Nine.Bridge.shortBound](proof/AtlasBridge.lean#L7) | propext, Quot.sound
[Nine.Bridge.edgeAgreement](proof/AtlasBridge.lean#L17) | propext, Classical.choice, Quot.sound
[Nine.Bridge.prefixZero](proof/AtlasBridge.lean#L43) | propext, Quot.sound
[Nine.Bridge.cleanLength](proof/AtlasBridge.lean#L50) | propext, Classical.choice, Quot.sound
[Nine.Bridge.locality](proof/AtlasBridge.lean#L84) | propext, Quot.sound
[Nine.Bridge.decoderIff](proof/AtlasBridge.lean#L96) | propext, Classical.choice, Quot.sound
[Nine.Bridge.exactWindow](proof/AtlasBridge.lean#L112) | propext, Classical.choice, Quot.sound
[Nine.Bridge.noUniform](proof/AtlasBridge.lean#L123) | propext, Quot.sound

### Regime.lean

Statement | Dependencies
---|---
[Nine.Regime.sameData](proof/Regime.lean#L26) | propext, Classical.choice, Quot.sound
[Nine.Regime.crossLower](proof/Regime.lean#L46) | propext, Quot.sound
[Nine.Regime.cleanLower](proof/Regime.lean#L59) | propext, Classical.choice, Quot.sound
[Nine.Regime.crossUpper](proof/Regime.lean#L66) | propext, Classical.choice, Quot.sound
[Nine.Regime.unannouncedIff](proof/Regime.lean#L91) | propext, Classical.choice, Quot.sound
[Nine.Regime.twoModes](proof/Regime.lean#L101) | propext, Classical.choice, Quot.sound
[Nine.Regime.disclosureGap](proof/Regime.lean#L112) | propext, Classical.choice, Quot.sound

### Reconstruction.lean

Statement | Dependencies
---|---
[Nine.Repair.noFixedFactor](proof/Reconstruction.lean#L8) | propext, Classical.choice, Quot.sound
[Nine.Repair.eventually](proof/Reconstruction.lean#L39) | propext, Classical.choice, Quot.sound
[Nine.Repair.actionBridge](proof/Reconstruction.lean#L65) | propext, Classical.choice, Quot.sound

### Action.lean

Statement | Dependencies
---|---
[Nine.Action.paths](proof/Action.lean#L16) | —
[Nine.Action.visibleBit](proof/Action.lean#L24) | —
[Nine.Action.difference](proof/Action.lean#L29) | —
[Nine.Action.scalarLoss](proof/Action.lean#L33) | —
[Nine.Action.meansIdentity](proof/Action.lean#L38) | propext, Quot.sound
[Nine.Action.operational](proof/Action.lean#L52) | propext, Classical.choice, Quot.sound
[Nine.Action.demoThreshold](proof/Action.lean#L57) | propext, Classical.choice, Quot.sound
[Nine.Action.ambiguity](proof/Action.lean#L65) | propext, Quot.sound

## Retained · 84

### RCCBoundary.lean

Statement | Dependencies
---|---
[RCC.noUniformGuarantee](proof/RCCBoundary.lean#L22) | —
[RCC.someTaskCannotBeGuaranteed](proof/RCCBoundary.lean#L38) | propext, Classical.choice, Quot.sound
[RCC.exactCriterion](proof/RCCBoundary.lean#L53) | propext, Classical.choice, Quot.sound
[RCC.partialAccessCanStillBeExact](proof/RCCBoundary.lean#L98) | —
[RCC.hiddenTargetCannotBeGuaranteed](proof/RCCBoundary.lean#L107) | —

### Mind.lean

Statement | Dependencies
---|---
[AtlasMind.DLCA.row_balance](proof/Mind.lean#L15) | propext, Quot.sound
[AtlasMind.DLCA.threshold](proof/Mind.lean#L24) | propext, Classical.choice, Quot.sound
[AtlasMind.DLCA.critical](proof/Mind.lean#L54) | propext, Quot.sound
[AtlasMind.DLCA.supercritical](proof/Mind.lean#L63) | propext, Quot.sound
[AtlasMind.DLCA.common_factor](proof/Mind.lean#L72) | propext, Quot.sound
[AtlasMind.DLCA.row_bound](proof/Mind.lean#L101) | propext, Quot.sound
[AtlasMind.DLCA.iterate_bound](proof/Mind.lean#L112) | propext, Quot.sound
[AtlasMind.DLCA.transient](proof/Mind.lean#L127) | propext, Classical.choice, Quot.sound
[AtlasMind.DLCA.decaying_direction](proof/Mind.lean#L138) | propext, Quot.sound
[AtlasMind.ISEI.suffix_eq](proof/Mind.lean#L172) | —
[AtlasMind.ISEI.necessary](proof/Mind.lean#L180) | —
[AtlasMind.ISEI.reboot_iff](proof/Mind.lean#L189) | —
[AtlasMind.ISEI.reboot_local_iff](proof/Mind.lean#L200) | propext
[AtlasMind.ISEI.additive_collision](proof/Mind.lean#L211) | —
[AtlasMind.ISEI.insufficient_present](proof/Mind.lean#L219) | —
[AtlasMind.ISEI.fixed_anchor_fails](proof/Mind.lean#L230) | —
[AtlasMind.Talek.unit_phase](proof/Mind.lean#L245) | —
[AtlasMind.Talek.envelope](proof/Mind.lean#L250) | propext
[AtlasMind.Talek.fixed_count_decay](proof/Mind.lean#L259) | propext
[AtlasMind.Talek.copies_sum](proof/Mind.lean#L267) | propext
[AtlasMind.Talek.union_sum](proof/Mind.lean#L275) | propext
[AtlasMind.Talek.same_count](proof/Mind.lean#L284) | propext, Quot.sound
[AtlasMind.Talek.synchronized_mass](proof/Mind.lean#L288) | propext
[AtlasMind.Talek.unbounded](proof/Mind.lean#L293) | propext, Quot.sound
[AtlasMind.Talek.cancellation](proof/Mind.lean#L299) | propext
[AtlasMind.Talek.arbitrary_divergence](proof/Mind.lean#L306) | propext, Quot.sound

### Cosmos.lean

Statement | Dependencies
---|---
[AtlasCosmos.retains_trans](proof/Cosmos.lean#L13) | —
[AtlasCosmos.joint_retains](proof/Cosmos.lean#L19) | —
[AtlasCosmos.least_joint](proof/Cosmos.lean#L23) | —
[AtlasCosmos.same_view](proof/Cosmos.lean#L31) | —
[AtlasCosmos.hypothesis_criterion](proof/Cosmos.lean#L38) | propext, Classical.choice, Quot.sound
[AtlasCosmos.coexists_not_fused](proof/Cosmos.lean#L60) | —
[AtlasCosmos.joint_blind_spot](proof/Cosmos.lean#L72) | —
[AtlasCosmos.richer_frame_not_minimal](proof/Cosmos.lean#L77) | —
[AtlasCosmos.agreement_readable](proof/Cosmos.lean#L85) | —
[AtlasCosmos.no_binary_joint](proof/Cosmos.lean#L89) | propext
[AtlasCosmos.two_updates_iff](proof/Cosmos.lean#L115) | —
[AtlasCosmos.compatibility_forces_separation](proof/Cosmos.lean#L127) | —
[AtlasCosmos.full_reset_freezes_samples](proof/Cosmos.lean#L143) | —
[AtlasCosmos.no_two_cycle_under_erasure](proof/Cosmos.lean#L150) | —
[AtlasCosmos.driven_after_full_reset](proof/Cosmos.lean#L162) | —
[AtlasCosmos.open_closed_mismatch](proof/Cosmos.lean#L184) | —
[AtlasCosmos.no_automatic_reignition](proof/Cosmos.lean#L187) | —
[AtlasCosmos.reignition_without_sample_motion](proof/Cosmos.lean#L191) | —
[AtlasCosmos.purpose_not_necessarily_minimal](proof/Cosmos.lean#L198) | —
[AtlasCosmos.gap_balance](proof/Cosmos.lean#L227) | propext, Quot.sound
[AtlasCosmos.row_balance](proof/Cosmos.lean#L239) | propext, Quot.sound
[AtlasCosmos.spread_balance](proof/Cosmos.lean#L248) | propext, Quot.sound
[AtlasCosmos.gap_zero_iff](proof/Cosmos.lean#L257) | propext, Classical.choice, Quot.sound
[AtlasCosmos.row_zero_iff](proof/Cosmos.lean#L261) | propext, Classical.choice, Quot.sound
[AtlasCosmos.spread_zero_iff](proof/Cosmos.lean#L267) | propext, Classical.choice, Quot.sound
[AtlasCosmos.quadratic_floor](proof/Cosmos.lean#L284) | propext, Classical.choice, Quot.sound
[AtlasCosmos.complexity_order](proof/Cosmos.lean#L290) | propext, Classical.choice, Quot.sound
[AtlasCosmos.equal_totals_distinct_complexity](proof/Cosmos.lean#L299) | —
[AtlasCosmos.pair_cancel](proof/Cosmos.lean#L313) | propext, Quot.sound
[AtlasCosmos.pair_growth](proof/Cosmos.lean#L321) | propext, Quot.sound
[AtlasCosmos.growth_without_amplification](proof/Cosmos.lean#L329) | propext, Quot.sound

### Motion.lean

Statement | Dependencies
---|---
[AtlasMotion.wave_range](proof/Motion.lean#L13) | —
[AtlasMotion.denominator_pos](proof/Motion.lean#L26) | —
[AtlasMotion.raw_abs_bound](proof/Motion.lean#L29) | propext
[AtlasMotion.raw_block](proof/Motion.lean#L41) | propext, Quot.sound
[AtlasMotion.raw_tail](proof/Motion.lean#L61) | propext, Quot.sound
[AtlasMotion.quadratic_bound](proof/Motion.lean#L67) | propext, Quot.sound
[AtlasMotion.doubling](proof/Motion.lean#L81) | propext, Quot.sound
[AtlasMotion.poly_ratio_bound](proof/Motion.lean#L103) | propext, Quot.sound
[AtlasMotion.raw_decay](proof/Motion.lean#L137) | propext, Quot.sound
[AtlasMotion.lifted_band](proof/Motion.lean#L152) | propext, Quot.sound
[AtlasMotion.lifted_min](proof/Motion.lean#L163) | propext
[AtlasMotion.lifted_max](proof/Motion.lean#L168) | propext
[AtlasMotion.all_positive_iff](proof/Motion.lean#L174) | propext, Quot.sound
[AtlasMotion.exact_reset](proof/Motion.lean#L188) | propext
[AtlasMotion.robust_step_iff](proof/Motion.lean#L193) | propext, Quot.sound
[AtlasMotion.rate_pos](proof/Motion.lean#L212) | —
[AtlasMotion.trend_grows_unbounded](proof/Motion.lean#L216) | propext, Quot.sound
[AtlasMotion.trend_recurring_drop](proof/Motion.lean#L225) | propext, Quot.sound
[AtlasMotion.fading_residual](proof/Motion.lean#L246) | propext
[AtlasMotion.fading_depth](proof/Motion.lean#L253) | propext, Quot.sound
[AtlasMotion.gross_step_iff](proof/Motion.lean#L263) | propext, Classical.choice, Quot.sound
[AtlasMotion.gross_counterfamily](proof/Motion.lean#L269) | propext, Classical.choice, Quot.sound
