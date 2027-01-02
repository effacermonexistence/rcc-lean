# Proof map · 58 additions, 583 inherited

[Paper](README.md) · [Korean](REPORT.ko.md) · [Machine index](evidence/index.json) · [Axioms](evidence/axioms.log)

Search by fully qualified Lean name. Dash = Lean reports no axioms for this declaration. P = propext, C = Classical.choice, Q = Quot.sound.

## New in this supplement

| Theorem or lemma | Source | Axioms |
|---|---|---|
| `Charter.overDebt` | [Mandate.lean:37](proof/Mandate.lean#L37) | — |
| `Charter.rankBound` | [Mandate.lean:42](proof/Mandate.lean#L42) | — |
| `Charter.sound` | [Mandate.lean:51](proof/Mandate.lean#L51) | — |
| `Charter.exactWitness` | [Mandate.lean:62](proof/Mandate.lean#L62) | P C Q |
| `Charter.successionIff` | [Mandate.lean:94](proof/Mandate.lean#L94) | P C Q |
| `Charter.leastRank` | [Mandate.lean:103](proof/Mandate.lean#L103) | — |
| `Charter.loses` | [Mandate.lean:111](proof/Mandate.lean#L111) | — |
| `Charter.extract` | [Recharter.lean:21](proof/Recharter.lean#L21) | — |
| `Charter.build` | [Recharter.lean:37](proof/Recharter.lean#L37) | — |
| `Charter.inverseIff` | [Recharter.lean:51](proof/Recharter.lean#L51) | P C Q |
| `Charter.enrich` | [Recharter.lean:61](proof/Recharter.lean#L61) | Q |
| `Charter.mixingIff` | [Recharter.lean:77](proof/Recharter.lean#L77) | P C Q |
| `Charter.Clock.dominant` | [Allowance.lean:26](proof/Allowance.lean#L26) | P C Q |
| `Charter.Clock.greatest` | [Allowance.lean:31](proof/Allowance.lean#L31) | P C Q |
| `Charter.Clock.inherits` | [Allowance.lean:38](proof/Allowance.lean#L38) | P C Q |
| `Charter.Clock.pick` | [Allowance.lean:49](proof/Allowance.lean#L49) | P C Q |
| `Charter.Clock.embed` | [Allowance.lean:75](proof/Allowance.lean#L75) | P C Q |
| `Charter.Clock.fixedIff` | [Allowance.lean:96](proof/Allowance.lean#L96) | P C Q |
| `Charter.Clock.existsIff` | [Allowance.lean:106](proof/Allowance.lean#L106) | P C Q |
| `RebootDebt.alone` | [RotationB.lean:20](proof/RotationB.lean#L20) | P Q |
| `RebootDebt.alternation` | [RotationB.lean:36](proof/RotationB.lean#L36) | P |
| `RebootDebt.noGreatest` | [RotationB.lean:48](proof/RotationB.lean#L48) | P |
| `RebootDebt.joined` | [RotationB.lean:53](proof/RotationB.lean#L53) | P |
| `RebootDebt.loseLast` | [RotationB.lean:58](proof/RotationB.lean#L58) | P C Q |
| `RebootDebt.canRelay` | [RotationB.lean:66](proof/RotationB.lean#L66) | P C Q |
| `Carry.agree` | [RotationB.lean:82](proof/RotationB.lean#L82) | — |
| `Carry.extendsPrevious` | [RotationB.lean:96](proof/RotationB.lean#L96) | — |
| `Wire.Iso.unique` | [WireIso.lean:23](proof/WireIso.lean#L23) | — |
| `Wire.Iso.reverse` | [WireIso.lean:26](proof/WireIso.lean#L26) | P |
| `Wire.Iso.trace` | [WireIso.lean:35](proof/WireIso.lean#L35) | P |
| `Wire.Iso.traceBack` | [WireIso.lean:42](proof/WireIso.lean#L42) | P |
| `Wire.Iso.edgeIff` | [WireIso.lean:46](proof/WireIso.lean#L46) | — |
| `Wire.quotientIff` | [WireIso.lean:64](proof/WireIso.lean#L64) | C |
| `Wire.hiddenObstruction` | [WireIso.lean:79](proof/WireIso.lean#L79) | C |
| `Desk.back` | [LateStop.lean:68](proof/LateStop.lean#L68) | P Q |
| `Desk.forth` | [LateStop.lean:69](proof/LateStop.lean#L69) | P Q |
| `Desk.commute` | [LateStop.lean:70](proof/LateStop.lean#L70) | P Q |
| `Desk.everyWord` | [LateStop.lean:76](proof/LateStop.lean#L76) | P Q |
| `Desk.inverseWord` | [LateStop.lean:81](proof/LateStop.lean#L81) | P Q |
| `Desk.vetoStops` | [LateStop.lean:86](proof/LateStop.lean#L86) | P |
| `Desk.retained` | [LateStop.lean:90](proof/LateStop.lean#L90) | P |
| `Desk.decrease` | [LateStop.lean:94](proof/LateStop.lean#L94) | P |
| `Desk.positive` | [LateStop.lean:97](proof/LateStop.lean#L97) | P |
| `Desk.switchesRule` | [LateStop.lean:100](proof/LateStop.lean#L100) | P |
| `Desk.follows` | [AuthorityB.lean:12](proof/AuthorityB.lean#L12) | P Q |
| `Desk.exactMark` | [AuthorityB.lean:15](proof/AuthorityB.lean#L15) | P Q |
| `Desk.correct` | [AuthorityB.lean:18](proof/AuthorityB.lean#L18) | P Q |
| `Desk.visits` | [AuthorityB.lean:58](proof/AuthorityB.lean#L58) | P |
| `Desk.activeIff` | [AuthorityB.lean:62](proof/AuthorityB.lean#L62) | P Q |
| `Desk.allCodes` | [AuthorityB.lean:71](proof/AuthorityB.lean#L71) | P Q |
| `Desk.minimum` | [AuthorityB.lean:82](proof/AuthorityB.lean#L82) | P Q |
| `Desk.exactBoundary` | [AuthorityB.lean:95](proof/AuthorityB.lean#L95) | P Q |
| `Desk.aliasImpossible` | [AuthorityB.lean:106](proof/AuthorityB.lean#L106) | P Q |
| `Desk.turnover` | [AuthorityB.lean:114](proof/AuthorityB.lean#L114) | P |
| `Measured.bytes` | [Measured.lean:33](proof/Measured.lean#L33) | P |
| `Measured.decoded` | [Measured.lean:35](proof/Measured.lean#L35) | P |
| `Measured.forward` | [Measured.lean:41](proof/Measured.lean#L41) | P Q |
| `Measured.backward` | [Measured.lean:46](proof/Measured.lean#L46) | P Q |

## Unchanged ancestor chain

| Theorem or lemma | Source | Axioms |
|---|---|---|
| `RCC.noUniformGuarantee` | [RCCBoundary.lean:22](proof/RCCBoundary.lean#L22) | — |
| `RCC.someTaskCannotBeGuaranteed` | [RCCBoundary.lean:38](proof/RCCBoundary.lean#L38) | P C Q |
| `RCC.exactCriterion` | [RCCBoundary.lean:53](proof/RCCBoundary.lean#L53) | P C Q |
| `RCC.partialAccessCanStillBeExact` | [RCCBoundary.lean:98](proof/RCCBoundary.lean#L98) | — |
| `RCC.hiddenTargetCannotBeGuaranteed` | [RCCBoundary.lean:107](proof/RCCBoundary.lean#L107) | — |
| `AtlasMind.DLCA.row_balance` | [Mind.lean:15](proof/Mind.lean#L15) | P Q |
| `AtlasMind.DLCA.threshold` | [Mind.lean:24](proof/Mind.lean#L24) | P C Q |
| `AtlasMind.DLCA.critical` | [Mind.lean:54](proof/Mind.lean#L54) | P Q |
| `AtlasMind.DLCA.supercritical` | [Mind.lean:63](proof/Mind.lean#L63) | P Q |
| `AtlasMind.DLCA.common_factor` | [Mind.lean:72](proof/Mind.lean#L72) | P Q |
| `AtlasMind.DLCA.row_bound` | [Mind.lean:101](proof/Mind.lean#L101) | P Q |
| `AtlasMind.DLCA.iterate_bound` | [Mind.lean:112](proof/Mind.lean#L112) | P Q |
| `AtlasMind.DLCA.transient` | [Mind.lean:127](proof/Mind.lean#L127) | P C Q |
| `AtlasMind.DLCA.decaying_direction` | [Mind.lean:138](proof/Mind.lean#L138) | P Q |
| `AtlasMind.ISEI.suffix_eq` | [Mind.lean:172](proof/Mind.lean#L172) | — |
| `AtlasMind.ISEI.necessary` | [Mind.lean:180](proof/Mind.lean#L180) | — |
| `AtlasMind.ISEI.reboot_iff` | [Mind.lean:189](proof/Mind.lean#L189) | — |
| `AtlasMind.ISEI.reboot_local_iff` | [Mind.lean:200](proof/Mind.lean#L200) | P |
| `AtlasMind.ISEI.additive_collision` | [Mind.lean:211](proof/Mind.lean#L211) | — |
| `AtlasMind.ISEI.insufficient_present` | [Mind.lean:219](proof/Mind.lean#L219) | — |
| `AtlasMind.ISEI.fixed_anchor_fails` | [Mind.lean:230](proof/Mind.lean#L230) | — |
| `AtlasMind.Talek.unit_phase` | [Mind.lean:245](proof/Mind.lean#L245) | — |
| `AtlasMind.Talek.envelope` | [Mind.lean:250](proof/Mind.lean#L250) | P |
| `AtlasMind.Talek.fixed_count_decay` | [Mind.lean:259](proof/Mind.lean#L259) | P |
| `AtlasMind.Talek.copies_sum` | [Mind.lean:267](proof/Mind.lean#L267) | P |
| `AtlasMind.Talek.union_sum` | [Mind.lean:275](proof/Mind.lean#L275) | P |
| `AtlasMind.Talek.same_count` | [Mind.lean:284](proof/Mind.lean#L284) | P Q |
| `AtlasMind.Talek.synchronized_mass` | [Mind.lean:288](proof/Mind.lean#L288) | P |
| `AtlasMind.Talek.unbounded` | [Mind.lean:293](proof/Mind.lean#L293) | P Q |
| `AtlasMind.Talek.cancellation` | [Mind.lean:299](proof/Mind.lean#L299) | P |
| `AtlasMind.Talek.arbitrary_divergence` | [Mind.lean:306](proof/Mind.lean#L306) | P Q |
| `AtlasCosmos.retains_trans` | [Cosmos.lean:13](proof/Cosmos.lean#L13) | — |
| `AtlasCosmos.joint_retains` | [Cosmos.lean:19](proof/Cosmos.lean#L19) | — |
| `AtlasCosmos.least_joint` | [Cosmos.lean:23](proof/Cosmos.lean#L23) | — |
| `AtlasCosmos.same_view` | [Cosmos.lean:31](proof/Cosmos.lean#L31) | — |
| `AtlasCosmos.hypothesis_criterion` | [Cosmos.lean:38](proof/Cosmos.lean#L38) | P C Q |
| `AtlasCosmos.coexists_not_fused` | [Cosmos.lean:60](proof/Cosmos.lean#L60) | — |
| `AtlasCosmos.joint_blind_spot` | [Cosmos.lean:72](proof/Cosmos.lean#L72) | — |
| `AtlasCosmos.richer_frame_not_minimal` | [Cosmos.lean:77](proof/Cosmos.lean#L77) | — |
| `AtlasCosmos.agreement_readable` | [Cosmos.lean:85](proof/Cosmos.lean#L85) | — |
| `AtlasCosmos.no_binary_joint` | [Cosmos.lean:89](proof/Cosmos.lean#L89) | P |
| `AtlasCosmos.two_updates_iff` | [Cosmos.lean:115](proof/Cosmos.lean#L115) | — |
| `AtlasCosmos.compatibility_forces_separation` | [Cosmos.lean:127](proof/Cosmos.lean#L127) | — |
| `AtlasCosmos.full_reset_freezes_samples` | [Cosmos.lean:143](proof/Cosmos.lean#L143) | — |
| `AtlasCosmos.no_two_cycle_under_erasure` | [Cosmos.lean:150](proof/Cosmos.lean#L150) | — |
| `AtlasCosmos.driven_after_full_reset` | [Cosmos.lean:162](proof/Cosmos.lean#L162) | — |
| `AtlasCosmos.open_closed_mismatch` | [Cosmos.lean:184](proof/Cosmos.lean#L184) | — |
| `AtlasCosmos.no_automatic_reignition` | [Cosmos.lean:187](proof/Cosmos.lean#L187) | — |
| `AtlasCosmos.reignition_without_sample_motion` | [Cosmos.lean:191](proof/Cosmos.lean#L191) | — |
| `AtlasCosmos.purpose_not_necessarily_minimal` | [Cosmos.lean:198](proof/Cosmos.lean#L198) | — |
| `AtlasCosmos.gap_balance` | [Cosmos.lean:227](proof/Cosmos.lean#L227) | P Q |
| `AtlasCosmos.row_balance` | [Cosmos.lean:239](proof/Cosmos.lean#L239) | P Q |
| `AtlasCosmos.spread_balance` | [Cosmos.lean:248](proof/Cosmos.lean#L248) | P Q |
| `AtlasCosmos.gap_zero_iff` | [Cosmos.lean:257](proof/Cosmos.lean#L257) | P C Q |
| `AtlasCosmos.row_zero_iff` | [Cosmos.lean:261](proof/Cosmos.lean#L261) | P C Q |
| `AtlasCosmos.spread_zero_iff` | [Cosmos.lean:267](proof/Cosmos.lean#L267) | P C Q |
| `AtlasCosmos.quadratic_floor` | [Cosmos.lean:284](proof/Cosmos.lean#L284) | P C Q |
| `AtlasCosmos.complexity_order` | [Cosmos.lean:290](proof/Cosmos.lean#L290) | P C Q |
| `AtlasCosmos.equal_totals_distinct_complexity` | [Cosmos.lean:299](proof/Cosmos.lean#L299) | — |
| `AtlasCosmos.pair_cancel` | [Cosmos.lean:313](proof/Cosmos.lean#L313) | P Q |
| `AtlasCosmos.pair_growth` | [Cosmos.lean:321](proof/Cosmos.lean#L321) | P Q |
| `AtlasCosmos.growth_without_amplification` | [Cosmos.lean:329](proof/Cosmos.lean#L329) | P Q |
| `Nine.RCC.cutoffIff` | [HorizonR.lean:13](proof/HorizonR.lean#L13) | P C Q |
| `Nine.RCC.recurringIff` | [HorizonR.lean:34](proof/HorizonR.lean#L34) | P C Q |
| `Nine.RCC.finiteMax` | [HorizonR.lean:58](proof/HorizonR.lean#L58) | P Q |
| `Nine.RCC.countable` | [HorizonR.lean:69](proof/HorizonR.lean#L69) | P C Q |
| `Nine.RCC.pairwise` | [HorizonR.lean:94](proof/HorizonR.lean#L94) | P C Q |
| `Nine.RCC.actual` | [HorizonR.lean:110](proof/HorizonR.lean#L110) | P Q |
| `Nine.RCC.everyTick` | [HorizonR.lean:123](proof/HorizonR.lean#L123) | P Q |
| `Nine.RCC.splitBoundary` | [HorizonR.lean:130](proof/HorizonR.lean#L130) | P C Q |
| `Nine.ISEI.block` | [Rhythm.lean:7](proof/Rhythm.lean#L7) | P Q |
| `Nine.ISEI.periodic` | [Rhythm.lean:20](proof/Rhythm.lean#L20) | P |
| `Nine.ISEI.fill` | [Rhythm.lean:24](proof/Rhythm.lean#L24) | P Q |
| `Nine.ISEI.shrink` | [Rhythm.lean:44](proof/Rhythm.lean#L44) | P Q |
| `Nine.ISEI.fineWilf` | [Rhythm.lean:68](proof/Rhythm.lean#L68) | P Q |
| `Nine.ISEI.reconstruct` | [Rhythm.lean:90](proof/Rhythm.lean#L90) | P Q |
| `Nine.ISEI.repeatRhythm` | [Rhythm.lean:99](proof/Rhythm.lean#L99) | P |
| `Nine.ISEI.short` | [Rhythm.lean:102](proof/Rhythm.lean#L102) | P Q |
| `Nine.ISEI.sameIdle` | [Rhythm.lean:112](proof/Rhythm.lean#L112) | — |
| `Nine.ISEI.challenge` | [Rhythm.lean:124](proof/Rhythm.lean#L124) | — |
| `Nine.Sep.translate` | [Separation.lean:6](proof/Separation.lean#L6) | — |
| `Nine.Sep.cycles` | [Separation.lean:11](proof/Separation.lean#L11) | P |
| `Nine.Sep.modulo` | [Separation.lean:17](proof/Separation.lean#L17) | P |
| `Nine.Sep.shiftedNe` | [Separation.lean:23](proof/Separation.lean#L23) | P Q |
| `Nine.Sep.sym` | [Separation.lean:43](proof/Separation.lean#L43) | P |
| `Nine.Sep.join` | [Separation.lean:48](proof/Separation.lean#L48) | P |
| `Nine.Sep.mono` | [Separation.lean:56](proof/Separation.lean#L56) | P |
| `Nine.Sep.charge` | [Separation.lean:62](proof/Separation.lean#L62) | P |
| `Nine.Sep.clean` | [Separation.lean:65](proof/Separation.lean#L65) | P Q |
| `Nine.Sep.double` | [Separation.lean:73](proof/Separation.lean#L73) | P Q |
| `Nine.Sep.triple` | [Separation.lean:86](proof/Separation.lean#L86) | P C Q |
| `Nine.Sep.rotate` | [Separation.lean:99](proof/Separation.lean#L99) | P C Q |
| `Nine.Sep.pairBlocks` | [Separation.lean:133](proof/Separation.lean#L133) | P C Q |
| `Nine.Sep.threeResidues` | [ThreeBlocks.lean:6](proof/ThreeBlocks.lean#L6) | P C Q |
| `Nine.Sep.tripleBlocks` | [ThreeBlocks.lean:24](proof/ThreeBlocks.lean#L24) | P C Q |
| `Nine.Sep.kBlocks` | [ThreeBlocks.lean:77](proof/ThreeBlocks.lean#L77) | P C Q |
| `Nine.Sep.separate` | [ThreeBlocks.lean:92](proof/ThreeBlocks.lean#L92) | P C Q |
| `Nine.Sep.budget` | [RepairCode.lean:14](proof/RepairCode.lean#L14) | P Q |
| `Nine.Sep.patch` | [RepairCode.lean:27](proof/RepairCode.lean#L27) | P Q |
| `Nine.Sep.overlapIff` | [RepairCode.lean:45](proof/RepairCode.lean#L45) | P Q |
| `Nine.Sep.periodicPulse` | [RepairCode.lean:87](proof/RepairCode.lean#L87) | P |
| `Nine.Sep.periodicFlat` | [RepairCode.lean:90](proof/RepairCode.lean#L90) | — |
| `Nine.Sep.before` | [RepairCode.lean:92](proof/RepairCode.lean#L92) | P Q |
| `Nine.Sep.countPulse` | [RepairCode.lean:99](proof/RepairCode.lean#L99) | P Q |
| `Nine.Sep.noisyLength` | [RepairCode.lean:119](proof/RepairCode.lean#L119) | P C Q |
| `Nine.Bridge.shortBound` | [AtlasBridge.lean:7](proof/AtlasBridge.lean#L7) | P Q |
| `Nine.Bridge.edgeAgreement` | [AtlasBridge.lean:17](proof/AtlasBridge.lean#L17) | P C Q |
| `Nine.Bridge.prefixZero` | [AtlasBridge.lean:43](proof/AtlasBridge.lean#L43) | P Q |
| `Nine.Bridge.cleanLength` | [AtlasBridge.lean:50](proof/AtlasBridge.lean#L50) | P C Q |
| `Nine.Bridge.locality` | [AtlasBridge.lean:84](proof/AtlasBridge.lean#L84) | P Q |
| `Nine.Bridge.decoderIff` | [AtlasBridge.lean:96](proof/AtlasBridge.lean#L96) | P C Q |
| `Nine.Bridge.exactWindow` | [AtlasBridge.lean:112](proof/AtlasBridge.lean#L112) | P C Q |
| `Nine.Bridge.noUniform` | [AtlasBridge.lean:123](proof/AtlasBridge.lean#L123) | P Q |
| `Nine.TDR.least` | [Renewal.lean:6](proof/Renewal.lean#L6) | P C Q |
| `Nine.TDR.optimize` | [Renewal.lean:19](proof/Renewal.lean#L19) | P C Q |
| `Nine.TDR.shift` | [Renewal.lean:34](proof/Renewal.lean#L34) | — |
| `Nine.TDR.add` | [Renewal.lean:40](proof/Renewal.lean#L40) | — |
| `Nine.TDR.countdown` | [Renewal.lean:46](proof/Renewal.lean#L46) | P C Q |
| `Nine.TDR.recurrenceIff` | [Renewal.lean:60](proof/Renewal.lean#L60) | P C Q |
| `Nine.TDR.positive` | [Renewal.lean:88](proof/Renewal.lean#L88) | P C Q |
| `Nine.TDR.wait` | [Renewal.lean:95](proof/Renewal.lean#L95) | P Q |
| `Nine.TDR.firstReturn` | [Renewal.lean:103](proof/Renewal.lean#L103) | P Q |
| `Nine.TDR.notUniform` | [Renewal.lean:115](proof/Renewal.lean#L115) | P Q |
| `Arrow.symmetric` | [Circulation.lean:25](proof/Circulation.lean#L25) | P |
| `Arrow.neighbors` | [Circulation.lean:28](proof/Circulation.lean#L28) | P C Q |
| `Arrow.inv` | [Circulation.lean:31](proof/Circulation.lean#L31) | P Q |
| `Arrow.different` | [Circulation.lean:41](proof/Circulation.lean#L41) | P C Q |
| `Arrow.stepMod` | [Circulation.lean:45](proof/Circulation.lean#L45) | P Q |
| `Arrow.successor` | [Circulation.lean:51](proof/Circulation.lean#L51) | P Q |
| `Arrow.advance` | [Circulation.lean:58](proof/Circulation.lean#L58) | P C Q |
| `Arrow.ordered` | [Circulation.lean:93](proof/Circulation.lean#L93) | P Q |
| `Arrow.moves` | [Circulation.lean:108](proof/Circulation.lean#L108) | P C Q |
| `Arrow.orbit` | [Circulation.lean:128](proof/Circulation.lean#L128) | P C Q |
| `Arrow.repeats` | [Circulation.lean:139](proof/Circulation.lean#L139) | P C Q |
| `Arrow.nearby` | [Birth.lean:13](proof/Birth.lean#L13) | P C Q |
| `Arrow.frontAdvance` | [Birth.lean:20](proof/Birth.lean#L20) | P C Q |
| `Arrow.lone` | [Birth.lean:45](proof/Birth.lean#L45) | P C Q |
| `Arrow.fade` | [Birth.lean:58](proof/Birth.lean#L58) | P C Q |
| `Arrow.noTrigger` | [Birth.lean:64](proof/Birth.lean#L64) | P C Q |
| `Arrow.seed` | [Birth.lean:80](proof/Birth.lean#L80) | P C Q |
| `Arrow.combined` | [Birth.lean:96](proof/Birth.lean#L96) | P C Q |
| `Arrow.visits` | [Birth.lean:100](proof/Birth.lean#L100) | P C Q |
| `Arrow.interactionIff` | [Birth.lean:114](proof/Birth.lean#L114) | P C Q |
| `Arrow.hot` | [Sight.lean:12](proof/Sight.lean#L12) | P |
| `Arrow.actual` | [Sight.lean:17](proof/Sight.lean#L17) | P C Q |
| `Arrow.atOrigin` | [Sight.lean:24](proof/Sight.lean#L24) | P |
| `Arrow.traces` | [Sight.lean:34](proof/Sight.lean#L34) | P C Q |
| `Arrow.blindSpot` | [Sight.lean:49](proof/Sight.lean#L49) | P C Q |
| `Arrow.noOne` | [Sight.lean:59](proof/Sight.lean#L59) | P C Q |
| `Arrow.uniquePhase` | [Sight.lean:67](proof/Sight.lean#L67) | P Q |
| `Arrow.oneFire` | [Sight.lean:86](proof/Sight.lean#L86) | P C Q |
| `Arrow.even` | [Tape.lean:10](proof/Tape.lean#L10) | P |
| `Arrow.odd` | [Tape.lean:12](proof/Tape.lean#L12) | P Q |
| `Arrow.decompose` | [Tape.lean:16](proof/Tape.lean#L16) | P Q |
| `Arrow.prefixCost` | [Tape.lean:29](proof/Tape.lean#L29) | P C Q |
| `Arrow.window` | [Tape.lean:48](proof/Tape.lean#L48) | P C Q |
| `Arrow.correctIff` | [Tape.lean:76](proof/Tape.lean#L76) | P C Q |
| `Arrow.arith` | [Spacing.lean:23](proof/Spacing.lean#L23) | P C Q |
| `Arrow.joint` | [Spacing.lean:29](proof/Spacing.lean#L29) | P C Q |
| `Arrow.stepCases` | [Spacing.lean:37](proof/Spacing.lean#L37) | P Q |
| `Arrow.wrap` | [Spacing.lean:46](proof/Spacing.lean#L46) | P Q |
| `Arrow.hidden` | [Spacing.lean:56](proof/Spacing.lean#L56) | P Q |
| `Arrow.lower` | [Spacing.lean:75](proof/Spacing.lean#L75) | P Q |
| `Arrow.align` | [Spacing.lean:103](proof/Spacing.lean#L103) | P Q |
| `Arrow.tight` | [Spacing.lean:141](proof/Spacing.lean#L141) | P C Q |
| `Arrow.pairwise` | [Deadline.lean:16](proof/Deadline.lean#L16) | P C Q |
| `Arrow.threshold` | [Deadline.lean:35](proof/Deadline.lean#L35) | P C Q |
| `Arrow.deadlineIff` | [Deadline.lean:52](proof/Deadline.lean#L52) | P C Q |
| `Arrow.synced` | [Deadline.lean:69](proof/Deadline.lean#L69) | P C Q |
| `Arrow.errors` | [Deadline.lean:75](proof/Deadline.lean#L75) | P Q |
| `Arrow.oddErrors` | [Deadline.lean:80](proof/Deadline.lean#L80) | P Q |
| `Arrow.sensorBridge` | [Deadline.lean:89](proof/Deadline.lean#L89) | P C Q |
| `Arrow.dynamicsIff` | [Deadline.lean:110](proof/Deadline.lean#L110) | P C Q |
| `Arrow.splitBand` | [Calibration.lean:14](proof/Calibration.lean#L14) | P Q |
| `Arrow.leastCut` | [Calibration.lean:20](proof/Calibration.lean#L20) | P C Q |
| `Arrow.goodBill` | [Calibration.lean:38](proof/Calibration.lean#L38) | P C Q |
| `Arrow.collision` | [Calibration.lean:53](proof/Calibration.lean#L53) | P C Q |
| `Arrow.blindBand` | [Calibration.lean:73](proof/Calibration.lean#L73) | P C Q |
| `Arrow.robustIff` | [Calibration.lean:83](proof/Calibration.lean#L83) | P C Q |
| `Arrow.transfer` | [Calibration.lean:90](proof/Calibration.lean#L90) | P C Q |
| `Arrow.enoughRoom` | [Design.lean:9](proof/Design.lean#L9) | P C Q |
| `Arrow.feasible` | [Design.lean:16](proof/Design.lean#L16) | P C Q |
| `Arrow.maximum` | [Design.lean:20](proof/Design.lean#L20) | P Q |
| `Arrow.fastest` | [Design.lean:26](proof/Design.lean#L26) | P C Q |
| `Arrow.third` | [Design.lean:37](proof/Design.lean#L37) | P C Q |
| `Arrow.quarter` | [Design.lean:52](proof/Design.lean#L52) | P C Q |
| `Arrow.reversal` | [Design.lean:71](proof/Design.lean#L71) | P C Q |
| `Arrow.Trains.fires` | [Trains.lean:14](proof/Trains.lean#L14) | — |
| `Arrow.Trains.advance` | [Trains.lean:21](proof/Trains.lean#L21) | P Q |
| `Arrow.Trains.nextTime` | [Trains.lean:44](proof/Trains.lean#L44) | P Q |
| `Arrow.Trains.prevTime` | [Trains.lean:50](proof/Trains.lean#L50) | P Q |
| `Arrow.Trains.localRule` | [Trains.lean:56](proof/Trains.lean#L56) | P C Q |
| `Arrow.Trains.propagates` | [Trains.lean:79](proof/Trains.lean#L79) | P C Q |
| `Arrow.Trains.tap` | [Trains.lean:89](proof/Trains.lean#L89) | P C Q |
| `Arrow.Trains.shifted` | [Trains.lean:97](proof/Trains.lean#L97) | P Q |
| `Arrow.Trains.primitive` | [Coalition.lean:8](proof/Coalition.lean#L8) | P C Q |
| `Arrow.Trains.scale` | [Coalition.lean:37](proof/Coalition.lean#L37) | P |
| `Arrow.Trains.regularPeriod` | [Coalition.lean:44](proof/Coalition.lean#L44) | P |
| `Arrow.Trains.legalRegular` | [Coalition.lean:47](proof/Coalition.lean#L47) | P Q |
| `Arrow.Trains.projection` | [Coalition.lean:74](proof/Coalition.lean#L74) | P C Q |
| `Arrow.Trains.sound` | [Coalition.lean:89](proof/Coalition.lean#L89) | P C Q |
| `Arrow.Trains.everlasting` | [Coalition.lean:111](proof/Coalition.lean#L111) | P C Q |
| `Arrow.Trains.coalitionIff` | [Coalition.lean:128](proof/Coalition.lean#L128) | P C Q |
| `Arrow.Higher.located` | [Higher.lean:19](proof/Higher.lean#L19) | — |
| `Arrow.Higher.allWork` | [Higher.lean:24](proof/Higher.lean#L24) | P C Q |
| `Arrow.Higher.anyOmission` | [Higher.lean:33](proof/Higher.lean#L33) | P C Q |
| `Arrow.Higher.irreducible` | [Higher.lean:50](proof/Higher.lean#L50) | P C Q |
| `Arrow.Higher.distinct` | [Higher.lean:67](proof/Higher.lean#L67) | P C Q |
| `Arrow.Higher.threeWay` | [Higher.lean:143](proof/Higher.lean#L143) | P C Q |
| `Arrow.Higher.enclosed` | [Orders.lean:9](proof/Orders.lean#L9) | P Q |
| `Arrow.Higher.force` | [Orders.lean:23](proof/Orders.lean#L23) | P Q |
| `Arrow.Higher.erase` | [Orders.lean:51](proof/Orders.lean#L51) | P |
| `Arrow.Higher.arbitraryOrder` | [Orders.lean:88](proof/Orders.lean#L88) | P C Q |
| `Arrow.Trains.hidden` | [Distrust.lean:16](proof/Distrust.lean#L16) | P C Q |
| `Arrow.Trains.maskLaw` | [Distrust.lean:27](proof/Distrust.lean#L27) | P C Q |
| `Arrow.Trains.resonant` | [Distrust.lean:60](proof/Distrust.lean#L60) | P C Q |
| `Arrow.Trains.priceOfSpeed` | [Distrust.lean:73](proof/Distrust.lean#L73) | P C Q |
| `Arrow.Trains.adjacent` | [Distrust.lean:80](proof/Distrust.lean#L80) | P C Q |
| `Arrow.Trains.determines` | [Adaptive.lean:8](proof/Adaptive.lean#L8) | P C Q |
| `Arrow.Trains.discriminator` | [Adaptive.lean:26](proof/Adaptive.lean#L26) | P C Q |
| `Arrow.Trains.adaptiveIff` | [Adaptive.lean:55](proof/Adaptive.lean#L55) | P C Q |
| `Arrow.Trains.oneReadFails` | [Adaptive.lean:73](proof/Adaptive.lean#L73) | P C Q |
| `Arrow.Trains.unboundedGap` | [Adaptive.lean:89](proof/Adaptive.lean#L89) | P C Q |
| `Arrow.Trains.online` | [Adaptive.lean:102](proof/Adaptive.lean#L102) | P C Q |
| `Arrow.Trains.possibleRotation` | [Reset.lean:16](proof/Reset.lean#L16) | P Q |
| `Arrow.Trains.center` | [Reset.lean:22](proof/Reset.lean#L22) | P C Q |
| `Arrow.Trains.resetTrap` | [Reset.lean:41](proof/Reset.lean#L41) | P C Q |
| `Arrow.Trains.noSerial` | [Reset.lean:48](proof/Reset.lean#L48) | P C Q |
| `Arrow.Trains.concurrent` | [Reset.lean:57](proof/Reset.lean#L57) | P C Q |
| `Arrow.Drift.decision` | [Drift.lean:33](proof/Drift.lean#L33) | P C Q |
| `Arrow.Drift.one` | [Drift.lean:48](proof/Drift.lean#L48) | — |
| `Arrow.Drift.two` | [Drift.lean:53](proof/Drift.lean#L53) | P C Q |
| `Arrow.Drift.badRegime` | [Drift.lean:65](proof/Drift.lean#L65) | P C Q |
| `Arrow.Drift.requiresPair` | [Drift.lean:84](proof/Drift.lean#L84) | P C Q |
| `Arrow.Drift.three` | [Drift.lean:92](proof/Drift.lean#L92) | P C Q |
| `Arrow.Drift.trichotomy` | [Drift.lean:105](proof/Drift.lean#L105) | P C Q |
| `Arrow.Drift.boundedEdge` | [Thousand.lean:21](proof/Thousand.lean#L21) | — |
| `Arrow.Drift.pairs` | [Thousand.lean:29](proof/Thousand.lean#L29) | — |
| `Arrow.Drift.needThree` | [Thousand.lean:31](proof/Thousand.lean#L31) | P C Q |
| `Arrow.Drift.cleanTwo` | [Thousand.lean:43](proof/Thousand.lean#L43) | P C Q |
| `ReadGame.triangle` | [ReadGame.lean:15](proof/ReadGame.lean#L15) | P Q |
| `ReadGame.across` | [ReadGame.lean:25](proof/ReadGame.lean#L25) | P |
| `ReadGame.permutation` | [ReadGame.lean:31](proof/ReadGame.lean#L31) | P Q |
| `ReadGame.lengthCap` | [ReadGame.lean:39](proof/ReadGame.lean#L39) | P Q |
| `ReadGame.aligned` | [ReadGame.lean:44](proof/ReadGame.lean#L44) | P Q |
| `ReadGame.noConfusion` | [ReadGame.lean:71](proof/ReadGame.lean#L71) | P C Q |
| `ReadGame.necessity` | [ReadGame.lean:103](proof/ReadGame.lean#L103) | P C Q |
| `ReadGame.single` | [Policy.lean:22](proof/Policy.lean#L22) | P C Q |
| `ReadGame.pick` | [Policy.lean:40](proof/Policy.lean#L40) | P C Q |
| `ReadGame.answer` | [Policy.lean:71](proof/Policy.lean#L71) | P Q |
| `ReadGame.hole` | [Policy.lean:94](proof/Policy.lean#L94) | P Q |
| `ReadGame.finish` | [Policy.lean:109](proof/Policy.lean#L109) | P C Q |
| `ReadGame.budgetIff` | [Policy.lean:126](proof/Policy.lean#L126) | P C Q |
| `ReadGame.lower` | [Fork.lean:12](proof/Fork.lean#L12) | P C Q |
| `ReadGame.forkBound` | [Fork.lean:39](proof/Fork.lean#L39) | P C Q |
| `ReadGame.sharp` | [Fork.lean:43](proof/Fork.lean#L43) | P C Q |
| `Panel.injective` | [RingRead.lean:11](proof/RingRead.lean#L11) | P C Q |
| `Panel.noSlack` | [RingRead.lean:20](proof/RingRead.lean#L20) | P C Q |
| `Panel.ringFork` | [RingRead.lean:29](proof/RingRead.lean#L29) | P C Q |
| `Panel.frontier` | [RingRead.lean:53](proof/RingRead.lean#L53) | P C Q |
| `Panel.size` | [Lift.lean:12](proof/Lift.lean#L12) | P |
| `Panel.member` | [Lift.lean:17](proof/Lift.lean#L17) | P |
| `Panel.separate` | [Lift.lean:32](proof/Lift.lean#L32) | P |
| `Panel.cap` | [Lift.lean:43](proof/Lift.lean#L43) | P Q |
| `Panel.double` | [Lift.lean:64](proof/Lift.lean#L64) | P Q |
| `Panel.wide` | [Lift.lean:87](proof/Lift.lean#L87) | P Q |
| `Panel.fourWitness` | [Lift.lean:97](proof/Lift.lean#L97) | P Q |
| `Panel.contained` | [Array.lean:13](proof/Array.lean#L13) | P Q |
| `Panel.geometry` | [Array.lean:25](proof/Array.lean#L25) | P C Q |
| `Panel.rowWorks` | [Array.lean:44](proof/Array.lean#L44) | P C Q |
| `Panel.separation` | [Array.lean:78](proof/Array.lean#L78) | P C Q |
| `Panel.columnLaw` | [Critical.lean:7](proof/Critical.lean#L7) | P C Q |
| `Panel.identify` | [Critical.lean:47](proof/Critical.lean#L47) | P Q |
| `Panel.tightColumn` | [Critical.lean:57](proof/Critical.lean#L57) | P C Q |
| `Panel.indispensable` | [Critical.lean:72](proof/Critical.lean#L72) | P C Q |
| `Panel.design` | [Critical.lean:85](proof/Critical.lean#L85) | P C Q |
| `Panel.forkSize` | [Economy.lean:8](proof/Economy.lean#L8) | P Q |
| `Panel.insideLine` | [Economy.lean:28](proof/Economy.lean#L28) | P C Q |
| `Panel.plain` | [Economy.lean:39](proof/Economy.lean#L39) | P C Q |
| `Panel.nearPair` | [Economy.lean:57](proof/Economy.lean#L57) | P C Q |
| `Panel.lineGap` | [Economy.lean:83](proof/Economy.lean#L83) | P C Q |
| `Panel.finCap` | [Economy.lean:94](proof/Economy.lean#L94) | P C Q |
| `Panel.economic` | [Economy.lean:113](proof/Economy.lean#L113) | P C Q |
| `ReadGame.forget` | [Static.lean:15](proof/Static.lean#L15) | — |
| `ReadGame.readAll` | [Static.lean:23](proof/Static.lean#L23) | P C Q |
| `ReadGame.fixedIff` | [Static.lean:51](proof/Static.lean#L51) | P C Q |
| `ReadGame.availability` | [Static.lean:54](proof/Static.lean#L54) | P C Q |
| `ReadGame.restricted` | [Static.lean:62](proof/Static.lean#L62) | — |
| `Panel.weightPerm` | [Residue.lean:11](proof/Residue.lean#L11) | P Q |
| `Panel.modDiff` | [Residue.lean:24](proof/Residue.lean#L24) | P Q |
| `Panel.diffMod` | [Residue.lean:32](proof/Residue.lean#L32) | P Q |
| `Panel.pressure` | [Residue.lean:40](proof/Residue.lean#L40) | P C Q |
| `Panel.matchClass` | [Residue.lean:62](proof/Residue.lean#L62) | P C Q |
| `Panel.residueIff` | [Residue.lean:90](proof/Residue.lean#L90) | P C Q |
| `Panel.uniqueHeavy` | [Ceiling.lean:7](proof/Ceiling.lean#L7) | P C Q |
| `Panel.bound` | [Ceiling.lean:25](proof/Ceiling.lean#L25) | P Q |
| `Panel.assigned` | [Ceiling.lean:47](proof/Ceiling.lean#L47) | P Q |
| `Panel.ceiling` | [Ceiling.lean:64](proof/Ceiling.lean#L64) | P C Q |
| `Panel.joint` | [DesignLaw.lean:7](proof/DesignLaw.lean#L7) | P C Q |
| `Panel.fixedGap` | [DesignLaw.lean:14](proof/DesignLaw.lean#L14) | P C Q |
| `Panel.liftBasis` | [DesignLaw.lean:28](proof/DesignLaw.lean#L28) | P |
| `Panel.smallBasis` | [DesignLaw.lean:37](proof/DesignLaw.lean#L37) | P Q |
| `Panel.medium` | [DesignLaw.lean:50](proof/DesignLaw.lean#L50) | P Q |
| `Panel.example240` | [DesignLaw.lean:55](proof/DesignLaw.lean#L55) | P C Q |
| `Limits.everyBit` | [Limits.lean:12](proof/Limits.lean#L12) | P Q |
| `Limits.noConstant` | [Limits.lean:44](proof/Limits.lean#L44) | P C Q |
| `Limits.plainIff` | [Limits.lean:72](proof/Limits.lean#L72) | P C Q |
| `Panel.privatePair` | [NoCopies.lean:15](proof/NoCopies.lean#L15) | P C Q |
| `Panel.minimumWithoutCopies` | [NoCopies.lean:48](proof/NoCopies.lean#L48) | P C Q |
| `Panel.Small.signal` | [NoRepeat.lean:14](proof/NoRepeat.lean#L14) | P C Q |
| `Panel.Small.paired` | [NoRepeat.lean:25](proof/NoRepeat.lean#L25) | P C Q |
| `Panel.Small.bridge` | [NoRepeat.lean:37](proof/NoRepeat.lean#L37) | P Q |
| `Panel.Small.common` | [NoRepeat.lean:48](proof/NoRepeat.lean#L48) | P C Q |
| `Panel.Small.constant` | [NoRepeat.lean:53](proof/NoRepeat.lean#L53) | P C Q |
| `Panel.Small.blocked` | [NoRepeat.lean:70](proof/NoRepeat.lean#L70) | P C Q |
| `Panel.Small.six` | [NoRepeat.lean:94](proof/NoRepeat.lean#L94) | P C Q |
| `Inverse.shift` | [Gate.lean:17](proof/Gate.lean#L17) | P Q |
| `Inverse.discard` | [Gate.lean:25](proof/Gate.lean#L25) | P Q |
| `Inverse.spend` | [Gate.lean:32](proof/Gate.lean#L32) | P Q |
| `Inverse.spent` | [Gate.lean:44](proof/Gate.lean#L44) | P C Q |
| `Inverse.splitSite` | [Gate.lean:51](proof/Gate.lean#L51) | P C Q |
| `Inverse.anySite` | [Gate.lean:60](proof/Gate.lean#L60) | P C Q |
| `Inverse.mono` | [Gate.lean:70](proof/Gate.lean#L70) | P C Q |
| `Inverse.mandatory` | [Gate.lean:88](proof/Gate.lean#L88) | P C Q |
| `Inverse.relax` | [Three.lean:19](proof/Three.lean#L19) | P Q |
| `Inverse.threeStep` | [Three.lean:46](proof/Three.lean#L46) | P Q |
| `Inverse.threeErase` | [Three.lean:62](proof/Three.lean#L62) | P Q |
| `Inverse.threePolicy` | [Three.lean:67](proof/Three.lean#L67) | P C Q |
| `Inverse.threeWin` | [Three.lean:88](proof/Three.lean#L88) | P C Q |
| `Inverse.tripleLaw` | [Three.lean:103](proof/Three.lean#L103) | P C Q |
| `Inverse.erasedLower` | [CoverPair.lean:15](proof/CoverPair.lean#L15) | P C Q |
| `Inverse.necessaryEscape` | [CoverPair.lean:46](proof/CoverPair.lean#L46) | P C Q |
| `Inverse.unpack` | [CoverPair.lean:56](proof/CoverPair.lean#L56) | P Q |
| `Inverse.otherLabel` | [CoverPair.lean:66](proof/CoverPair.lean#L66) | P |
| `Inverse.sumIdentity` | [CoverPair.lean:72](proof/CoverPair.lean#L72) | P Q |
| `Inverse.beginAt` | [Moment.lean:17](proof/Moment.lean#L17) | P Q |
| `Inverse.twoLoss` | [Moment.lean:26](proof/Moment.lean#L26) | P Q |
| `Inverse.moreLoss` | [Moment.lean:30](proof/Moment.lean#L30) | P Q |
| `Inverse.dropOne` | [Moment.lean:37](proof/Moment.lean#L37) | P Q |
| `Inverse.addOne` | [Moment.lean:47](proof/Moment.lean#L47) | P Q |
| `Inverse.reverseUrgent` | [OneLess.lean:8](proof/OneLess.lean#L8) | P Q |
| `Inverse.star` | [OneLess.lean:11](proof/OneLess.lean#L11) | P C Q |
| `Inverse.tension` | [OneLess.lean:28](proof/OneLess.lean#L28) | P C Q |
| `Inverse.leaves` | [OneLess.lean:36](proof/OneLess.lean#L36) | P C Q |
| `Inverse.select` | [OneLess.lean:48](proof/OneLess.lean#L48) | P C Q |
| `Inverse.attain` | [OneLess.lean:93](proof/OneLess.lean#L93) | P C Q |
| `Inverse.oneLess` | [OneLess.lean:108](proof/OneLess.lean#L108) | P C Q |
| `Inverse.spectrum` | [OneLess.lean:115](proof/OneLess.lean#L115) | P C Q |
| `Inverse.sharpIff` | [OneLess.lean:132](proof/OneLess.lean#L132) | P C Q |
| `Inverse.hit` | [Exposure.lean:11](proof/Exposure.lean#L11) | P C Q |
| `Inverse.fail` | [Exposure.lean:12](proof/Exposure.lean#L12) | P C Q |
| `Inverse.atMost` | [Exposure.lean:14](proof/Exposure.lean#L14) | P C Q |
| `Inverse.cut` | [Exposure.lean:20](proof/Exposure.lean#L20) | P C Q |
| `Inverse.obtainSite` | [Exposure.lean:24](proof/Exposure.lean#L24) | P C Q |
| `Inverse.many` | [Exposure.lean:45](proof/Exposure.lean#L45) | P C Q |
| `Inverse.findOther` | [Exposure.lean:67](proof/Exposure.lean#L67) | — |
| `Inverse.fullNecessary` | [Exposure.lean:73](proof/Exposure.lean#L73) | P C Q |
| `Inverse.localNecessary` | [Exposure.lean:83](proof/Exposure.lean#L83) | P C Q |
| `Inverse.harder` | [Last.lean:7](proof/Last.lean#L7) | — |
| `Inverse.meet` | [Last.lean:17](proof/Last.lean#L17) | P C Q |
| `Inverse.remDist` | [Last.lean:33](proof/Last.lean#L33) | P C Q |
| `Inverse.endGame` | [Last.lean:49](proof/Last.lean#L49) | P C Q |
| `Inverse.lastChoice` | [OneFault.lean:7](proof/OneFault.lean#L7) | P C Q |
| `Inverse.secondChoice` | [OneFault.lean:51](proof/OneFault.lean#L51) | P C Q |
| `Inverse.firstReply` | [OneFault.lean:71](proof/OneFault.lean#L71) | P C Q |
| `Inverse.firstChoice` | [OneFault.lean:111](proof/OneFault.lean#L111) | P C Q |
| `Inverse.threeReads` | [OneFault.lean:137](proof/OneFault.lean#L137) | P C Q |
| `Inverse.allOne` | [OneFault.lean:145](proof/OneFault.lean#L145) | P C Q |
| `Blueprint.semantics` | [InverseTree.lean:43](proof/InverseTree.lean#L43) | P C Q |
| `Blueprint.exactDemand` | [InverseTree.lean:92](proof/InverseTree.lean#L92) | P C Q |
| `Blueprint.inverse` | [InverseTree.lean:142](proof/InverseTree.lean#L142) | P C Q |
| `Blueprint.prune` | [Compile.lean:11](proof/Compile.lean#L11) | — |
| `Blueprint.dual` | [Compile.lean:26](proof/Compile.lean#L26) | P C Q |
| `Blueprint.label` | [Compile.lean:56](proof/Compile.lean#L56) | P C Q |
| `Blueprint.removal` | [Compile.lean:69](proof/Compile.lean#L69) | P Q |
| `Blueprint.compile` | [Compile.lean:80](proof/Compile.lean#L80) | P C Q |
| `Blueprint.recover` | [Compile.lean:105](proof/Compile.lean#L105) | P C Q |
| `Blueprint.target` | [Compile.lean:117](proof/Compile.lean#L117) | P C Q |
| `Geometry.singleClass` | [TwoResidues.lean:12](proof/TwoResidues.lean#L12) | P C Q |
| `Geometry.twoPhases` | [TwoResidues.lean:59](proof/TwoResidues.lean#L59) | P C Q |
| `Geometry.weightLE` | [TwoResidues.lean:80](proof/TwoResidues.lean#L80) | — |
| `Geometry.equalFace` | [TwoResidues.lean:86](proof/TwoResidues.lean#L86) | P C Q |
| `Geometry.equivalence` | [TwoResidues.lean:94](proof/TwoResidues.lean#L94) | P C Q |
| `Geometry.realTask` | [RingInverse.lean:7](proof/RingInverse.lean#L7) | P Q |
| `Geometry.notFull` | [RingInverse.lean:11](proof/RingInverse.lean#L11) | P C Q |
| `Geometry.noOpening` | [RingInverse.lean:17](proof/RingInverse.lean#L17) | P C Q |
| `Geometry.fastBand` | [RingInverse.lean:26](proof/RingInverse.lean#L26) | P C Q |
| `Geometry.allDeadlines` | [RingInverse.lean:32](proof/RingInverse.lean#L32) | P C Q |
| `Geometry.installIff` | [RingInverse.lean:43](proof/RingInverse.lean#L43) | P C Q |
| `Geometry.basis9` | [Trade.lean:7](proof/Trade.lean#L7) | P Q |
| `Geometry.budgets3` | [Trade.lean:17](proof/Trade.lean#L17) | P C Q |
| `Geometry.sizeFloor` | [Trade.lean:32](proof/Trade.lean#L32) | P C Q |
| `Geometry.fastFloor` | [Trade.lean:39](proof/Trade.lean#L39) | P C Q |
| `Geometry.mod3` | [Trade.lean:50](proof/Trade.lean#L50) | P Q |
| `Geometry.fastNine` | [Trade.lean:60](proof/Trade.lean#L60) | P Q |
| `Geometry.exchange` | [Trade.lean:71](proof/Trade.lean#L71) | P C Q |
| `Triangular.sameCondition` | [Triad.lean:11](proof/Triad.lean#L11) | P Q |
| `Triangular.init` | [Triad.lean:52](proof/Triad.lean#L52) | P Q |
| `Triangular.charges` | [Triad.lean:62](proof/Triad.lean#L62) | P Q |
| `Triangular.carry` | [Triad.lean:73](proof/Triad.lean#L73) | P Q |
| `Triangular.update` | [Triad.lean:84](proof/Triad.lean#L84) | P Q |
| `Triangular.touch` | [Star.lean:7](proof/Star.lean#L7) | P C Q |
| `Triangular.forcedCosts` | [Star.lean:23](proof/Star.lean#L23) | P C Q |
| `Triangular.chooseBoth` | [Star.lean:31](proof/Star.lean#L31) | P C Q |
| `Triangular.selectSite` | [Star.lean:78](proof/Star.lean#L78) | P C Q |
| `Triangular.finish` | [Star.lean:106](proof/Star.lean#L106) | P C Q |
| `Triangular.counter` | [ExactCost.lean:10](proof/ExactCost.lean#L10) | P C Q |
| `Triangular.forced` | [ExactCost.lean:59](proof/ExactCost.lean#L59) | P C Q |
| `Triangular.exactCost` | [ExactCost.lean:69](proof/ExactCost.lean#L69) | P C Q |
| `Triangular.endpoint` | [ExactCost.lean:74](proof/ExactCost.lean#L74) | P C Q |
| `Triangular.threeDistances` | [Distances.lean:7](proof/Distances.lean#L7) | P C Q |
| `Triangular.reduction` | [Distances.lean:35](proof/Distances.lean#L35) | P C Q |
| `Triangular.deadlineIff` | [Distances.lean:47](proof/Distances.lean#L47) | P C Q |
| `Triangular.synthesize` | [Distances.lean:53](proof/Distances.lean#L53) | P C Q |
| `Inverse.cleanFirst` | [Frontier.lean:7](proof/Frontier.lean#L7) | P C Q |
| `Inverse.allClean` | [Frontier.lean:17](proof/Frontier.lean#L17) | P C Q |
| `Inverse.inverseOne` | [Frontier.lean:37](proof/Frontier.lean#L37) | P C Q |
| `Examples.mixed` | [Frontier.lean:63](proof/Frontier.lean#L63) | P Q |
| `Examples.weaker` | [Frontier.lean:72](proof/Frontier.lean#L72) | P Q |
| `Examples.passDistance` | [Frontier.lean:78](proof/Frontier.lean#L78) | — |
| `Examples.hardFive` | [Frontier.lean:83](proof/Frontier.lean#L83) | P C Q |
| `Examples.easyFour` | [Frontier.lean:92](proof/Frontier.lean#L92) | P C Q |
| `Reduction.agree` | [Reduction.lean:34](proof/Reduction.lean#L34) | P |
| `Reduction.start` | [Reduction.lean:45](proof/Reduction.lean#L45) | P |
| `Reduction.existsWord` | [Reduction.lean:55](proof/Reduction.lean#L55) | P Q |
| `Reduction.terminal` | [Reduction.lean:72](proof/Reduction.lean#L72) | P Q |
| `Reduction.update` | [Reduction.lean:82](proof/Reduction.lean#L82) | P C Q |
| `Reduction.emptyErase` | [Reduction.lean:120](proof/Reduction.lean#L120) | P Q |
| `Reduction.preservation` | [Reduction.lean:132](proof/Reduction.lean#L132) | P C Q |
| `Reduction.toDFEP` | [Reduction.lean:154](proof/Reduction.lean#L154) | P C Q |
| `Depth.singletons` | [Rivals.lean:23](proof/Rivals.lean#L23) | P C Q |
| `Depth.supports` | [Rivals.lean:35](proof/Rivals.lean#L35) | P C Q |
| `Depth.updateTotal` | [Rivals.lean:53](proof/Rivals.lean#L53) | P Q |
| `Depth.constant` | [Rivals.lean:67](proof/Rivals.lean#L67) | P Q |
| `Depth.survives` | [Rivals.lean:75](proof/Rivals.lean#L75) | P C Q |
| `Depth.zeroCharge` | [Rivals.lean:90](proof/Rivals.lean#L90) | P Q |
| `Depth.hitCharge` | [Rivals.lean:94](proof/Rivals.lean#L94) | P Q |
| `Depth.fullCharge` | [Rivals.lean:110](proof/Rivals.lean#L110) | P Q |
| `Depth.soloCharge` | [Rivals.lean:115](proof/Rivals.lean#L115) | P C Q |
| `Depth.sustain` | [TailLower.lean:9](proof/TailLower.lean#L9) | P Q |
| `Depth.stalled` | [TailLower.lean:15](proof/TailLower.lean#L15) | P C Q |
| `Depth.necessary` | [TailLower.lean:69](proof/TailLower.lean#L69) | P C Q |
| `Depth.toll` | [Bank.lean:9](proof/Bank.lean#L9) | P C Q |
| `Depth.bankInit` | [Bank.lean:55](proof/Bank.lean#L55) | P C Q |
| `Depth.bankStep` | [Bank.lean:63](proof/Bank.lean#L63) | P C Q |
| `Depth.bankHole` | [Bank.lean:78](proof/Bank.lean#L78) | P C Q |
| `Depth.crowd` | [Bank.lean:91](proof/Bank.lean#L91) | P C Q |
| `Depth.balance` | [Rectangle.lean:27](proof/Rectangle.lean#L27) | P C Q |
| `Depth.spendSlot` | [Rectangle.lean:50](proof/Rectangle.lean#L50) | P C Q |
| `Depth.plusSlot` | [Rectangle.lean:81](proof/Rectangle.lean#L81) | P C Q |
| `Depth.usable` | [Rectangle.lean:100](proof/Rectangle.lean#L100) | P C Q |
| `Depth.jamLoses` | [BoundaryLower.lean:7](proof/BoundaryLower.lean#L7) | P C Q |
| `Depth.noJam` | [BoundaryLower.lean:48](proof/BoundaryLower.lean#L48) | P C Q |
| `Depth.cross` | [BoundaryLower.lean:54](proof/BoundaryLower.lean#L54) | P C Q |
| `Depth.shieldStart` | [BoundaryUpper.lean:15](proof/BoundaryUpper.lean#L15) | P C Q |
| `Depth.shieldHole` | [BoundaryUpper.lean:25](proof/BoundaryUpper.lean#L25) | P C Q |
| `Depth.pattern` | [BoundaryUpper.lean:34](proof/BoundaryUpper.lean#L34) | P C Q |
| `Depth.shieldStep` | [BoundaryUpper.lean:67](proof/BoundaryUpper.lean#L67) | P C Q |
| `Depth.flipEdge` | [AllDepth.lean:8](proof/AllDepth.lean#L8) | P Q |
| `Depth.representative` | [AllDepth.lean:14](proof/AllDepth.lean#L14) | P C Q |
| `Depth.singleCut` | [AllDepth.lean:45](proof/AllDepth.lean#L45) | P C Q |
| `Depth.cutAll` | [AllDepth.lean:62](proof/AllDepth.lean#L62) | P C Q |
| `Depth.select` | [AllDepth.lean:81](proof/AllDepth.lean#L81) | P C Q |
| `Depth.run` | [AllDepth.lean:105](proof/AllDepth.lean#L105) | P C Q |
| `Depth.allSlack` | [AllDepth.lean:129](proof/AllDepth.lean#L129) | P C Q |
| `Depth.allBudgets` | [AllDepth.lean:139](proof/AllDepth.lean#L139) | P C Q |
| `Depth.feeIff` | [Price.lean:11](proof/Price.lean#L11) | P C Q |
| `Depth.feeCap` | [Price.lean:17](proof/Price.lean#L17) | P C Q |
| `Depth.priceForm` | [Price.lean:31](proof/Price.lean#L31) | P C Q |
| `Depth.top` | [Price.lean:60](proof/Price.lean#L60) | P C Q |
| `Depth.increase` | [Price.lean:64](proof/Price.lean#L64) | P C Q |
| `Depth.existsFee` | [Price.lean:73](proof/Price.lean#L73) | P C Q |
| `Depth.optimum` | [Price.lean:79](proof/Price.lean#L79) | P C Q |
| `Depth.globalLaw` | [Price.lean:90](proof/Price.lean#L90) | P C Q |
| `Depth.inverse` | [Price.lean:96](proof/Price.lean#L96) | P C Q |
| `Depth.monoCount` | [Histogram.lean:8](proof/Histogram.lean#L8) | P C Q |
| `Depth.paid` | [Histogram.lean:21](proof/Histogram.lean#L21) | P C Q |
| `Depth.noShared` | [Histogram.lean:38](proof/Histogram.lean#L38) | P C Q |
| `Depth.countMatches` | [Histogram.lean:54](proof/Histogram.lean#L54) | P C Q |
| `Depth.hist` | [Histogram.lean:67](proof/Histogram.lean#L67) | P C Q |
| `Depth.matchLaw` | [MatchingDepth.lean:13](proof/MatchingDepth.lean#L13) | P C Q |
| `Depth.compressed` | [MatchingDepth.lean:44](proof/MatchingDepth.lean#L44) | P C Q |
| `Depth.oldOpening` | [MatchingDepth.lean:58](proof/MatchingDepth.lean#L58) | P C Q |
| `Depth.oldTriples` | [MatchingDepth.lean:65](proof/MatchingDepth.lean#L65) | P C Q |
| `Depth.simple` | [ResiduePrice.lean:12](proof/ResiduePrice.lean#L12) | P C Q |
| `Depth.shrink` | [ResiduePrice.lean:43](proof/ResiduePrice.lean#L43) | P C Q |
| `Depth.extension` | [ResiduePrice.lean:57](proof/ResiduePrice.lean#L57) | P C Q |
| `RingPrice.exactSpread` | [ResiduePrice.lean:87](proof/ResiduePrice.lean#L87) | P C Q |
| `RingPrice.law` | [ResiduePrice.lean:129](proof/ResiduePrice.lean#L129) | P C Q |
| `Rounds.stage` | [Rounds.lean:14](proof/Rounds.lean#L14) | P C Q |
| `Rounds.honest` | [Rounds.lean:24](proof/Rounds.lean#L24) | P |
| `Rounds.scheduleIff` | [Rounds.lean:62](proof/Rounds.lean#L62) | P C Q |
| `Rounds.contractIff` | [Rounds.lean:88](proof/Rounds.lean#L88) | P |
| `Rounds.invariant` | [Rounds.lean:103](proof/Rounds.lean#L103) | P |
| `Rounds.exactGate` | [Rounds.lean:115](proof/Rounds.lean#L115) | P C Q |
| `Rounds.known` | [Version.lean:14](proof/Version.lean#L14) | P C Q |
| `Rounds.unsignaled` | [Version.lean:51](proof/Version.lean#L51) | P C Q |
| `Rounds.viable` | [Version.lean:69](proof/Version.lean#L69) | P C Q |
| `Rounds.bypassBoundary` | [Version.lean:81](proof/Version.lean#L81) | — |
| `Rounds.vetoIff` | [Version.lean:90](proof/Version.lean#L90) | P C Q |
| `RingPrice.twoCount` | [PriceThree.lean:7](proof/PriceThree.lean#L7) | P C Q |
| `RingPrice.firstCount` | [PriceThree.lean:21](proof/PriceThree.lean#L21) | P C Q |
| `RingPrice.tri` | [PriceThree.lean:35](proof/PriceThree.lean#L35) | P C Q |
| `RingPrice.concrete` | [PriceThree.lean:71](proof/PriceThree.lean#L71) | P C Q |
| `RingPrice.basis27` | [PriceThree.lean:94](proof/PriceThree.lean#L94) | P Q |
| `RingPrice.exactTwelve` | [PriceThree.lean:103](proof/PriceThree.lean#L103) | P C Q |
| `RingPrice.milestones` | [PriceThree.lean:130](proof/PriceThree.lean#L130) | P C Q |
| `Depth.universalLower` | [LimitsAll.lean:8](proof/LimitsAll.lean#L8) | P C Q |
| `Depth.constantLabel` | [LimitsAll.lean:19](proof/LimitsAll.lean#L19) | P C Q |
| `Depth.interval` | [LimitsAll.lean:27](proof/LimitsAll.lean#L27) | P C Q |
| `Depth.allTables` | [LimitsAll.lean:43](proof/LimitsAll.lean#L43) | P C Q |
| `Depth.wideFailure` | [LimitsAll.lean:57](proof/LimitsAll.lean#L57) | P C Q |
| `Depth.splitCounts` | [Statistics.lean:11](proof/Statistics.lean#L11) | P C Q |
| `Depth.statistic` | [Statistics.lean:47](proof/Statistics.lean#L47) | P C Q |
| `Depth.positive` | [Statistics.lean:56](proof/Statistics.lean#L56) | P C Q |
| `Depth.policy` | [Statistics.lean:74](proof/Statistics.lean#L74) | P C Q |
| `Mutable.extendsRun` | [LivePort.lean:40](proof/LivePort.lean#L40) | — |
| `Mutable.atLeaf` | [LivePort.lean:48](proof/LivePort.lean#L48) | — |
| `Mutable.atRead` | [LivePort.lean:54](proof/LivePort.lean#L54) | — |
| `Mutable.cutIff` | [LivePort.lean:72](proof/LivePort.lean#L72) | P C Q |
| `Mutable.landIff` | [LivePort.lean:93](proof/LivePort.lean#L93) | P C |
| `Mutable.populated` | [LivePort.lean:112](proof/LivePort.lean#L112) | — |
| `Mutable.sameFit` | [KernelM.lean:23](proof/KernelM.lean#L23) | — |
| `Mutable.stepIff` | [KernelM.lean:35](proof/KernelM.lean#L35) | P C Q |
| `Mutable.preIff` | [KernelM.lean:63](proof/KernelM.lean#L63) | P C Q |
| `Mutable.continues` | [KernelM.lean:67](proof/KernelM.lean#L67) | — |
| `Mutable.structureIff` | [KernelM.lean:87](proof/KernelM.lean#L87) | P C Q |
| `Mutable.enlarge` | [KernelM.lean:111](proof/KernelM.lean#L111) | P C Q |
| `Mutable.unfoldKernel` | [KernelM.lean:116](proof/KernelM.lean#L116) | P C Q |
| `Mutable.allChanges` | [EnvelopeM.lean:18](proof/EnvelopeM.lean#L18) | — |
| `Mutable.freeSwitch` | [EnvelopeM.lean:34](proof/EnvelopeM.lean#L34) | P C Q |
| `Mutable.maximal` | [EnvelopeM.lean:39](proof/EnvelopeM.lean#L39) | P C Q |
| `Mutable.offerIff` | [EnvelopeM.lean:53](proof/EnvelopeM.lean#L53) | P C Q |
| `Mutable.noUnrestricted` | [EnvelopeM.lean:63](proof/EnvelopeM.lean#L63) | P |
| `Mutable.downward` | [EnvelopeM.lean:77](proof/EnvelopeM.lean#L77) | P C Q |
| `Mutable.boundedTest` | [EnvelopeM.lean:82](proof/EnvelopeM.lean#L82) | P C Q |
| `Mutable.stable` | [EnvelopeM.lean:87](proof/EnvelopeM.lean#L87) | P C Q |
| `Mutable.clash` | [EnvelopeM.lean:93](proof/EnvelopeM.lean#L93) | — |
| `Mutable.matchNeed` | [JointM.lean:24](proof/JointM.lean#L24) | P C Q |
| `Mutable.preDemand` | [JointM.lean:71](proof/JointM.lean#L71) | P C Q |
| `Mutable.reverseDesign` | [JointM.lean:82](proof/JointM.lean#L82) | P C Q |
| `Mutable.exactCost` | [JointM.lean:107](proof/JointM.lean#L107) | P C Q |
| `SwitchLab.roundtrip` | [SwitchM.lean:21](proof/SwitchM.lean#L21) | P |
| `SwitchLab.mustMatch` | [SwitchM.lean:56](proof/SwitchM.lean#L56) | P C Q |
| `SwitchLab.silentTail` | [SwitchM.lean:75](proof/SwitchM.lean#L75) | — |
| `SwitchLab.sameTail` | [SwitchM.lean:82](proof/SwitchM.lean#L82) | — |
| `SwitchLab.collapse` | [SwitchM.lean:88](proof/SwitchM.lean#L88) | Q |
| `SwitchLab.needPair` | [SwitchM.lean:102](proof/SwitchM.lean#L102) | P C Q |
| `SwitchLab.goodPair` | [SwitchM.lean:125](proof/SwitchM.lean#L125) | P Q |
| `SwitchLab.jointPrice` | [SwitchM.lean:148](proof/SwitchM.lean#L148) | P C Q |
| `SwitchLab.actualMove` | [SwitchM.lean:158](proof/SwitchM.lean#L158) | P |
| `SwitchLab.grows` | [SwitchM.lean:168](proof/SwitchM.lean#L168) | P |
| `SwitchLab.separate` | [SwitchM.lean:178](proof/SwitchM.lean#L178) | P |
| `CommonGraph.slots` | [CommonM.lean:12](proof/CommonM.lean#L12) | P C Q |
| `CommonGraph.common` | [CommonM.lean:49](proof/CommonM.lean#L49) | P C Q |
| `CommonGraph.priceGraph` | [CommonM.lean:68](proof/CommonM.lean#L68) | P C Q |
| `CommonGraph.allCosts` | [CommonM.lean:85](proof/CommonM.lean#L85) | P C Q |
| `Fuse.exactPair` | [ReadFuse.lean:37](proof/ReadFuse.lean#L37) | — |
| `Fuse.lower` | [ReadFuse.lean:47](proof/ReadFuse.lean#L47) | P C Q |
| `Fuse.build` | [ReadFuse.lean:81](proof/ReadFuse.lean#L81) | P Q |
| `Fuse.exactDepth` | [ReadFuse.lean:104](proof/ReadFuse.lean#L104) | P C Q |
| `Fuse.singleCost` | [ReadFuse.lean:132](proof/ReadFuse.lean#L132) | — |
| `Mutable.Adapter.runBack` | [TransportM.lean:38](proof/TransportM.lean#L38) | — |
| `Mutable.Adapter.postBack` | [TransportM.lean:53](proof/TransportM.lean#L53) | — |
| `Mutable.Adapter.within` | [TransportM.lean:59](proof/TransportM.lean#L59) | P C Q |
| `Mutable.Adapter.transport` | [TransportM.lean:81](proof/TransportM.lean#L81) | P C Q |
| `Mutable.Adapter.carries` | [TransportM.lean:104](proof/TransportM.lean#L104) | P C Q |
| `Mutable.Adapter.permit` | [TransportM.lean:110](proof/TransportM.lean#L110) | P C Q |
| `Mutable.cardinal` | [FiniteM.lean:8](proof/FiniteM.lean#L8) | P C Q |
| `Mutable.dropOne` | [FiniteM.lean:16](proof/FiniteM.lean#L16) | P C Q |
| `Mutable.finiteKernel` | [FiniteM.lean:33](proof/FiniteM.lean#L33) | P C Q |
| `Mutable.finiteLoss` | [FiniteM.lean:75](proof/FiniteM.lean#L75) | P C Q |
| `Trip.margin` | [TripM.lean:31](proof/TripM.lean#L31) | P C Q |
| `Trip.correspondence` | [TripM.lean:50](proof/TripM.lean#L50) | P C Q |
| `Trip.vetoIff` | [TripM.lean:59](proof/TripM.lean#L59) | P C Q |
| `Trip.terminalIff` | [TripM.lean:64](proof/TripM.lean#L64) | P C Q |
| `Trip.critical` | [TripM.lean:94](proof/TripM.lean#L94) | P C Q |
| `Mutable.upward` | [HitM.lean:8](proof/HitM.lean#L8) | P C Q |
| `Mutable.dualFamily` | [HitM.lean:21](proof/HitM.lean#L21) | P C Q |
| `Incidence.reachesAll` | [HitM.lean:60](proof/HitM.lean#L60) | P C Q |
| `Incidence.first` | [HitM.lean:64](proof/HitM.lean#L64) | P C Q |
| `Incidence.row` | [HitM.lean:94](proof/HitM.lean#L94) | P C Q |
| `Incidence.realization` | [HitM.lean:108](proof/HitM.lean#L108) | P C Q |
