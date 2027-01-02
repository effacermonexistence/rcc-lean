# Integrated proof index · 917

[English](README.md) · [한국어](REPORT.ko.md) · [All dependencies](chain-axioms.log) · [Types](evidence/types.log)

## 118 additions

| Name | Local source | Reported axioms |
|---|---|---|
| `TraceBudget.single` | [Ceiling.lean:19](proof/Ceiling.lean#L19) | — |
| `TraceBudget.cat` | [Ceiling.lean:22](proof/Ceiling.lean#L22) | — |
| `TraceBudget.next` | [Ceiling.lean:27](proof/Ceiling.lean#L27) | — |
| `TraceBudget.sumBound` | [Ceiling.lean:31](proof/Ceiling.lean#L31) | propext, Quot.sound |
| `TraceBudget.sound` | [Ceiling.lean:40](proof/Ceiling.lean#L40) | propext, Quot.sound |
| `TraceBudget.attainable` | [Ceiling.lean:45](proof/Ceiling.lean#L45) | propext, Classical.choice, Quot.sound |
| `TraceBudget.sharpPotential` | [Ceiling.lean:61](proof/Ceiling.lean#L61) | propext, Classical.choice, Quot.sound |
| `TraceBudget.capIff` | [Ceiling.lean:81](proof/Ceiling.lean#L81) | propext, Classical.choice, Quot.sound |
| `TraceBudget.finiteIff` | [Ceiling.lean:91](proof/Ceiling.lean#L91) | propext, Classical.choice, Quot.sound |
| `TraceBudget.profitableReturn` | [Ceiling.lean:99](proof/Ceiling.lean#L99) | propext, Classical.choice, Quot.sound |
| `TraceBudget.climb` | [Ceiling.lean:108](proof/Ceiling.lean#L108) | propext, Quot.sound |
| `TraceBudget.noCeiling` | [Ceiling.lean:116](proof/Ceiling.lean#L116) | propext, Quot.sound |
| `TraceBudget.motion` | [Ceiling.lean:121](proof/Ceiling.lean#L121) | propext, Quot.sound |
| `TraceBudget.transfer` | [Intervention.lean:9](proof/Intervention.lean#L9) | — |
| `TraceBudget.expansionRefines` | [Intervention.lean:28](proof/Intervention.lean#L28) | propext, Quot.sound |
| `TraceBudget.runsForever` | [Intervention.lean:35](proof/Intervention.lean#L35) | — |
| `TraceBudget.replay` | [Intervention.lean:38](proof/Intervention.lean#L38) | — |
| `TraceBudget.unchanged` | [Intervention.lean:46](proof/Intervention.lean#L46) | propext, Quot.sound |
| `PairCost.scripts` | [Intervention.lean:75](proof/Intervention.lean#L75) | — |
| `PairCost.scriptWitness` | [Intervention.lean:83](proof/Intervention.lean#L83) | propext |
| `PairCost.exactIff` | [Intervention.lean:95](proof/Intervention.lean#L95) | propext, Classical.choice, Quot.sound |
| `PairCost.independent` | [Intervention.lean:109](proof/Intervention.lean#L109) | propext, Classical.choice, Quot.sound |
| `PairCost.reusable` | [Intervention.lean:115](proof/Intervention.lean#L115) | propext, Classical.choice, Quot.sound |
| `Lineage.add` | [Lineage.lean:32](proof/Lineage.lean#L32) | propext |
| `Lineage.totalMono` | [Lineage.lean:38](proof/Lineage.lean#L38) | propext |
| `Lineage.credit` | [Lineage.lean:45](proof/Lineage.lean#L45) | propext, Quot.sound |
| `Lineage.bestGe` | [Lineage.lean:49](proof/Lineage.lean#L49) | propext |
| `Lineage.chosen` | [Lineage.lean:60](proof/Lineage.lean#L60) | propext, Quot.sound |
| `Lineage.inc` | [Lineage.lean:72](proof/Lineage.lean#L72) | propext, Quot.sound |
| `Lineage.earns` | [Lineage.lean:83](proof/Lineage.lean#L83) | propext |
| `Lineage.finiteHeight` | [Lineage.lean:89](proof/Lineage.lean#L89) | propext, Quot.sound |
| `Lineage.keep` | [Lineage.lean:104](proof/Lineage.lean#L104) | propext |
| `Lineage.sumWitness` | [Lineage.lean:115](proof/Lineage.lean#L115) | propext |
| `Lineage.realize` | [Lineage.lean:127](proof/Lineage.lean#L127) | propext, Quot.sound |
| `Lineage.depthIff` | [Lineage.lean:141](proof/Lineage.lean#L141) | propext, Quot.sound |
| `Lineage.soundPrices` | [Lineage.lean:151](proof/Lineage.lean#L151) | propext, Quot.sound |
| `Lineage.older` | [Cutoff.lean:9](proof/Cutoff.lean#L9) | propext, Quot.sound |
| `Lineage.spent` | [Cutoff.lean:12](proof/Cutoff.lean#L12) | propext |
| `Lineage.inSeed` | [Cutoff.lean:18](proof/Cutoff.lean#L18) | — |
| `Lineage.saturates` | [Cutoff.lean:20](proof/Cutoff.lean#L20) | propext, Classical.choice, Quot.sound |
| `Lineage.raises` | [Cutoff.lean:37](proof/Cutoff.lean#L37) | propext, Quot.sound |
| `Lineage.predecessor` | [Cutoff.lean:47](proof/Cutoff.lean#L47) | propext, Classical.choice, Quot.sound |
| `Lineage.lengthBound` | [Cutoff.lean:76](proof/Cutoff.lean#L76) | propext, Classical.choice, Quot.sound |
| `Lineage.cutoff` | [Cutoff.lean:95](proof/Cutoff.lean#L95) | propext, Classical.choice, Quot.sound |
| `Lineage.testIff` | [Cutoff.lean:110](proof/Cutoff.lean#L110) | propext, Classical.choice, Quot.sound |
| `Lineage.exactBudget` | [Cutoff.lean:117](proof/Cutoff.lean#L117) | propext, Classical.choice, Quot.sound |
| `Lineage.tightIff` | [Cutoff.lean:123](proof/Cutoff.lean#L123) | propext, Classical.choice, Quot.sound |
| `Lineage.unbounded` | [Cutoff.lean:130](proof/Cutoff.lean#L130) | propext, Classical.choice, Quot.sound |
| `Lineage.localIff` | [InverseCap.lean:8](proof/InverseCap.lean#L8) | propext, Classical.choice, Quot.sound |
| `Lineage.policyIff` | [InverseCap.lean:46](proof/InverseCap.lean#L46) | propext, Classical.choice, Quot.sound |
| `Lineage.guardSound` | [InverseCap.lean:69](proof/InverseCap.lean#L69) | propext, Quot.sound |
| `Lineage.includes` | [InverseCap.lean:75](proof/InverseCap.lean#L75) | propext |
| `Competing.each` | [InverseCap.lean:92](proof/InverseCap.lean#L92) | propext, Classical.choice, Quot.sound |
| `Competing.switching` | [InverseCap.lean:106](proof/InverseCap.lean#L106) | propext, Classical.choice, Quot.sound |
| `Coupling.spend` | [Consequence.lean:17](proof/Consequence.lean#L17) | — |
| `Coupling.specialize` | [Consequence.lean:26](proof/Consequence.lean#L26) | propext, Classical.choice, Quot.sound |
| `Coupling.sizeIff` | [Consequence.lean:37](proof/Consequence.lean#L37) | propext, Classical.choice, Quot.sound |
| `Coupling.leastDomains` | [Consequence.lean:62](proof/Consequence.lean#L62) | propext, Classical.choice, Quot.sound |
| `Coupling.finiteHardware` | [Consequence.lean:74](proof/Consequence.lean#L74) | propext, Classical.choice, Quot.sound |
| `Coupling.sufficient` | [Consequence.lean:89](proof/Consequence.lean#L89) | propext, Quot.sound |
| `Workshop.computed` | [Workshop.lean:21](proof/Workshop.lean#L21) | — |
| `Workshop.table` | [Workshop.lean:24](proof/Workshop.lean#L24) | propext |
| `Workshop.localCheck` | [Workshop.lean:26](proof/Workshop.lean#L26) | — |
| `Workshop.passes` | [Workshop.lean:29](proof/Workshop.lean#L29) | propext |
| `Workshop.derived` | [Workshop.lean:34](proof/Workshop.lean#L34) | propext, Classical.choice, Quot.sound |
| `Workshop.four` | [Workshop.lean:38](proof/Workshop.lean#L38) | propext, Classical.choice, Quot.sound |
| `Workshop.two` | [Workshop.lean:42](proof/Workshop.lean#L42) | propext, Classical.choice, Quot.sound |
| `Workshop.domains` | [Workshop.lean:46](proof/Workshop.lean#L46) | propext, Classical.choice, Quot.sound |
| `Workshop.circuit` | [Workshop.lean:50](proof/Workshop.lean#L50) | propext, Classical.choice, Quot.sound |
| `Workshop.previousBoard` | [Workshop.lean:58](proof/Workshop.lean#L58) | propext, Classical.choice, Quot.sound |
| `Workshop.repurpose` | [Workshop.lean:71](proof/Workshop.lean#L71) | propext, Classical.choice, Quot.sound |
| `Workshop.losesEveryFiniteBoard` | [Workshop.lean:84](proof/Workshop.lean#L84) | propext, Classical.choice, Quot.sound |
| `Workshop.spec` | [Workshop.lean:99](proof/Workshop.lean#L99) | propext |
| `Workshop.growth` | [Workshop.lean:102](proof/Workshop.lean#L102) | propext, Classical.choice, Quot.sound |
| `Workshop.beyond` | [Workshop.lean:106](proof/Workshop.lean#L106) | propext, Classical.choice, Quot.sound |
| `Workshop.simultaneously` | [Workshop.lean:113](proof/Workshop.lean#L113) | propext, Classical.choice, Quot.sound |
| `TraceBudget.backwards` | [FiniteFlow.lean:22](proof/FiniteFlow.lean#L22) | — |
| `TraceBudget.weakenItem` | [FiniteFlow.lean:26](proof/FiniteFlow.lean#L26) | propext, Classical.choice, Quot.sound |
| `TraceBudget.shrink` | [FiniteFlow.lean:32](proof/FiniteFlow.lean#L32) | propext, Classical.choice, Quot.sound |
| `TraceBudget.departure` | [FiniteFlow.lean:37](proof/FiniteFlow.lean#L37) | propext, Classical.choice, Quot.sound |
| `TraceBudget.noPositive` | [FiniteFlow.lean:55](proof/FiniteFlow.lean#L55) | propext, Classical.choice, Quot.sound |
| `TraceBudget.tableIff` | [FiniteFlow.lean:62](proof/FiniteFlow.lean#L62) | propext, Classical.choice, Quot.sound |
| `TraceBudget.redOnly` | [FiniteFlow.lean:75](proof/FiniteFlow.lean#L75) | propext, Classical.choice, Quot.sound |
| `TraceBudget.blueOnly` | [FiniteFlow.lean:81](proof/FiniteFlow.lean#L81) | propext, Classical.choice, Quot.sound |
| `TraceBudget.pooled` | [FiniteFlow.lean:87](proof/FiniteFlow.lean#L87) | propext, Classical.choice, Quot.sound |
| `Workshop.accelerating` | [FiniteFlow.lean:96](proof/FiniteFlow.lean#L96) | propext, Classical.choice, Quot.sound |
| `TraceBudget.liftWalk` | [ExposureCap.lean:14](proof/ExposureCap.lean#L14) | — |
| `TraceBudget.collectIff` | [ExposureCap.lean:20](proof/ExposureCap.lean#L20) | propext, Quot.sound |
| `TraceBudget.reserveIff` | [ExposureCap.lean:47](proof/ExposureCap.lean#L47) | propext, Classical.choice, Quot.sound |
| `TraceBudget.peakOnly` | [ExposureCap.lean:66](proof/ExposureCap.lean#L66) | propext, Classical.choice, Quot.sound |
| `TraceBudget.repeated` | [ExposureCap.lean:70](proof/ExposureCap.lean#L70) | propext, Classical.choice, Quot.sound |
| `ArbitraryCore.projects` | [ArbitraryCore.lean:18](proof/ArbitraryCore.lean#L18) | propext, Quot.sound |
| `ArbitraryCore.allowed` | [ArbitraryCore.lean:37](proof/ArbitraryCore.lean#L37) | propext, Classical.choice, Quot.sound |
| `ArbitraryCore.scripts` | [ArbitraryCore.lean:46](proof/ArbitraryCore.lean#L46) | propext, Classical.choice, Quot.sound |
| `ArbitraryCore.exact` | [ArbitraryCore.lean:55](proof/ArbitraryCore.lean#L55) | propext, Classical.choice, Quot.sound |
| `ArbitraryCore.criterion` | [ArbitraryCore.lean:62](proof/ArbitraryCore.lean#L62) | propext, Classical.choice, Quot.sound |
| `ArbitraryCore.forMenus` | [ArbitraryCore.lean:65](proof/ArbitraryCore.lean#L65) | propext, Classical.choice, Quot.sound |
| `Workshop.uniformAuthority` | [ArbitraryCore.lean:73](proof/ArbitraryCore.lean#L73) | propext, Classical.choice, Quot.sound |
| `Workshop.obey` | [ArbitraryCore.lean:88](proof/ArbitraryCore.lean#L88) | propext, Classical.choice, Quot.sound |
| `Workshop.invariantOutput` | [ArbitraryCore.lean:94](proof/ArbitraryCore.lean#L94) | propext, Classical.choice, Quot.sound |
| `Workshop.traceMatch` | [ArbitraryCore.lean:97](proof/ArbitraryCore.lean#L97) | propext, Classical.choice, Quot.sound |
| `TraceBudget.ceilingTransfers` | [ScopeGrowth.lean:12](proof/ScopeGrowth.lean#L12) | — |
| `TraceBudget.sharpTransfer` | [ScopeGrowth.lean:18](proof/ScopeGrowth.lean#L18) | — |
| `TraceBudget.notUnrestricted` | [ScopeGrowth.lean:24](proof/ScopeGrowth.lean#L24) | propext, Classical.choice, Quot.sound |
| `TraceBudget.localConservation` | [ScopeGrowth.lean:35](proof/ScopeGrowth.lean#L35) | propext, Quot.sound |
| `Workshop.oneLeaf` | [ScopeGrowth.lean:43](proof/ScopeGrowth.lean#L43) | propext, Quot.sound |
| `Workshop.rootConservation` | [ScopeGrowth.lean:46](proof/ScopeGrowth.lean#L46) | propext, Quot.sound |
| `Workshop.independentGrowth` | [ScopeGrowth.lean:59](proof/ScopeGrowth.lean#L59) | propext, Quot.sound |
| `Workshop.rich` | [ScopeGrowth.lean:70](proof/ScopeGrowth.lean#L70) | propext, Classical.choice, Quot.sound |
| `Workshop.newRootBreaks` | [ScopeGrowth.lean:80](proof/ScopeGrowth.lean#L80) | propext, Classical.choice, Quot.sound |
| `TrialCost.maximumPath` | [TrialCost.lean:6](proof/TrialCost.lean#L6) | propext, Quot.sound |
| `TrialCost.omissionPath` | [TrialCost.lean:16](proof/TrialCost.lean#L16) | propext, Quot.sound |
| `TrialCost.racePath` | [TrialCost.lean:22](proof/TrialCost.lean#L22) | propext, Quot.sound |
| `TrialCost.alternatePath` | [TrialCost.lean:32](proof/TrialCost.lean#L32) | propext, Quot.sound |
| `TrialCost.recorded5` | [TrialCost.lean:40](proof/TrialCost.lean#L40) | — |
| `TrialCost.recorded7` | [TrialCost.lean:43](proof/TrialCost.lean#L43) | — |
| `TrialCost.handoff` | [TrialCost.lean:47](proof/TrialCost.lean#L47) | — |
| `TrialCost.joint` | [TrialCost.lean:50](proof/TrialCost.lean#L50) | propext, Classical.choice, Quot.sound |

## Full source order

1–799 inherited. 800–917 added here. Short names are local to each namespace.

| # | Statement |
|---:|---|
| 1 | [noUniformGuarantee](FullChain.lean#L25) |
| 2 | [someTaskCannotBeGuaranteed](FullChain.lean#L41) |
| 3 | [exactCriterion](FullChain.lean#L56) |
| 4 | [partialAccessCanStillBeExact](FullChain.lean#L101) |
| 5 | [hiddenTargetCannotBeGuaranteed](FullChain.lean#L110) |
| 6 | [row_balance](FullChain.lean#L141) |
| 7 | [threshold](FullChain.lean#L150) |
| 8 | [critical](FullChain.lean#L180) |
| 9 | [supercritical](FullChain.lean#L189) |
| 10 | [common_factor](FullChain.lean#L198) |
| 11 | [row_bound](FullChain.lean#L227) |
| 12 | [iterate_bound](FullChain.lean#L238) |
| 13 | [transient](FullChain.lean#L253) |
| 14 | [decaying_direction](FullChain.lean#L264) |
| 15 | [suffix_eq](FullChain.lean#L298) |
| 16 | [necessary](FullChain.lean#L306) |
| 17 | [reboot_iff](FullChain.lean#L315) |
| 18 | [reboot_local_iff](FullChain.lean#L326) |
| 19 | [additive_collision](FullChain.lean#L337) |
| 20 | [insufficient_present](FullChain.lean#L345) |
| 21 | [fixed_anchor_fails](FullChain.lean#L356) |
| 22 | [unit_phase](FullChain.lean#L371) |
| 23 | [envelope](FullChain.lean#L376) |
| 24 | [fixed_count_decay](FullChain.lean#L385) |
| 25 | [copies_sum](FullChain.lean#L393) |
| 26 | [union_sum](FullChain.lean#L401) |
| 27 | [same_count](FullChain.lean#L410) |
| 28 | [synchronized_mass](FullChain.lean#L414) |
| 29 | [unbounded](FullChain.lean#L419) |
| 30 | [cancellation](FullChain.lean#L425) |
| 31 | [arbitrary_divergence](FullChain.lean#L432) |
| 32 | [retains_trans](FullChain.lean#L455) |
| 33 | [joint_retains](FullChain.lean#L461) |
| 34 | [least_joint](FullChain.lean#L465) |
| 35 | [same_view](FullChain.lean#L473) |
| 36 | [hypothesis_criterion](FullChain.lean#L480) |
| 37 | [coexists_not_fused](FullChain.lean#L502) |
| 38 | [joint_blind_spot](FullChain.lean#L514) |
| 39 | [richer_frame_not_minimal](FullChain.lean#L519) |
| 40 | [agreement_readable](FullChain.lean#L527) |
| 41 | [no_binary_joint](FullChain.lean#L531) |
| 42 | [two_updates_iff](FullChain.lean#L557) |
| 43 | [compatibility_forces_separation](FullChain.lean#L569) |
| 44 | [full_reset_freezes_samples](FullChain.lean#L585) |
| 45 | [no_two_cycle_under_erasure](FullChain.lean#L592) |
| 46 | [driven_after_full_reset](FullChain.lean#L604) |
| 47 | [open_closed_mismatch](FullChain.lean#L626) |
| 48 | [no_automatic_reignition](FullChain.lean#L629) |
| 49 | [reignition_without_sample_motion](FullChain.lean#L633) |
| 50 | [purpose_not_necessarily_minimal](FullChain.lean#L640) |
| 51 | [gap_balance](FullChain.lean#L669) |
| 52 | [row_balance](FullChain.lean#L681) |
| 53 | [spread_balance](FullChain.lean#L690) |
| 54 | [gap_zero_iff](FullChain.lean#L699) |
| 55 | [row_zero_iff](FullChain.lean#L703) |
| 56 | [spread_zero_iff](FullChain.lean#L709) |
| 57 | [quadratic_floor](FullChain.lean#L726) |
| 58 | [complexity_order](FullChain.lean#L732) |
| 59 | [equal_totals_distinct_complexity](FullChain.lean#L741) |
| 60 | [pair_cancel](FullChain.lean#L755) |
| 61 | [pair_growth](FullChain.lean#L763) |
| 62 | [growth_without_amplification](FullChain.lean#L771) |
| 63 | [cutoffIff](FullChain.lean#L798) |
| 64 | [recurringIff](FullChain.lean#L819) |
| 65 | [finiteMax](FullChain.lean#L843) |
| 66 | [countable](FullChain.lean#L854) |
| 67 | [pairwise](FullChain.lean#L879) |
| 68 | [actual](FullChain.lean#L895) |
| 69 | [everyTick](FullChain.lean#L908) |
| 70 | [splitBoundary](FullChain.lean#L915) |
| 71 | [block](FullChain.lean#L933) |
| 72 | [periodic](FullChain.lean#L946) |
| 73 | [fill](FullChain.lean#L950) |
| 74 | [shrink](FullChain.lean#L970) |
| 75 | [fineWilf](FullChain.lean#L994) |
| 76 | [reconstruct](FullChain.lean#L1016) |
| 77 | [repeatRhythm](FullChain.lean#L1025) |
| 78 | [short](FullChain.lean#L1028) |
| 79 | [sameIdle](FullChain.lean#L1038) |
| 80 | [challenge](FullChain.lean#L1050) |
| 81 | [translate](FullChain.lean#L1062) |
| 82 | [cycles](FullChain.lean#L1067) |
| 83 | [modulo](FullChain.lean#L1073) |
| 84 | [shiftedNe](FullChain.lean#L1079) |
| 85 | [sym](FullChain.lean#L1099) |
| 86 | [join](FullChain.lean#L1104) |
| 87 | [mono](FullChain.lean#L1112) |
| 88 | [charge](FullChain.lean#L1118) |
| 89 | [clean](FullChain.lean#L1121) |
| 90 | [double](FullChain.lean#L1129) |
| 91 | [triple](FullChain.lean#L1142) |
| 92 | [rotate](FullChain.lean#L1155) |
| 93 | [pairBlocks](FullChain.lean#L1189) |
| 94 | [threeResidues](FullChain.lean#L1226) |
| 95 | [tripleBlocks](FullChain.lean#L1244) |
| 96 | [kBlocks](FullChain.lean#L1297) |
| 97 | [separate](FullChain.lean#L1312) |
| 98 | [budget](FullChain.lean#L1336) |
| 99 | [patch](FullChain.lean#L1349) |
| 100 | [overlapIff](FullChain.lean#L1367) |
| 101 | [periodicPulse](FullChain.lean#L1409) |
| 102 | [periodicFlat](FullChain.lean#L1412) |
| 103 | [before](FullChain.lean#L1414) |
| 104 | [countPulse](FullChain.lean#L1421) |
| 105 | [noisyLength](FullChain.lean#L1441) |
| 106 | [shortBound](FullChain.lean#L1471) |
| 107 | [edgeAgreement](FullChain.lean#L1481) |
| 108 | [prefixZero](FullChain.lean#L1507) |
| 109 | [cleanLength](FullChain.lean#L1514) |
| 110 | [locality](FullChain.lean#L1548) |
| 111 | [decoderIff](FullChain.lean#L1560) |
| 112 | [exactWindow](FullChain.lean#L1576) |
| 113 | [noUniform](FullChain.lean#L1587) |
| 114 | [least](FullChain.lean#L1603) |
| 115 | [optimize](FullChain.lean#L1616) |
| 116 | [shift](FullChain.lean#L1631) |
| 117 | [add](FullChain.lean#L1637) |
| 118 | [countdown](FullChain.lean#L1643) |
| 119 | [recurrenceIff](FullChain.lean#L1657) |
| 120 | [positive](FullChain.lean#L1685) |
| 121 | [wait](FullChain.lean#L1692) |
| 122 | [firstReturn](FullChain.lean#L1700) |
| 123 | [notUniform](FullChain.lean#L1712) |
| 124 | [symmetric](FullChain.lean#L1749) |
| 125 | [neighbors](FullChain.lean#L1752) |
| 126 | [inv](FullChain.lean#L1755) |
| 127 | [different](FullChain.lean#L1765) |
| 128 | [stepMod](FullChain.lean#L1769) |
| 129 | [successor](FullChain.lean#L1775) |
| 130 | [advance](FullChain.lean#L1782) |
| 131 | [ordered](FullChain.lean#L1817) |
| 132 | [moves](FullChain.lean#L1832) |
| 133 | [orbit](FullChain.lean#L1852) |
| 134 | [repeats](FullChain.lean#L1863) |
| 135 | [nearby](FullChain.lean#L1883) |
| 136 | [frontAdvance](FullChain.lean#L1890) |
| 137 | [lone](FullChain.lean#L1915) |
| 138 | [fade](FullChain.lean#L1928) |
| 139 | [noTrigger](FullChain.lean#L1934) |
| 140 | [seed](FullChain.lean#L1950) |
| 141 | [combined](FullChain.lean#L1966) |
| 142 | [visits](FullChain.lean#L1970) |
| 143 | [interactionIff](FullChain.lean#L1984) |
| 144 | [hot](FullChain.lean#L2013) |
| 145 | [actual](FullChain.lean#L2018) |
| 146 | [atOrigin](FullChain.lean#L2025) |
| 147 | [traces](FullChain.lean#L2035) |
| 148 | [blindSpot](FullChain.lean#L2050) |
| 149 | [noOne](FullChain.lean#L2060) |
| 150 | [uniquePhase](FullChain.lean#L2068) |
| 151 | [oneFire](FullChain.lean#L2087) |
| 152 | [even](FullChain.lean#L2106) |
| 153 | [odd](FullChain.lean#L2108) |
| 154 | [decompose](FullChain.lean#L2112) |
| 155 | [prefixCost](FullChain.lean#L2125) |
| 156 | [window](FullChain.lean#L2144) |
| 157 | [correctIff](FullChain.lean#L2172) |
| 158 | [arith](FullChain.lean#L2221) |
| 159 | [joint](FullChain.lean#L2227) |
| 160 | [stepCases](FullChain.lean#L2235) |
| 161 | [wrap](FullChain.lean#L2244) |
| 162 | [hidden](FullChain.lean#L2254) |
| 163 | [lower](FullChain.lean#L2273) |
| 164 | [align](FullChain.lean#L2301) |
| 165 | [tight](FullChain.lean#L2339) |
| 166 | [pairwise](FullChain.lean#L2370) |
| 167 | [threshold](FullChain.lean#L2389) |
| 168 | [deadlineIff](FullChain.lean#L2406) |
| 169 | [synced](FullChain.lean#L2423) |
| 170 | [errors](FullChain.lean#L2429) |
| 171 | [oddErrors](FullChain.lean#L2434) |
| 172 | [sensorBridge](FullChain.lean#L2443) |
| 173 | [dynamicsIff](FullChain.lean#L2464) |
| 174 | [splitBand](FullChain.lean#L2485) |
| 175 | [leastCut](FullChain.lean#L2491) |
| 176 | [goodBill](FullChain.lean#L2509) |
| 177 | [collision](FullChain.lean#L2524) |
| 178 | [blindBand](FullChain.lean#L2544) |
| 179 | [robustIff](FullChain.lean#L2554) |
| 180 | [transfer](FullChain.lean#L2561) |
| 181 | [enoughRoom](FullChain.lean#L2579) |
| 182 | [feasible](FullChain.lean#L2586) |
| 183 | [maximum](FullChain.lean#L2590) |
| 184 | [fastest](FullChain.lean#L2596) |
| 185 | [third](FullChain.lean#L2607) |
| 186 | [quarter](FullChain.lean#L2622) |
| 187 | [reversal](FullChain.lean#L2641) |
| 188 | [fires](FullChain.lean#L2666) |
| 189 | [advance](FullChain.lean#L2673) |
| 190 | [nextTime](FullChain.lean#L2696) |
| 191 | [prevTime](FullChain.lean#L2702) |
| 192 | [localRule](FullChain.lean#L2708) |
| 193 | [propagates](FullChain.lean#L2731) |
| 194 | [tap](FullChain.lean#L2741) |
| 195 | [shifted](FullChain.lean#L2749) |
| 196 | [primitive](FullChain.lean#L2769) |
| 197 | [scale](FullChain.lean#L2798) |
| 198 | [regularPeriod](FullChain.lean#L2805) |
| 199 | [legalRegular](FullChain.lean#L2808) |
| 200 | [projection](FullChain.lean#L2835) |
| 201 | [sound](FullChain.lean#L2850) |
| 202 | [everlasting](FullChain.lean#L2872) |
| 203 | [coalitionIff](FullChain.lean#L2889) |
| 204 | [located](FullChain.lean#L2933) |
| 205 | [allWork](FullChain.lean#L2938) |
| 206 | [anyOmission](FullChain.lean#L2947) |
| 207 | [irreducible](FullChain.lean#L2964) |
| 208 | [distinct](FullChain.lean#L2981) |
| 209 | [threeWay](FullChain.lean#L3057) |
| 210 | [enclosed](FullChain.lean#L3072) |
| 211 | [force](FullChain.lean#L3086) |
| 212 | [erase](FullChain.lean#L3114) |
| 213 | [arbitraryOrder](FullChain.lean#L3151) |
| 214 | [hidden](FullChain.lean#L3178) |
| 215 | [maskLaw](FullChain.lean#L3189) |
| 216 | [resonant](FullChain.lean#L3222) |
| 217 | [priceOfSpeed](FullChain.lean#L3235) |
| 218 | [adjacent](FullChain.lean#L3242) |
| 219 | [determines](FullChain.lean#L3261) |
| 220 | [discriminator](FullChain.lean#L3279) |
| 221 | [adaptiveIff](FullChain.lean#L3308) |
| 222 | [oneReadFails](FullChain.lean#L3326) |
| 223 | [unboundedGap](FullChain.lean#L3342) |
| 224 | [online](FullChain.lean#L3355) |
| 225 | [possibleRotation](FullChain.lean#L3390) |
| 226 | [center](FullChain.lean#L3396) |
| 227 | [resetTrap](FullChain.lean#L3415) |
| 228 | [noSerial](FullChain.lean#L3422) |
| 229 | [concurrent](FullChain.lean#L3431) |
| 230 | [decision](FullChain.lean#L3472) |
| 231 | [one](FullChain.lean#L3487) |
| 232 | [two](FullChain.lean#L3492) |
| 233 | [badRegime](FullChain.lean#L3504) |
| 234 | [requiresPair](FullChain.lean#L3523) |
| 235 | [three](FullChain.lean#L3531) |
| 236 | [trichotomy](FullChain.lean#L3544) |
| 237 | [boundedEdge](FullChain.lean#L3572) |
| 238 | [pairs](FullChain.lean#L3580) |
| 239 | [needThree](FullChain.lean#L3582) |
| 240 | [cleanTwo](FullChain.lean#L3594) |
| 241 | [triangle](FullChain.lean#L3617) |
| 242 | [across](FullChain.lean#L3627) |
| 243 | [permutation](FullChain.lean#L3633) |
| 244 | [lengthCap](FullChain.lean#L3641) |
| 245 | [aligned](FullChain.lean#L3646) |
| 246 | [noConfusion](FullChain.lean#L3673) |
| 247 | [necessity](FullChain.lean#L3705) |
| 248 | [single](FullChain.lean#L3733) |
| 249 | [pick](FullChain.lean#L3751) |
| 250 | [answer](FullChain.lean#L3782) |
| 251 | [hole](FullChain.lean#L3805) |
| 252 | [finish](FullChain.lean#L3820) |
| 253 | [budgetIff](FullChain.lean#L3837) |
| 254 | [lower](FullChain.lean#L3863) |
| 255 | [forkBound](FullChain.lean#L3890) |
| 256 | [sharp](FullChain.lean#L3894) |
| 257 | [injective](FullChain.lean#L3915) |
| 258 | [noSlack](FullChain.lean#L3924) |
| 259 | [ringFork](FullChain.lean#L3933) |
| 260 | [frontier](FullChain.lean#L3957) |
| 261 | [size](FullChain.lean#L3975) |
| 262 | [member](FullChain.lean#L3980) |
| 263 | [separate](FullChain.lean#L3995) |
| 264 | [cap](FullChain.lean#L4006) |
| 265 | [double](FullChain.lean#L4027) |
| 266 | [wide](FullChain.lean#L4050) |
| 267 | [fourWitness](FullChain.lean#L4060) |
| 268 | [contained](FullChain.lean#L4080) |
| 269 | [geometry](FullChain.lean#L4092) |
| 270 | [rowWorks](FullChain.lean#L4111) |
| 271 | [separation](FullChain.lean#L4145) |
| 272 | [columnLaw](FullChain.lean#L4165) |
| 273 | [identify](FullChain.lean#L4205) |
| 274 | [tightColumn](FullChain.lean#L4215) |
| 275 | [indispensable](FullChain.lean#L4230) |
| 276 | [design](FullChain.lean#L4243) |
| 277 | [forkSize](FullChain.lean#L4272) |
| 278 | [insideLine](FullChain.lean#L4292) |
| 279 | [plain](FullChain.lean#L4303) |
| 280 | [nearPair](FullChain.lean#L4321) |
| 281 | [lineGap](FullChain.lean#L4347) |
| 282 | [finCap](FullChain.lean#L4358) |
| 283 | [economic](FullChain.lean#L4377) |
| 284 | [forget](FullChain.lean#L4408) |
| 285 | [readAll](FullChain.lean#L4416) |
| 286 | [fixedIff](FullChain.lean#L4444) |
| 287 | [availability](FullChain.lean#L4447) |
| 288 | [restricted](FullChain.lean#L4455) |
| 289 | [weightPerm](FullChain.lean#L4474) |
| 290 | [modDiff](FullChain.lean#L4487) |
| 291 | [diffMod](FullChain.lean#L4495) |
| 292 | [pressure](FullChain.lean#L4503) |
| 293 | [matchClass](FullChain.lean#L4525) |
| 294 | [residueIff](FullChain.lean#L4553) |
| 295 | [uniqueHeavy](FullChain.lean#L4582) |
| 296 | [bound](FullChain.lean#L4600) |
| 297 | [assigned](FullChain.lean#L4622) |
| 298 | [ceiling](FullChain.lean#L4639) |
| 299 | [joint](FullChain.lean#L4694) |
| 300 | [fixedGap](FullChain.lean#L4701) |
| 301 | [liftBasis](FullChain.lean#L4715) |
| 302 | [smallBasis](FullChain.lean#L4724) |
| 303 | [medium](FullChain.lean#L4737) |
| 304 | [example240](FullChain.lean#L4742) |
| 305 | [everyBit](FullChain.lean#L4778) |
| 306 | [noConstant](FullChain.lean#L4810) |
| 307 | [plainIff](FullChain.lean#L4838) |
| 308 | [privatePair](FullChain.lean#L4895) |
| 309 | [minimumWithoutCopies](FullChain.lean#L4928) |
| 310 | [signal](FullChain.lean#L4966) |
| 311 | [paired](FullChain.lean#L4977) |
| 312 | [bridge](FullChain.lean#L4989) |
| 313 | [common](FullChain.lean#L5000) |
| 314 | [constant](FullChain.lean#L5005) |
| 315 | [blocked](FullChain.lean#L5022) |
| 316 | [six](FullChain.lean#L5046) |
| 317 | [shift](FullChain.lean#L5081) |
| 318 | [discard](FullChain.lean#L5089) |
| 319 | [spend](FullChain.lean#L5096) |
| 320 | [spent](FullChain.lean#L5108) |
| 321 | [splitSite](FullChain.lean#L5115) |
| 322 | [anySite](FullChain.lean#L5124) |
| 323 | [mono](FullChain.lean#L5134) |
| 324 | [mandatory](FullChain.lean#L5152) |
| 325 | [relax](FullChain.lean#L5182) |
| 326 | [threeStep](FullChain.lean#L5209) |
| 327 | [threeErase](FullChain.lean#L5225) |
| 328 | [threePolicy](FullChain.lean#L5230) |
| 329 | [threeWin](FullChain.lean#L5251) |
| 330 | [tripleLaw](FullChain.lean#L5266) |
| 331 | [erasedLower](FullChain.lean#L5290) |
| 332 | [necessaryEscape](FullChain.lean#L5321) |
| 333 | [unpack](FullChain.lean#L5331) |
| 334 | [otherLabel](FullChain.lean#L5341) |
| 335 | [sumIdentity](FullChain.lean#L5347) |
| 336 | [beginAt](FullChain.lean#L5382) |
| 337 | [twoLoss](FullChain.lean#L5391) |
| 338 | [moreLoss](FullChain.lean#L5395) |
| 339 | [dropOne](FullChain.lean#L5402) |
| 340 | [addOne](FullChain.lean#L5412) |
| 341 | [reverseUrgent](FullChain.lean#L5449) |
| 342 | [star](FullChain.lean#L5452) |
| 343 | [tension](FullChain.lean#L5469) |
| 344 | [leaves](FullChain.lean#L5477) |
| 345 | [select](FullChain.lean#L5489) |
| 346 | [attain](FullChain.lean#L5534) |
| 347 | [oneLess](FullChain.lean#L5549) |
| 348 | [spectrum](FullChain.lean#L5556) |
| 349 | [sharpIff](FullChain.lean#L5573) |
| 350 | [hit](FullChain.lean#L5592) |
| 351 | [fail](FullChain.lean#L5593) |
| 352 | [atMost](FullChain.lean#L5595) |
| 353 | [cut](FullChain.lean#L5601) |
| 354 | [obtainSite](FullChain.lean#L5605) |
| 355 | [many](FullChain.lean#L5626) |
| 356 | [findOther](FullChain.lean#L5648) |
| 357 | [fullNecessary](FullChain.lean#L5654) |
| 358 | [localNecessary](FullChain.lean#L5664) |
| 359 | [harder](FullChain.lean#L5697) |
| 360 | [meet](FullChain.lean#L5707) |
| 361 | [remDist](FullChain.lean#L5723) |
| 362 | [endGame](FullChain.lean#L5739) |
| 363 | [lastChoice](FullChain.lean#L5793) |
| 364 | [secondChoice](FullChain.lean#L5837) |
| 365 | [firstReply](FullChain.lean#L5857) |
| 366 | [firstChoice](FullChain.lean#L5897) |
| 367 | [threeReads](FullChain.lean#L5923) |
| 368 | [allOne](FullChain.lean#L5931) |
| 369 | [semantics](FullChain.lean#L5998) |
| 370 | [exactDemand](FullChain.lean#L6047) |
| 371 | [inverse](FullChain.lean#L6097) |
| 372 | [prune](FullChain.lean#L6120) |
| 373 | [dual](FullChain.lean#L6135) |
| 374 | [label](FullChain.lean#L6165) |
| 375 | [removal](FullChain.lean#L6178) |
| 376 | [compile](FullChain.lean#L6189) |
| 377 | [recover](FullChain.lean#L6214) |
| 378 | [target](FullChain.lean#L6226) |
| 379 | [singleClass](FullChain.lean#L6248) |
| 380 | [twoPhases](FullChain.lean#L6295) |
| 381 | [weightLE](FullChain.lean#L6316) |
| 382 | [equalFace](FullChain.lean#L6322) |
| 383 | [equivalence](FullChain.lean#L6330) |
| 384 | [realTask](FullChain.lean#L6385) |
| 385 | [notFull](FullChain.lean#L6389) |
| 386 | [noOpening](FullChain.lean#L6395) |
| 387 | [fastBand](FullChain.lean#L6404) |
| 388 | [allDeadlines](FullChain.lean#L6410) |
| 389 | [installIff](FullChain.lean#L6421) |
| 390 | [basis9](FullChain.lean#L6438) |
| 391 | [budgets3](FullChain.lean#L6448) |
| 392 | [sizeFloor](FullChain.lean#L6463) |
| 393 | [fastFloor](FullChain.lean#L6470) |
| 394 | [mod3](FullChain.lean#L6481) |
| 395 | [fastNine](FullChain.lean#L6491) |
| 396 | [exchange](FullChain.lean#L6502) |
| 397 | [sameCondition](FullChain.lean#L6529) |
| 398 | [init](FullChain.lean#L6570) |
| 399 | [charges](FullChain.lean#L6580) |
| 400 | [carry](FullChain.lean#L6591) |
| 401 | [update](FullChain.lean#L6602) |
| 402 | [touch](FullChain.lean#L6658) |
| 403 | [forcedCosts](FullChain.lean#L6674) |
| 404 | [chooseBoth](FullChain.lean#L6682) |
| 405 | [selectSite](FullChain.lean#L6729) |
| 406 | [finish](FullChain.lean#L6757) |
| 407 | [counter](FullChain.lean#L6784) |
| 408 | [forced](FullChain.lean#L6833) |
| 409 | [exactCost](FullChain.lean#L6843) |
| 410 | [endpoint](FullChain.lean#L6848) |
| 411 | [threeDistances](FullChain.lean#L6863) |
| 412 | [reduction](FullChain.lean#L6891) |
| 413 | [deadlineIff](FullChain.lean#L6903) |
| 414 | [synthesize](FullChain.lean#L6909) |
| 415 | [cleanFirst](FullChain.lean#L6928) |
| 416 | [allClean](FullChain.lean#L6938) |
| 417 | [inverseOne](FullChain.lean#L6958) |
| 418 | [mixed](FullChain.lean#L6984) |
| 419 | [weaker](FullChain.lean#L6993) |
| 420 | [passDistance](FullChain.lean#L6999) |
| 421 | [hardFive](FullChain.lean#L7004) |
| 422 | [easyFour](FullChain.lean#L7013) |
| 423 | [agree](FullChain.lean#L7056) |
| 424 | [start](FullChain.lean#L7067) |
| 425 | [existsWord](FullChain.lean#L7077) |
| 426 | [terminal](FullChain.lean#L7094) |
| 427 | [update](FullChain.lean#L7104) |
| 428 | [emptyErase](FullChain.lean#L7142) |
| 429 | [preservation](FullChain.lean#L7154) |
| 430 | [toDFEP](FullChain.lean#L7176) |
| 431 | [singletons](FullChain.lean#L7205) |
| 432 | [supports](FullChain.lean#L7217) |
| 433 | [updateTotal](FullChain.lean#L7235) |
| 434 | [constant](FullChain.lean#L7249) |
| 435 | [survives](FullChain.lean#L7257) |
| 436 | [zeroCharge](FullChain.lean#L7272) |
| 437 | [hitCharge](FullChain.lean#L7276) |
| 438 | [fullCharge](FullChain.lean#L7292) |
| 439 | [soloCharge](FullChain.lean#L7297) |
| 440 | [sustain](FullChain.lean#L7332) |
| 441 | [stalled](FullChain.lean#L7338) |
| 442 | [necessary](FullChain.lean#L7392) |
| 443 | [toll](FullChain.lean#L7416) |
| 444 | [bankInit](FullChain.lean#L7462) |
| 445 | [bankStep](FullChain.lean#L7470) |
| 446 | [bankHole](FullChain.lean#L7485) |
| 447 | [crowd](FullChain.lean#L7498) |
| 448 | [balance](FullChain.lean#L7550) |
| 449 | [spendSlot](FullChain.lean#L7573) |
| 450 | [plusSlot](FullChain.lean#L7604) |
| 451 | [usable](FullChain.lean#L7623) |
| 452 | [jamLoses](FullChain.lean#L7649) |
| 453 | [noJam](FullChain.lean#L7690) |
| 454 | [cross](FullChain.lean#L7696) |
| 455 | [shieldStart](FullChain.lean#L7722) |
| 456 | [shieldHole](FullChain.lean#L7732) |
| 457 | [pattern](FullChain.lean#L7741) |
| 458 | [shieldStep](FullChain.lean#L7774) |
| 459 | [flipEdge](FullChain.lean#L7812) |
| 460 | [representative](FullChain.lean#L7818) |
| 461 | [singleCut](FullChain.lean#L7849) |
| 462 | [cutAll](FullChain.lean#L7866) |
| 463 | [select](FullChain.lean#L7885) |
| 464 | [run](FullChain.lean#L7909) |
| 465 | [allSlack](FullChain.lean#L7933) |
| 466 | [allBudgets](FullChain.lean#L7943) |
| 467 | [feeIff](FullChain.lean#L7969) |
| 468 | [feeCap](FullChain.lean#L7975) |
| 469 | [priceForm](FullChain.lean#L7989) |
| 470 | [top](FullChain.lean#L8018) |
| 471 | [increase](FullChain.lean#L8022) |
| 472 | [existsFee](FullChain.lean#L8031) |
| 473 | [optimum](FullChain.lean#L8037) |
| 474 | [globalLaw](FullChain.lean#L8048) |
| 475 | [inverse](FullChain.lean#L8054) |
| 476 | [monoCount](FullChain.lean#L8077) |
| 477 | [paid](FullChain.lean#L8090) |
| 478 | [noShared](FullChain.lean#L8107) |
| 479 | [countMatches](FullChain.lean#L8123) |
| 480 | [hist](FullChain.lean#L8136) |
| 481 | [matchLaw](FullChain.lean#L8203) |
| 482 | [compressed](FullChain.lean#L8234) |
| 483 | [oldOpening](FullChain.lean#L8248) |
| 484 | [oldTriples](FullChain.lean#L8255) |
| 485 | [simple](FullChain.lean#L8277) |
| 486 | [shrink](FullChain.lean#L8308) |
| 487 | [extension](FullChain.lean#L8322) |
| 488 | [exactSpread](FullChain.lean#L8352) |
| 489 | [law](FullChain.lean#L8394) |
| 490 | [stage](FullChain.lean#L8433) |
| 491 | [honest](FullChain.lean#L8443) |
| 492 | [scheduleIff](FullChain.lean#L8481) |
| 493 | [contractIff](FullChain.lean#L8507) |
| 494 | [invariant](FullChain.lean#L8522) |
| 495 | [exactGate](FullChain.lean#L8534) |
| 496 | [known](FullChain.lean#L8562) |
| 497 | [unsignaled](FullChain.lean#L8599) |
| 498 | [viable](FullChain.lean#L8617) |
| 499 | [bypassBoundary](FullChain.lean#L8629) |
| 500 | [vetoIff](FullChain.lean#L8638) |
| 501 | [twoCount](FullChain.lean#L8655) |
| 502 | [firstCount](FullChain.lean#L8669) |
| 503 | [tri](FullChain.lean#L8683) |
| 504 | [concrete](FullChain.lean#L8719) |
| 505 | [basis27](FullChain.lean#L8742) |
| 506 | [exactTwelve](FullChain.lean#L8751) |
| 507 | [milestones](FullChain.lean#L8778) |
| 508 | [universalLower](FullChain.lean#L8795) |
| 509 | [constantLabel](FullChain.lean#L8806) |
| 510 | [interval](FullChain.lean#L8814) |
| 511 | [allTables](FullChain.lean#L8830) |
| 512 | [wideFailure](FullChain.lean#L8844) |
| 513 | [splitCounts](FullChain.lean#L8866) |
| 514 | [statistic](FullChain.lean#L8902) |
| 515 | [positive](FullChain.lean#L8911) |
| 516 | [policy](FullChain.lean#L8929) |
| 517 | [extendsRun](FullChain.lean#L8990) |
| 518 | [atLeaf](FullChain.lean#L8998) |
| 519 | [atRead](FullChain.lean#L9004) |
| 520 | [cutIff](FullChain.lean#L9022) |
| 521 | [landIff](FullChain.lean#L9043) |
| 522 | [populated](FullChain.lean#L9062) |
| 523 | [sameFit](FullChain.lean#L9093) |
| 524 | [stepIff](FullChain.lean#L9105) |
| 525 | [preIff](FullChain.lean#L9133) |
| 526 | [continues](FullChain.lean#L9137) |
| 527 | [structureIff](FullChain.lean#L9157) |
| 528 | [enlarge](FullChain.lean#L9181) |
| 529 | [unfoldKernel](FullChain.lean#L9186) |
| 530 | [allChanges](FullChain.lean#L9213) |
| 531 | [freeSwitch](FullChain.lean#L9229) |
| 532 | [maximal](FullChain.lean#L9234) |
| 533 | [offerIff](FullChain.lean#L9248) |
| 534 | [noUnrestricted](FullChain.lean#L9258) |
| 535 | [downward](FullChain.lean#L9272) |
| 536 | [boundedTest](FullChain.lean#L9277) |
| 537 | [stable](FullChain.lean#L9282) |
| 538 | [clash](FullChain.lean#L9288) |
| 539 | [matchNeed](FullChain.lean#L9319) |
| 540 | [preDemand](FullChain.lean#L9366) |
| 541 | [reverseDesign](FullChain.lean#L9377) |
| 542 | [exactCost](FullChain.lean#L9402) |
| 543 | [roundtrip](FullChain.lean#L9435) |
| 544 | [mustMatch](FullChain.lean#L9470) |
| 545 | [silentTail](FullChain.lean#L9489) |
| 546 | [sameTail](FullChain.lean#L9496) |
| 547 | [collapse](FullChain.lean#L9502) |
| 548 | [needPair](FullChain.lean#L9516) |
| 549 | [goodPair](FullChain.lean#L9539) |
| 550 | [jointPrice](FullChain.lean#L9562) |
| 551 | [actualMove](FullChain.lean#L9572) |
| 552 | [grows](FullChain.lean#L9582) |
| 553 | [separate](FullChain.lean#L9592) |
| 554 | [slots](FullChain.lean#L9612) |
| 555 | [common](FullChain.lean#L9649) |
| 556 | [priceGraph](FullChain.lean#L9668) |
| 557 | [allCosts](FullChain.lean#L9685) |
| 558 | [exactPair](FullChain.lean#L9735) |
| 559 | [lower](FullChain.lean#L9745) |
| 560 | [build](FullChain.lean#L9779) |
| 561 | [exactDepth](FullChain.lean#L9802) |
| 562 | [singleCost](FullChain.lean#L9830) |
| 563 | [runBack](FullChain.lean#L9876) |
| 564 | [postBack](FullChain.lean#L9891) |
| 565 | [within](FullChain.lean#L9897) |
| 566 | [transport](FullChain.lean#L9919) |
| 567 | [carries](FullChain.lean#L9942) |
| 568 | [permit](FullChain.lean#L9948) |
| 569 | [cardinal](FullChain.lean#L9964) |
| 570 | [dropOne](FullChain.lean#L9972) |
| 571 | [finiteKernel](FullChain.lean#L9989) |
| 572 | [finiteLoss](FullChain.lean#L10031) |
| 573 | [margin](FullChain.lean#L10072) |
| 574 | [correspondence](FullChain.lean#L10091) |
| 575 | [vetoIff](FullChain.lean#L10100) |
| 576 | [terminalIff](FullChain.lean#L10105) |
| 577 | [critical](FullChain.lean#L10135) |
| 578 | [upward](FullChain.lean#L10160) |
| 579 | [dualFamily](FullChain.lean#L10173) |
| 580 | [reachesAll](FullChain.lean#L10212) |
| 581 | [first](FullChain.lean#L10216) |
| 582 | [row](FullChain.lean#L10246) |
| 583 | [realization](FullChain.lean#L10260) |
| 584 | [overDebt](FullChain.lean#L10312) |
| 585 | [rankBound](FullChain.lean#L10317) |
| 586 | [sound](FullChain.lean#L10326) |
| 587 | [exactWitness](FullChain.lean#L10337) |
| 588 | [successionIff](FullChain.lean#L10369) |
| 589 | [leastRank](FullChain.lean#L10378) |
| 590 | [loses](FullChain.lean#L10386) |
| 591 | [extract](FullChain.lean#L10412) |
| 592 | [build](FullChain.lean#L10428) |
| 593 | [inverseIff](FullChain.lean#L10442) |
| 594 | [enrich](FullChain.lean#L10452) |
| 595 | [mixingIff](FullChain.lean#L10468) |
| 596 | [dominant](FullChain.lean#L10528) |
| 597 | [greatest](FullChain.lean#L10533) |
| 598 | [inherits](FullChain.lean#L10540) |
| 599 | [pick](FullChain.lean#L10551) |
| 600 | [embed](FullChain.lean#L10577) |
| 601 | [fixedIff](FullChain.lean#L10598) |
| 602 | [existsIff](FullChain.lean#L10608) |
| 603 | [alone](FullChain.lean#L10641) |
| 604 | [alternation](FullChain.lean#L10657) |
| 605 | [noGreatest](FullChain.lean#L10669) |
| 606 | [joined](FullChain.lean#L10674) |
| 607 | [loseLast](FullChain.lean#L10679) |
| 608 | [canRelay](FullChain.lean#L10687) |
| 609 | [agree](FullChain.lean#L10703) |
| 610 | [extendsPrevious](FullChain.lean#L10717) |
| 611 | [unique](FullChain.lean#L10758) |
| 612 | [reverse](FullChain.lean#L10761) |
| 613 | [trace](FullChain.lean#L10770) |
| 614 | [traceBack](FullChain.lean#L10777) |
| 615 | [edgeIff](FullChain.lean#L10781) |
| 616 | [quotientIff](FullChain.lean#L10799) |
| 617 | [hiddenObstruction](FullChain.lean#L10814) |
| 618 | [back](FullChain.lean#L10889) |
| 619 | [forth](FullChain.lean#L10890) |
| 620 | [commute](FullChain.lean#L10891) |
| 621 | [everyWord](FullChain.lean#L10897) |
| 622 | [inverseWord](FullChain.lean#L10902) |
| 623 | [vetoStops](FullChain.lean#L10907) |
| 624 | [retained](FullChain.lean#L10911) |
| 625 | [decrease](FullChain.lean#L10915) |
| 626 | [positive](FullChain.lean#L10918) |
| 627 | [switchesRule](FullChain.lean#L10921) |
| 628 | [follows](FullChain.lean#L10939) |
| 629 | [exactMark](FullChain.lean#L10942) |
| 630 | [correct](FullChain.lean#L10945) |
| 631 | [visits](FullChain.lean#L10985) |
| 632 | [activeIff](FullChain.lean#L10989) |
| 633 | [allCodes](FullChain.lean#L10998) |
| 634 | [minimum](FullChain.lean#L11009) |
| 635 | [exactBoundary](FullChain.lean#L11022) |
| 636 | [aliasImpossible](FullChain.lean#L11033) |
| 637 | [turnover](FullChain.lean#L11041) |
| 638 | [bytes](FullChain.lean#L11082) |
| 639 | [decoded](FullChain.lean#L11084) |
| 640 | [forward](FullChain.lean#L11090) |
| 641 | [backward](FullChain.lean#L11095) |
| 642 | [image](FullChain.lean#L11144) |
| 643 | [widen](FullChain.lean#L11187) |
| 644 | [fixed](FullChain.lean#L11191) |
| 645 | [offered](FullChain.lean#L11215) |
| 646 | [reachableClosed](FullChain.lean#L11223) |
| 647 | [maximal](FullChain.lean#L11231) |
| 648 | [inductiveSafety](FullChain.lean#L11247) |
| 649 | [admitsAll](FullChain.lean#L11260) |
| 650 | [implementationIff](FullChain.lean#L11271) |
| 651 | [inverseIff](FullChain.lean#L11281) |
| 652 | [obstructed](FullChain.lean#L11288) |
| 653 | [decrease](FullChain.lean#L11296) |
| 654 | [postMonotone](FullChain.lean#L11314) |
| 655 | [sharper](FullChain.lean#L11319) |
| 656 | [retain](FullChain.lean#L11333) |
| 657 | [upper](FullChain.lean#L11346) |
| 658 | [stabilized](FullChain.lean#L11356) |
| 659 | [exactSensors](FullChain.lean#L11374) |
| 660 | [pair](FullChain.lean#L11400) |
| 661 | [triple](FullChain.lean#L11401) |
| 662 | [oneLight](FullChain.lean#L11406) |
| 663 | [scripted](FullChain.lean#L11463) |
| 664 | [outside](FullChain.lean#L11471) |
| 665 | [closureIff](FullChain.lean#L11477) |
| 666 | [falsifierIff](FullChain.lean#L11492) |
| 667 | [tapesIff](FullChain.lean#L11506) |
| 668 | [same](FullChain.lean#L11547) |
| 669 | [other](FullChain.lean#L11550) |
| 670 | [stopWord](FullChain.lean#L11554) |
| 671 | [pulse](FullChain.lean#L11560) |
| 672 | [resume](FullChain.lean#L11563) |
| 673 | [timing](FullChain.lean#L11566) |
| 674 | [step](FullChain.lean#L11569) |
| 675 | [regardless](FullChain.lean#L11595) |
| 676 | [vetoIndependent](FullChain.lean#L11598) |
| 677 | [realInfluence](FullChain.lean#L11605) |
| 678 | [trace](FullChain.lean#L11622) |
| 679 | [unique](FullChain.lean#L11648) |
| 680 | [sizes](FullChain.lean#L11651) |
| 681 | [reaches](FullChain.lean#L11654) |
| 682 | [concat](FullChain.lean#L11656) |
| 683 | [suffix](FullChain.lean#L11671) |
| 684 | [inject](FullChain.lean#L11677) |
| 685 | [holes](FullChain.lean#L11684) |
| 686 | [lower](FullChain.lean#L11711) |
| 687 | [sharp](FullChain.lean#L11715) |
| 688 | [freezeFails](FullChain.lean#L11723) |
| 689 | [shrink](FullChain.lean#L11749) |
| 690 | [hide](FullChain.lean#L11753) |
| 691 | [five](FullChain.lean#L11766) |
| 692 | [six](FullChain.lean#L11770) |
| 693 | [threeBits](FullChain.lean#L11776) |
| 694 | [transparently](FullChain.lean#L11786) |
| 695 | [achievable](FullChain.lean#L11792) |
| 696 | [before](FullChain.lean#L11811) |
| 697 | [late](FullChain.lean#L11822) |
| 698 | [anyFinite](FullChain.lean#L11830) |
| 699 | [tracks](FullChain.lean#L11857) |
| 700 | [withMemory](FullChain.lean#L11880) |
| 701 | [withoutMemory](FullChain.lean#L11891) |
| 702 | [exactBytes](FullChain.lean#L12117) |
| 703 | [matched](FullChain.lean#L12119) |
| 704 | [equal](FullChain.lean#L12121) |
| 705 | [allTapes](FullChain.lean#L12125) |
| 706 | [priorProjection](FullChain.lean#L12129) |
| 707 | [current](FullChain.lean#L12172) |
| 708 | [transfer](FullChain.lean#L12177) |
| 709 | [moveCertificate](FullChain.lean#L12197) |
| 710 | [replaceIff](FullChain.lean#L12209) |
| 711 | [forcedStop](FullChain.lean#L12230) |
| 712 | [unilateral](FullChain.lean#L12235) |
| 713 | [writeStrike](FullChain.lean#L12240) |
| 714 | [clearNecessary](FullChain.lean#L12276) |
| 715 | [leastMono](FullChain.lean#L12279) |
| 716 | [largestMono](FullChain.lean#L12283) |
| 717 | [interval](FullChain.lean#L12286) |
| 718 | [construct](FullChain.lean#L12310) |
| 719 | [lawIff](FullChain.lean#L12317) |
| 720 | [arbitraryIff](FullChain.lean#L12332) |
| 721 | [installIff](FullChain.lean#L12362) |
| 722 | [fixedBoard](FullChain.lean#L12403) |
| 723 | [designIff](FullChain.lean#L12411) |
| 724 | [escape](FullChain.lean#L12422) |
| 725 | [collisions](FullChain.lean#L12430) |
| 726 | [unionExact](FullChain.lean#L12455) |
| 727 | [compress](FullChain.lean#L12464) |
| 728 | [budgetIff](FullChain.lean#L12479) |
| 729 | [vacant](FullChain.lean#L12489) |
| 730 | [realize](FullChain.lean#L12516) |
| 731 | [exact](FullChain.lean#L12523) |
| 732 | [prefixCount](FullChain.lean#L12549) |
| 733 | [intervalCount](FullChain.lean#L12557) |
| 734 | [unionBound](FullChain.lean#L12566) |
| 735 | [unionCap](FullChain.lean#L12585) |
| 736 | [attainable](FullChain.lean#L12592) |
| 737 | [thresholdIff](FullChain.lean#L12610) |
| 738 | [minimum](FullChain.lean#L12623) |
| 739 | [noLifetime](FullChain.lean#L12632) |
| 740 | [sharedIff](FullChain.lean#L12651) |
| 741 | [takeCount](FullChain.lean#L12685) |
| 742 | [dropCount](FullChain.lean#L12693) |
| 743 | [coverCount](FullChain.lean#L12701) |
| 744 | [splitWitness](FullChain.lean#L12711) |
| 745 | [unionSize](FullChain.lean#L12716) |
| 746 | [complete](FullChain.lean#L12720) |
| 747 | [exposedIff](FullChain.lean#L12736) |
| 748 | [activeRoute](FullChain.lean#L12759) |
| 749 | [noShortRoute](FullChain.lean#L12766) |
| 750 | [identical](FullChain.lean#L12776) |
| 751 | [tight](FullChain.lean#L12792) |
| 752 | [within](FullChain.lean#L12807) |
| 753 | [diagramIff](FullChain.lean#L12811) |
| 754 | [represent](FullChain.lean#L12838) |
| 755 | [member](FullChain.lean#L12859) |
| 756 | [appendPaths](FullChain.lean#L12871) |
| 757 | [duplicate](FullChain.lean#L12880) |
| 758 | [retainedMember](FullChain.lean#L12886) |
| 759 | [construct](FullChain.lean#L12895) |
| 760 | [lower](FullChain.lean#L12910) |
| 761 | [designIff](FullChain.lean#L12918) |
| 762 | [twoShifts](FullChain.lean#L12925) |
| 763 | [envelopeIff](FullChain.lean#L12945) |
| 764 | [allVariants](FullChain.lean#L12965) |
| 765 | [adversarialSwitch](FullChain.lean#L12989) |
| 766 | [noLastPrivilege](FullChain.lean#L12999) |
| 767 | [noCompulsion](FullChain.lean#L13003) |
| 768 | [panelIff](FullChain.lean#L13013) |
| 769 | [gap](FullChain.lean#L13044) |
| 770 | [threatened](FullChain.lean#L13050) |
| 771 | [geometryIff](FullChain.lean#L13060) |
| 772 | [familyIff](FullChain.lean#L13082) |
| 773 | [across](FullChain.lean#L13095) |
| 774 | [hiddenRevision](FullChain.lean#L13125) |
| 775 | [pathsHead](FullChain.lean#L13159) |
| 776 | [suppression](FullChain.lean#L13164) |
| 777 | [stopExact](FullChain.lean#L13177) |
| 778 | [serviceIff](FullChain.lean#L13188) |
| 779 | [noSignal](FullChain.lean#L13198) |
| 780 | [refusalIff](FullChain.lean#L13203) |
| 781 | [durableIff](FullChain.lean#L13234) |
| 782 | [inverse](FullChain.lean#L13247) |
| 783 | [rowsFive](FullChain.lean#L13271) |
| 784 | [rowsSeven](FullChain.lean#L13273) |
| 785 | [iffFive](FullChain.lean#L13276) |
| 786 | [iffSeven](FullChain.lean#L13278) |
| 787 | [twoWriters](FullChain.lean#L13281) |
| 788 | [firstTwoWindows](FullChain.lean#L13283) |
| 789 | [thirdWindow](FullChain.lean#L13285) |
| 790 | [instrumentFive](FullChain.lean#L13289) |
| 791 | [instrumentSeven](FullChain.lean#L13293) |
| 792 | [corresponds](FullChain.lean#L13330) |
| 793 | [nonempty](FullChain.lean#L13338) |
| 794 | [schedule](FullChain.lean#L13344) |
| 795 | [live](FullChain.lean#L13348) |
| 796 | [changeAny](FullChain.lean#L13368) |
| 797 | [cannotShorten](FullChain.lean#L13373) |
| 798 | [noOverwrite](FullChain.lean#L13379) |
| 799 | [actualPositive](FullChain.lean#L13384) |
| 800 | [single](FullChain.lean#L13412) |
| 801 | [cat](FullChain.lean#L13415) |
| 802 | [next](FullChain.lean#L13420) |
| 803 | [sumBound](FullChain.lean#L13424) |
| 804 | [sound](FullChain.lean#L13433) |
| 805 | [attainable](FullChain.lean#L13438) |
| 806 | [sharpPotential](FullChain.lean#L13454) |
| 807 | [capIff](FullChain.lean#L13474) |
| 808 | [finiteIff](FullChain.lean#L13484) |
| 809 | [profitableReturn](FullChain.lean#L13492) |
| 810 | [climb](FullChain.lean#L13501) |
| 811 | [noCeiling](FullChain.lean#L13509) |
| 812 | [motion](FullChain.lean#L13514) |
| 813 | [transfer](FullChain.lean#L13530) |
| 814 | [expansionRefines](FullChain.lean#L13549) |
| 815 | [runsForever](FullChain.lean#L13556) |
| 816 | [replay](FullChain.lean#L13559) |
| 817 | [unchanged](FullChain.lean#L13567) |
| 818 | [scripts](FullChain.lean#L13596) |
| 819 | [scriptWitness](FullChain.lean#L13604) |
| 820 | [exactIff](FullChain.lean#L13616) |
| 821 | [independent](FullChain.lean#L13630) |
| 822 | [reusable](FullChain.lean#L13636) |
| 823 | [add](FullChain.lean#L13678) |
| 824 | [totalMono](FullChain.lean#L13684) |
| 825 | [credit](FullChain.lean#L13691) |
| 826 | [bestGe](FullChain.lean#L13695) |
| 827 | [chosen](FullChain.lean#L13706) |
| 828 | [inc](FullChain.lean#L13718) |
| 829 | [earns](FullChain.lean#L13729) |
| 830 | [finiteHeight](FullChain.lean#L13735) |
| 831 | [keep](FullChain.lean#L13750) |
| 832 | [sumWitness](FullChain.lean#L13761) |
| 833 | [realize](FullChain.lean#L13773) |
| 834 | [depthIff](FullChain.lean#L13787) |
| 835 | [soundPrices](FullChain.lean#L13797) |
| 836 | [older](FullChain.lean#L13818) |
| 837 | [spent](FullChain.lean#L13821) |
| 838 | [inSeed](FullChain.lean#L13827) |
| 839 | [saturates](FullChain.lean#L13829) |
| 840 | [raises](FullChain.lean#L13846) |
| 841 | [predecessor](FullChain.lean#L13856) |
| 842 | [lengthBound](FullChain.lean#L13885) |
| 843 | [cutoff](FullChain.lean#L13904) |
| 844 | [testIff](FullChain.lean#L13919) |
| 845 | [exactBudget](FullChain.lean#L13926) |
| 846 | [tightIff](FullChain.lean#L13932) |
| 847 | [unbounded](FullChain.lean#L13939) |
| 848 | [localIff](FullChain.lean#L13956) |
| 849 | [policyIff](FullChain.lean#L13994) |
| 850 | [guardSound](FullChain.lean#L14017) |
| 851 | [includes](FullChain.lean#L14023) |
| 852 | [each](FullChain.lean#L14040) |
| 853 | [switching](FullChain.lean#L14054) |
| 854 | [spend](FullChain.lean#L14084) |
| 855 | [specialize](FullChain.lean#L14093) |
| 856 | [sizeIff](FullChain.lean#L14104) |
| 857 | [leastDomains](FullChain.lean#L14129) |
| 858 | [finiteHardware](FullChain.lean#L14141) |
| 859 | [sufficient](FullChain.lean#L14156) |
| 860 | [computed](FullChain.lean#L14190) |
| 861 | [table](FullChain.lean#L14193) |
| 862 | [localCheck](FullChain.lean#L14195) |
| 863 | [passes](FullChain.lean#L14198) |
| 864 | [derived](FullChain.lean#L14203) |
| 865 | [four](FullChain.lean#L14207) |
| 866 | [two](FullChain.lean#L14211) |
| 867 | [domains](FullChain.lean#L14215) |
| 868 | [circuit](FullChain.lean#L14219) |
| 869 | [previousBoard](FullChain.lean#L14227) |
| 870 | [repurpose](FullChain.lean#L14240) |
| 871 | [losesEveryFiniteBoard](FullChain.lean#L14253) |
| 872 | [spec](FullChain.lean#L14268) |
| 873 | [growth](FullChain.lean#L14271) |
| 874 | [beyond](FullChain.lean#L14275) |
| 875 | [simultaneously](FullChain.lean#L14282) |
| 876 | [backwards](FullChain.lean#L14321) |
| 877 | [weakenItem](FullChain.lean#L14325) |
| 878 | [shrink](FullChain.lean#L14331) |
| 879 | [departure](FullChain.lean#L14336) |
| 880 | [noPositive](FullChain.lean#L14354) |
| 881 | [tableIff](FullChain.lean#L14361) |
| 882 | [redOnly](FullChain.lean#L14374) |
| 883 | [blueOnly](FullChain.lean#L14380) |
| 884 | [pooled](FullChain.lean#L14386) |
| 885 | [accelerating](FullChain.lean#L14395) |
| 886 | [liftWalk](FullChain.lean#L14416) |
| 887 | [collectIff](FullChain.lean#L14422) |
| 888 | [reserveIff](FullChain.lean#L14449) |
| 889 | [peakOnly](FullChain.lean#L14468) |
| 890 | [repeated](FullChain.lean#L14472) |
| 891 | [projects](FullChain.lean#L14496) |
| 892 | [allowed](FullChain.lean#L14515) |
| 893 | [scripts](FullChain.lean#L14524) |
| 894 | [exact](FullChain.lean#L14533) |
| 895 | [criterion](FullChain.lean#L14540) |
| 896 | [forMenus](FullChain.lean#L14543) |
| 897 | [uniformAuthority](FullChain.lean#L14551) |
| 898 | [obey](FullChain.lean#L14566) |
| 899 | [invariantOutput](FullChain.lean#L14572) |
| 900 | [traceMatch](FullChain.lean#L14575) |
| 901 | [ceilingTransfers](FullChain.lean#L14594) |
| 902 | [sharpTransfer](FullChain.lean#L14600) |
| 903 | [notUnrestricted](FullChain.lean#L14606) |
| 904 | [localConservation](FullChain.lean#L14617) |
| 905 | [oneLeaf](FullChain.lean#L14625) |
| 906 | [rootConservation](FullChain.lean#L14628) |
| 907 | [independentGrowth](FullChain.lean#L14641) |
| 908 | [rich](FullChain.lean#L14652) |
| 909 | [newRootBreaks](FullChain.lean#L14662) |
| 910 | [maximumPath](FullChain.lean#L14682) |
| 911 | [omissionPath](FullChain.lean#L14692) |
| 912 | [racePath](FullChain.lean#L14698) |
| 913 | [alternatePath](FullChain.lean#L14708) |
| 914 | [recorded5](FullChain.lean#L14716) |
| 915 | [recorded7](FullChain.lean#L14719) |
| 916 | [handoff](FullChain.lean#L14723) |
| 917 | [joint](FullChain.lean#L14726) |
