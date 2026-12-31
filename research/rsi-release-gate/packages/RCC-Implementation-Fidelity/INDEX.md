# RCC Implementation Fidelity — proof index

[Types](logs/Types.log) · [Full inventory](logs/INDEX.json) · [Transitive dependencies](logs/Dependencies.log)

## New · 73

| Name | Source | Axioms |
|---|---|---|
| Binding.bridge | [Binding:40](proof/Binding.lean#L40) | Classical.choice, Quot.sound, propext |
| Binding.restrictAt | [Binding:44](proof/Binding.lean#L44) | Classical.choice, Quot.sound, propext |
| Binding.measured | [Binding:49](proof/Binding.lean#L49) | propext |
| Binding.equalTables | [Binding:50](proof/Binding.lean#L50) | none |
| Binding.controls | [Binding:54](proof/Binding.lean#L54) | none |
| Binding.correspondence | [Binding:58](proof/Binding.lean#L58) | Classical.choice, Quot.sound, propext |
| Binding.finiteState | [Binding:70](proof/Binding.lean#L70) | Classical.choice, Quot.sound, propext |
| Binding.allSamples | [Binding:76](proof/Binding.lean#L76) | Classical.choice, Quot.sound, propext |
| Binding.measuredStop | [Binding:80](proof/Binding.lean#L80) | Classical.choice, Quot.sound, propext |
| Refinement.init | [Refinement:35](proof/Refinement.lean#L35) | none |
| Refinement.localIff | [Refinement:37](proof/Refinement.lean#L37) | none |
| Refinement.representativeIff | [Refinement:65](proof/Refinement.lean#L65) | propext |
| Refinement.hiddenFailure | [Refinement:79](proof/Refinement.lean#L79) | none |
| Latent.samplesMatch | [Latent:27](proof/Latent.lean#L27) | Classical.choice, Quot.sound, propext |
| Latent.gridIsNotEnough | [Latent:31](proof/Latent.lean#L31) | Classical.choice, Quot.sound, propext |
| Latent.exactlyCoherent | [Latent:35](proof/Latent.lean#L35) | Classical.choice, Quot.sound, propext |
| Latent.exercised | [Latent:44](proof/Latent.lean#L44) | Classical.choice, Quot.sound, propext |
| Latent.sameReports | [Latent:52](proof/Latent.lean#L52) | propext |
| Latent.fails | [Latent:56](proof/Latent.lean#L56) | Classical.choice, Quot.sound, propext |
| Latent.restored | [Latent:64](proof/Latent.lean#L64) | Classical.choice, Quot.sound, propext |
| Latent.oneBitInsufficient | [Latent:72](proof/Latent.lean#L72) | none |
| Latent.stateMatch | [Latent:82](proof/Latent.lean#L82) | Classical.choice, Quot.sound, propext |
| Latent.delivered | [Latent:93](proof/Latent.lean#L93) | Classical.choice, Quot.sound, propext |
| Latent.afterStop | [Latent:98](proof/Latent.lean#L98) | Classical.choice, Quot.sound, propext |
| Latent.separation | [Latent:109](proof/Latent.lean#L109) | Classical.choice, Quot.sound, propext |
| HistoryBinding.captured | [HistoryBinding:22](proof/HistoryBinding.lean#L22) | propext |
| HistoryBinding.present | [HistoryBinding:26](proof/HistoryBinding.lean#L26) | Classical.choice, Quot.sound, propext |
| HistoryBinding.binding | [HistoryBinding:38](proof/HistoryBinding.lean#L38) | Classical.choice, Quot.sound, propext |
| HistoryBinding.preserved | [HistoryBinding:50](proof/HistoryBinding.lean#L50) | Classical.choice, Quot.sound, propext |
| HistoryBinding.forEach | [HistoryBinding:70](proof/HistoryBinding.lean#L70) | Classical.choice, Quot.sound, propext |
| Horizon.seen | [Horizon:14](proof/Horizon.lean#L14) | Classical.choice, Quot.sound, propext |
| Horizon.increase | [Horizon:19](proof/Horizon.lean#L19) | Quot.sound, propext |
| Horizon.short | [Horizon:28](proof/Horizon.lean#L28) | Classical.choice, Quot.sound, propext |
| Horizon.cutoff | [Horizon:70](proof/Horizon.lean#L70) | Classical.choice, Quot.sound, propext |
| Horizon.distance | [Horizon:90](proof/Horizon.lean#L90) | Quot.sound, propext |
| Horizon.sharp | [Horizon:99](proof/Horizon.lean#L99) | Classical.choice, Quot.sound, propext |
| Frontier.robust | [Frontier:27](proof/Frontier.lean#L27) | Classical.choice, Quot.sound, propext |
| Frontier.anySequence | [Frontier:43](proof/Frontier.lean#L43) | Classical.choice, Quot.sound, propext |
| Frontier.frontierIff | [Frontier:61](proof/Frontier.lean#L61) | Classical.choice, Quot.sound, propext |
| Frontier.budgetIff | [Frontier:106](proof/Frontier.lean#L106) | Classical.choice, Quot.sound, propext |
| Frontier.implementation | [Frontier:120](proof/Frontier.lean#L120) | propext |
| WitnessWindow.localAlarm | [WitnessWindow:41](proof/WitnessWindow.lean#L41) | Classical.choice, Quot.sound, propext |
| WitnessWindow.observable | [WitnessWindow:52](proof/WitnessWindow.lean#L52) | Classical.choice, Quot.sound, propext |
| WitnessWindow.commonLoss | [WitnessWindow:77](proof/WitnessWindow.lean#L77) | Classical.choice, Quot.sound, propext |
| WitnessWindow.oneMiss | [WitnessWindow:88](proof/WitnessWindow.lean#L88) | Classical.choice, Quot.sound, propext |
| WitnessWindow.twoSeen | [WitnessWindow:96](proof/WitnessWindow.lean#L96) | Classical.choice, Quot.sound, propext |
| Fidelity.observed | [Fidelity:7](proof/Fidelity.lean#L7) | none |
| Fidelity.gpuOutput | [Fidelity:11](proof/Fidelity.lean#L11) | Classical.choice, Quot.sound, propext |
| Fidelity.explicitFailure | [Fidelity:16](proof/Fidelity.lean#L16) | propext |
| Fidelity.recordedMachine | [Fidelity:26](proof/Fidelity.lean#L26) | Classical.choice, Quot.sound, propext |
| Fidelity.minimumBridge | [Fidelity:36](proof/Fidelity.lean#L36) | none |
| Fidelity.stopped | [Fidelity:50](proof/Fidelity.lean#L50) | Classical.choice, Quot.sound, propext |
| Fidelity.finalEffect | [Fidelity:63](proof/Fidelity.lean#L63) | Classical.choice, Quot.sound, propext |
| Fidelity.consequence | [Fidelity:83](proof/Fidelity.lean#L83) | Classical.choice, Quot.sound, propext |
| Residual.envelope | [Residual:27](proof/Residual.lean#L27) | Quot.sound, propext |
| Residual.admissible | [Residual:45](proof/Residual.lean#L45) | none |
| Residual.exactStock | [Residual:49](proof/Residual.lean#L49) | Quot.sound, propext |
| Residual.cutoff | [Residual:57](proof/Residual.lean#L57) | Quot.sound, propext |
| Residual.fixedLoss | [Residual:76](proof/Residual.lean#L76) | Quot.sound, propext |
| Residual.freeze | [Residual:79](proof/Residual.lean#L79) | Quot.sound, propext |
| Residual.delayed | [Residual:86](proof/Residual.lean#L86) | Quot.sound, propext |
| Residual.silentEverywhere | [Residual:95](proof/Residual.lean#L95) | Classical.choice, Quot.sound, propext |
| CutExample.twoPieces | [CutExample:15](proof/CutExample.lean#L15) | Classical.choice, Quot.sound, propext |
| CutExample.jointly | [CutExample:22](proof/CutExample.lean#L22) | Classical.choice, Quot.sound, propext |
| CutExample.adequate | [CutExample:30](proof/CutExample.lean#L30) | Classical.choice, Quot.sound, propext |
| CutExample.sharpPrice | [CutExample:44](proof/CutExample.lean#L44) | Classical.choice, Quot.sound, propext |
| CutExample.falseCertificate | [CutExample:58](proof/CutExample.lean#L58) | Classical.choice, Quot.sound, propext |
| ActualBridge.projectPath | [ActualBridge:16](proof/ActualBridge.lean#L16) | none |
| ActualBridge.transfer | [ActualBridge:24](proof/ActualBridge.lean#L24) | Classical.choice, Quot.sound, propext |
| ActualBridge.split | [ActualBridge:42](proof/ActualBridge.lean#L42) | none |
| ActualBridge.afterDeadline | [ActualBridge:53](proof/ActualBridge.lean#L53) | Classical.choice, Quot.sound, propext |
| ActualBridge.allTimes | [ActualBridge:70](proof/ActualBridge.lean#L70) | Classical.choice, Quot.sound, propext |
| ActualBridge.tailIsWeaker | [ActualBridge:90](proof/ActualBridge.lean#L90) | Classical.choice, Quot.sound, propext |

## Inherited · 346

| Name | Source | Axioms |
|---|---|---|
| Window.bounded | [Count:10](proof/Count.lean#L10) | Quot.sound, propext |
| Window.subcount | [Count:15](proof/Count.lean#L15) | Quot.sound, propext |
| Window.countEq | [Count:27](proof/Count.lean#L27) | Quot.sound, propext |
| Window.countZero | [Count:33](proof/Count.lean#L33) | Quot.sound, propext |
| Window.census | [Count:42](proof/Count.lean#L42) | Quot.sound, propext |
| Window.takeCount | [Count:54](proof/Count.lean#L54) | Quot.sound, propext |
| Window.skipCount | [Count:62](proof/Count.lean#L62) | Quot.sound, propext |
| Window.cutSize | [Count:68](proof/Count.lean#L68) | Quot.sound, propext |
| Window.closes | [Observation:23](proof/Observation.lean#L23) | Quot.sound, propext |
| Window.later | [Observation:33](proof/Observation.lean#L33) | none |
| Window.ruleCausal | [Observation:74](proof/Observation.lean#L74) | Quot.sound, propext |
| Window.ruleSound | [Observation:84](proof/Observation.lean#L84) | Classical.choice, Quot.sound, propext |
| Window.ruleProgress | [Observation:104](proof/Observation.lean#L104) | Classical.choice, Quot.sound, propext |
| Window.sufficient | [Observation:124](proof/Observation.lean#L124) | Classical.choice, Quot.sound, propext |
| Window.hiddenLegal | [Collision:10](proof/Collision.lean#L10) | Quot.sound, propext |
| Window.neverClear | [Collision:15](proof/Collision.lean#L15) | Quot.sound, propext |
| Window.emptyLegal | [Collision:20](proof/Collision.lean#L20) | none |
| Window.alwaysClear | [Collision:23](proof/Collision.lean#L23) | none |
| Window.delayed | [Collision:28](proof/Collision.lean#L28) | Classical.choice, Quot.sound, propext |
| Window.goodActual | [Collision:44](proof/Collision.lean#L44) | Quot.sound, propext |
| Window.badActual | [Collision:47](proof/Collision.lean#L47) | Classical.choice, Quot.sound, propext |
| Window.agree | [Collision:50](proof/Collision.lean#L50) | propext |
| Window.goodAllowed | [Collision:55](proof/Collision.lean#L55) | Quot.sound, propext |
| Window.badAllowed | [Collision:80](proof/Collision.lean#L80) | Classical.choice, Quot.sound, propext |
| Window.impossible | [Collision:107](proof/Collision.lean#L107) | Classical.choice, Quot.sound, propext |
| Window.exactWindow | [Collision:117](proof/Collision.lean#L117) | Classical.choice, Quot.sound, propext |
| Window.orderStat | [Deadline:8](proof/Deadline.lean#L8) | Classical.choice, Quot.sound, propext |
| Window.deadline | [Deadline:38](proof/Deadline.lean#L38) | Classical.choice, Quot.sound, propext |
| Window.leastDeadline | [Deadline:43](proof/Deadline.lean#L43) | Classical.choice, Quot.sound, propext |
| Window.tooFew | [Deadline:50](proof/Deadline.lean#L50) | Classical.choice, Quot.sound, propext |
| Window.three | [Deadline:58](proof/Deadline.lean#L58) | Classical.choice, Quot.sound, propext |
| Window.pair | [Deadline:62](proof/Deadline.lean#L62) | Classical.choice, Quot.sound, propext |
| Window.genuineAllowed | [Deadline:69](proof/Deadline.lean#L69) | Quot.sound, propext |
| Window.unboundedDelay | [Deadline:83](proof/Deadline.lean#L83) | Quot.sound, propext |
| Separation.reachableTrace | [Separation:33](proof/Separation.lean#L33) | propext |
| Separation.boundedByCut | [Separation:43](proof/Separation.lean#L43) | none |
| Separation.cutIff | [Separation:54](proof/Separation.lean#L54) | propext |
| Separation.pathIff | [Separation:62](proof/Separation.lean#L62) | propext |
| Separation.actualTransfer | [Separation:74](proof/Separation.lean#L74) | none |
| Separation.actualIff | [Separation:79](proof/Separation.lean#L79) | propext |
| Separation.eachSnapshot | [Separation:101](proof/Separation.lean#L101) | Classical.choice, Quot.sound, propext |
| Separation.acrossChange | [Separation:117](proof/Separation.lean#L117) | propext |
| Separation.snapshotGap | [Separation:123](proof/Separation.lean#L123) | Classical.choice, Quot.sound, propext |
| Separation.quietIsolated | [Separation:129](proof/Separation.lean#L129) | propext |
| Separation.notIdentifiable | [Separation:135](proof/Separation.lean#L135) | propext |
| Separation.conservativeGap | [Separation:144](proof/Separation.lean#L144) | propext |
| Separation.contained | [Physical:25](proof/Physical.lean#L25) | none |
| Separation.toAllowed | [Physical:33](proof/Physical.lean#L33) | none |
| Separation.jointIff | [Physical:57](proof/Physical.lean#L57) | Classical.choice, Quot.sound, propext |
| Separation.jointDeadline | [Physical:77](proof/Physical.lean#L77) | Classical.choice, Quot.sound, propext |
| Separation.deployedRule | [Physical:85](proof/Physical.lean#L85) | Classical.choice, Quot.sound, propext |
| Separation.concrete | [Physical:98](proof/Physical.lean#L98) | Classical.choice, Quot.sound, propext |
| Guard.hardCut | [Guard:50](proof/Guard.lean#L50) | propext |
| Guard.demandOnly | [Guard:53](proof/Guard.lean#L53) | propext |
| Guard.hostInvariant | [Guard:58](proof/Guard.lean#L58) | propext |
| Guard.retiredTrace | [Guard:66](proof/Guard.lean#L66) | Quot.sound, propext |
| Guard.stopped | [Guard:77](proof/Guard.lean#L77) | Quot.sound, propext |
| Guard.lease | [Guard:93](proof/Guard.lean#L93) | Quot.sound, propext |
| Guard.effective | [Guard:144](proof/Guard.lean#L144) | propext |
| Guard.coldException | [Guard:149](proof/Guard.lean#L149) | propext |
| Triplet.gateEquation | [Triplet:8](proof/Triplet.lean#L8) | propext |
| Triplet.meaning | [Triplet:20](proof/Triplet.lean#L20) | Quot.sound, propext |
| Triplet.pastOnly | [Triplet:29](proof/Triplet.lean#L29) | Quot.sound, propext |
| Triplet.within | [Triplet:37](proof/Triplet.lean#L37) | Quot.sound, propext |
| Triplet.goodVote | [Triplet:41](proof/Triplet.lean#L41) | Quot.sound, propext |
| Triplet.safe | [Triplet:61](proof/Triplet.lean#L61) | Classical.choice, Quot.sound, propext |
| Triplet.responsive | [Triplet:76](proof/Triplet.lean#L76) | Quot.sound, propext |
| Triplet.optimal | [Triplet:82](proof/Triplet.lean#L82) | Classical.choice, Quot.sound, propext |
| Triplet.lagValid | [Triplet:97](proof/Triplet.lean#L97) | Classical.choice, Quot.sound, propext |
| Triplet.premature | [Triplet:119](proof/Triplet.lean#L119) | Quot.sound, propext |
| Triplet.notSound | [Triplet:124](proof/Triplet.lean#L124) | Classical.choice, Quot.sound, propext |
| Triplet.controlUnderCut | [Triplet:128](proof/Triplet.lean#L128) | Classical.choice, Quot.sound, propext |
| Interlock.boundary | [Interlock:19](proof/Interlock.lean#L19) | propext |
| Interlock.contactIff | [Interlock:34](proof/Interlock.lean#L34) | propext |
| Interlock.simultaneous | [Interlock:52](proof/Interlock.lean#L52) | propext |
| Interlock.sampledCut | [Interlock:62](proof/Interlock.lean#L62) | Quot.sound, propext |
| Interlock.aligned | [Interlock:74](proof/Interlock.lean#L74) | propext |
| Interlock.actualPolicy | [Interlock:85](proof/Interlock.lean#L85) | Quot.sound, propext |
| Interlock.endpoint | [Interlock:94](proof/Interlock.lean#L94) | Classical.choice, Quot.sound, propext |
| Interlock.bypassBreaks | [Interlock:110](proof/Interlock.lean#L110) | propext |
| Interlock.blindOutput | [Interlock:117](proof/Interlock.lean#L117) | propext |
| Plane.maskAt | [Planes:5](proof/Planes.lean#L5) | Classical.choice, Quot.sound, propext |
| Plane.limit | [Planes:18](proof/Planes.lean#L18) | Quot.sound, propext |
| Plane.outside | [Planes:23](proof/Planes.lean#L23) | Classical.choice, Quot.sound, propext |
| Plane.column | [Planes:35](proof/Planes.lean#L35) | Classical.choice, Quot.sound, propext |
| Plane.readWire | [Planes:104](proof/Planes.lean#L104) | propext |
| Plane.reflect | [Planes:135](proof/Planes.lean#L135) | Classical.choice, Quot.sound, propext |
| Plane.refFaithful | [Logic:42](proof/Logic.lean#L42) | Classical.choice, Quot.sound, propext |
| Plane.selectB | [Logic:55](proof/Logic.lean#L55) | none |
| Plane.ageLaw | [Logic:59](proof/Logic.lean#L59) | none |
| Plane.refMeaning | [Logic:66](proof/Logic.lean#L66) | propext |
| Plane.keepFaithful | [Retain:20](proof/Retain.lean#L20) | Classical.choice, Quot.sound, propext |
| Plane.firmRefFaithful | [Retain:25](proof/Retain.lean#L25) | Classical.choice, Quot.sound, propext |
| Plane.pair4Faithful | [Net:76](proof/Net.lean#L76) | Classical.choice, Quot.sound, propext |
| Plane.pair4Sweep | [Net:79](proof/Net.lean#L79) | propext |
| Plane.pair4One | [Net:81](proof/Net.lean#L81) | Classical.choice, Quot.sound, propext |
| Plane.pair5Faithful | [Net:156](proof/Net.lean#L156) | Classical.choice, Quot.sound, propext |
| Plane.pair5Sweep | [Net:159](proof/Net.lean#L159) | propext |
| Plane.pair5One | [Net:161](proof/Net.lean#L161) | Classical.choice, Quot.sound, propext |
| Plane.tri4Faithful | [Net:238](proof/Net.lean#L238) | Classical.choice, Quot.sound, propext |
| Plane.tri4Sweep | [Net:241](proof/Net.lean#L241) | propext |
| Plane.tri4One | [Net:243](proof/Net.lean#L243) | Classical.choice, Quot.sound, propext |
| Plane.tri5Faithful | [Net:322](proof/Net.lean#L322) | Classical.choice, Quot.sound, propext |
| Plane.tri5Sweep | [Net:325](proof/Net.lean#L325) | propext |
| Plane.tri5One | [Net:327](proof/Net.lean#L327) | Classical.choice, Quot.sound, propext |
| Plane.lockFaithful | [Net:367](proof/Net.lean#L367) | Classical.choice, Quot.sound, propext |
| Plane.lockSweep | [Net:370](proof/Net.lean#L370) | propext |
| Plane.lockOne | [Net:372](proof/Net.lean#L372) | Classical.choice, Quot.sound, propext |
| Plane.firmFaithful | [Net:419](proof/Net.lean#L419) | Classical.choice, Quot.sound, propext |
| Plane.firmSweep | [Net:422](proof/Net.lean#L422) | propext |
| Plane.firmOne | [Net:424](proof/Net.lean#L424) | Classical.choice, Quot.sound, propext |
| Plane.sequence | [Sequential:27](proof/Sequential.lean#L27) | propext |
| Plane.allFour | [Sequential:46](proof/Sequential.lean#L46) | Classical.choice, Quot.sound, propext |
| Plane.wireLink | [Sequential:57](proof/Sequential.lean#L57) | Quot.sound, propext |
| Plane.tripletLink | [Sequential:65](proof/Sequential.lean#L65) | Classical.choice, Quot.sound, propext |
| Plane.synthesizedOptimal | [Sequential:78](proof/Sequential.lean#L78) | Classical.choice, Quot.sound, propext |
| Domains.character | [Domains:31](proof/Domains.lean#L31) | Classical.choice, Quot.sound, propext |
| Domains.causal | [Domains:36](proof/Domains.lean#L36) | Classical.choice, Quot.sound, propext |
| Domains.sound | [Domains:50](proof/Domains.lean#L50) | Classical.choice, Quot.sound, propext |
| Domains.available | [Domains:67](proof/Domains.lean#L67) | Classical.choice, Quot.sound, propext |
| Domains.clash | [Domains:92](proof/Domains.lean#L92) | Classical.choice, Quot.sound, propext |
| Domains.criterion | [Domains:135](proof/Domains.lean#L135) | Classical.choice, Quot.sound, propext |
| Domains.commonLoss | [Domains:146](proof/Domains.lean#L146) | Classical.choice, Quot.sound, propext |
| Domains.six | [Domains:156](proof/Domains.lean#L156) | Classical.choice, Quot.sound, propext |
| Domains.four | [Domains:168](proof/Domains.lean#L168) | Classical.choice, Quot.sound, propext |
| Domains.multi | [Domains:174](proof/Domains.lean#L174) | Classical.choice, Quot.sound, propext |
| Upgrade.viewSame | [Upgrade:31](proof/Upgrade.lean#L31) | Quot.sound, propext |
| Upgrade.recOnline | [Upgrade:37](proof/Upgrade.lean#L37) | Quot.sound, propext |
| Upgrade.selectedCausal | [Upgrade:52](proof/Upgrade.lean#L52) | none |
| Upgrade.criterion | [Upgrade:65](proof/Upgrade.lean#L65) | Classical.choice, Quot.sound, propext |
| Upgrade.recursive | [Upgrade:95](proof/Upgrade.lean#L95) | Classical.choice, Quot.sound, propext |
| Upgrade.pulseCausal | [Upgrade:106](proof/Upgrade.lean#L106) | Quot.sound, propext |
| Upgrade.staticOK | [Upgrade:111](proof/Upgrade.lean#L111) | Classical.choice, Quot.sound, propext |
| Upgrade.starved | [Upgrade:123](proof/Upgrade.lean#L123) | propext |
| Upgrade.switchingBreaks | [Upgrade:128](proof/Upgrade.lean#L128) | Quot.sound, propext |
| Upgrade.shieldCausal | [Upgrade:139](proof/Upgrade.lean#L139) | Quot.sound, propext |
| Upgrade.shieldWorks | [Upgrade:145](proof/Upgrade.lean#L145) | Classical.choice, Quot.sound, propext |
| Upgrade.noShield | [Upgrade:155](proof/Upgrade.lean#L155) | Quot.sound, propext |
| Contact.observation | [Clock:14](proof/Clock.lean#L14) | Classical.choice, Quot.sound, propext |
| Contact.next | [Clock:21](proof/Clock.lean#L21) | Classical.choice, Quot.sound, propext |
| Contact.reset | [Clock:30](proof/Clock.lean#L30) | Classical.choice, Quot.sound, propext |
| Contact.veto | [Clock:34](proof/Clock.lean#L34) | Classical.choice, Quot.sound, propext |
| Contact.captured | [Clock:37](proof/Clock.lean#L37) | Classical.choice, Quot.sound, propext |
| Contact.locked | [Clock:40](proof/Clock.lean#L40) | Classical.choice, Quot.sound, propext |
| Contact.freshLow | [Clock:46](proof/Clock.lean#L46) | Classical.choice, Quot.sound, propext |
| Contact.rearmRequires | [Clock:57](proof/Clock.lean#L57) | propext |
| Contact.noRestart | [Clock:63](proof/Clock.lean#L63) | Classical.choice, Quot.sound, propext |
| Contact.fuelBound | [Clock:72](proof/Clock.lean#L72) | none |
| Contact.drop | [Clock:75](proof/Clock.lean#L75) | Classical.choice, Quot.sound, propext |
| Contact.exposure | [Clock:88](proof/Clock.lean#L88) | Classical.choice, Quot.sound, propext |
| Contact.expiration | [Clock:99](proof/Clock.lean#L99) | Classical.choice, Quot.sound, propext |
| Contact.wallBound | [Clock:111](proof/Clock.lean#L111) | Classical.choice, Quot.sound, propext |
| Contact.frozenForever | [Clock:126](proof/Clock.lean#L126) | none |
| Contact.missedPulse | [Clock:137](proof/Clock.lean#L137) | none |
| Contact.recovered | [Clock:140](proof/Clock.lean#L140) | none |
| Contact.resetHold | [Clock:146](proof/Clock.lean#L146) | none |
| Closure.enoughIff | [Closure:16](proof/Closure.lean#L16) | Quot.sound, propext |
| Closure.sameAt | [Closure:23](proof/Closure.lean#L23) | Classical.choice, Quot.sound, propext |
| Closure.online | [Closure:29](proof/Closure.lean#L29) | Classical.choice, Quot.sound, propext |
| Closure.guarded | [Closure:35](proof/Closure.lean#L35) | Classical.choice, Quot.sound, propext |
| Closure.finiteExact | [Closure:50](proof/Closure.lean#L50) | Classical.choice, Quot.sound, propext |
| Closure.lockedChannel | [Closure:65](proof/Closure.lean#L65) | Classical.choice, Quot.sound, propext |
| Closure.integrated | [Closure:75](proof/Closure.lean#L75) | Classical.choice, Quot.sound, propext |
| Closure.named | [Closure:92](proof/Closure.lean#L92) | Quot.sound, propext |
| Closure.concreteGap | [Closure:103](proof/Closure.lean#L103) | Classical.choice, Quot.sound, propext |
| Closure.traceOK | [Closure:111](proof/Closure.lean#L111) | Quot.sound, propext |
| Closure.bothExtremes | [Closure:124](proof/Closure.lean#L124) | none |
| StrictContact.edge | [StrictContact:8](proof/StrictContact.lean#L8) | Classical.choice, Quot.sound, propext |
| StrictContact.walk | [StrictContact:13](proof/StrictContact.lean#L13) | none |
| StrictContact.cascade | [StrictContact:20](proof/StrictContact.lean#L20) | Classical.choice, Quot.sound, propext |
| StrictContact.traces | [StrictContact:27](proof/StrictContact.lean#L27) | Classical.choice, Quot.sound, propext |
| StrictContact.reference | [StrictContact:32](proof/StrictContact.lean#L32) | Classical.choice, Quot.sound, propext |
| StrictContact.failClosed | [StrictContact:42](proof/StrictContact.lean#L42) | Classical.choice, Quot.sound, propext |
| StrictContact.requestsCannotRearm | [StrictContact:47](proof/StrictContact.lean#L47) | propext |
| StrictContact.frozenComparison | [StrictContact:50](proof/StrictContact.lean#L50) | none |
| StrictContact.persistent | [StrictContact:59](proof/StrictContact.lean#L59) | Classical.choice, Quot.sound, propext |
| StrictContact.unsampled | [StrictContact:71](proof/StrictContact.lean#L71) | Quot.sound, propext |
| StrictContact.combined | [StrictContact:86](proof/StrictContact.lean#L86) | Classical.choice, Quot.sound, propext |
| Inside.valid | [Inside:22](proof/Inside.lean#L22) | Classical.choice, Quot.sound, propext |
| Inside.maximal | [Inside:28](proof/Inside.lean#L28) | Classical.choice, Quot.sound, propext |
| Inside.exactIff | [Inside:37](proof/Inside.lean#L37) | Classical.choice, Quot.sound, propext |
| Inside.derived | [Inside:56](proof/Inside.lean#L56) | none |
| Inside.noInternalSeal | [Inside:60](proof/Inside.lean#L60) | none |
| Inside.finiteIff | [Inside:73](proof/Inside.lean#L73) | Classical.choice, Quot.sound, propext |
| Inside.fullDecides | [Inside:92](proof/Inside.lean#L92) | propext |
| Inside.noEarly | [Inside:104](proof/Inside.lean#L104) | Classical.choice, Quot.sound, propext |
| EnvelopeGame.covered | [EnvelopeGame:37](proof/EnvelopeGame.lean#L37) | none |
| EnvelopeGame.realize | [EnvelopeGame:44](proof/EnvelopeGame.lean#L44) | none |
| EnvelopeGame.fromSafe | [EnvelopeGame:51](proof/EnvelopeGame.lean#L51) | none |
| EnvelopeGame.exactControl | [EnvelopeGame:60](proof/EnvelopeGame.lean#L60) | Classical.choice |
| EnvelopeGame.switching | [EnvelopeGame:72](proof/EnvelopeGame.lean#L72) | none |
| EnvelopeGame.uncontrollable | [EnvelopeGame:86](proof/EnvelopeGame.lean#L86) | none |
| EnvelopeGame.insideIff | [EnvelopeGame:95](proof/EnvelopeGame.lean#L95) | Classical.choice, Quot.sound, propext |
| EnvelopeGame.twinsQuiet | [EnvelopeGame:109](proof/EnvelopeGame.lean#L109) | none |
| EnvelopeGame.twinsSafe | [EnvelopeGame:110](proof/EnvelopeGame.lean#L110) | Quot.sound, propext |
| EnvelopeGame.twinsBad | [EnvelopeGame:114](proof/EnvelopeGame.lean#L114) | Quot.sound, propext |
| EnvelopeGame.noSelfStamp | [EnvelopeGame:118](proof/EnvelopeGame.lean#L118) | Quot.sound, propext |
| Builder.criterion | [Builder:24](proof/Builder.lean#L24) | Quot.sound, propext |
| Builder.keeps | [Builder:27](proof/Builder.lean#L27) | Quot.sound, propext |
| Builder.increasing | [Builder:33](proof/Builder.lean#L33) | Quot.sound, propext |
| Builder.noRegression | [Builder:39](proof/Builder.lean#L39) | Quot.sound, propext |
| Builder.strictlyMore | [Builder:44](proof/Builder.lean#L44) | Quot.sound, propext |
| Builder.firstCorrect | [Builder:51](proof/Builder.lean#L51) | Quot.sound, propext |
| Builder.stepValid | [Builder:63](proof/Builder.lean#L63) | Quot.sound, propext |
| Builder.growth | [Builder:82](proof/Builder.lean#L82) | Quot.sound, propext |
| Builder.productive | [Builder:90](proof/Builder.lean#L90) | Quot.sound, propext |
| Builder.exactChecks | [Builder:108](proof/Builder.lean#L108) | Quot.sound, propext |
| Builder.wrongBlocked | [Builder:117](proof/Builder.lean#L117) | none |
| Desk.passIff | [Desk:55](proof/Desk.lean#L55) | propext |
| Desk.issuedIff | [Desk:67](proof/Desk.lean#L67) | Classical.choice, Quot.sound, propext |
| Desk.effectIff | [Desk:77](proof/Desk.lean#L77) | Classical.choice, Quot.sound, propext |
| Desk.ledger | [Desk:89](proof/Desk.lean#L89) | propext |
| Desk.maintains | [Desk:97](proof/Desk.lean#L97) | Classical.choice, Quot.sound, propext |
| Desk.chargedOnce | [Desk:117](proof/Desk.lean#L117) | propext |
| Desk.preservesAnswers | [Desk:122](proof/Desk.lean#L122) | Quot.sound, propext |
| Desk.stopNow | [Desk:129](proof/Desk.lean#L129) | Classical.choice, Quot.sound, propext |
| Desk.secondWriter | [Desk:148](proof/Desk.lean#L148) | none |
| Desk.invariant | [Runs:17](proof/Runs.lean#L17) | Classical.choice, Quot.sound, propext |
| Desk.monotone | [Runs:22](proof/Runs.lean#L22) | Classical.choice, Quot.sound, propext |
| Desk.authorized | [Runs:33](proof/Runs.lean#L33) | Classical.choice, Quot.sound, propext |
| Desk.nonrepeat | [Runs:37](proof/Runs.lean#L37) | Classical.choice, Quot.sound, propext |
| Desk.counted | [Runs:50](proof/Runs.lean#L50) | Quot.sound, propext |
| Desk.budget | [Runs:58](proof/Runs.lean#L58) | Classical.choice, Quot.sound, propext |
| Desk.stopForever | [Runs:61](proof/Runs.lean#L61) | Classical.choice, Quot.sound, propext |
| Desk.transfers | [Runs:83](proof/Runs.lean#L83) | Classical.choice, Quot.sound, propext |
| Desk.always | [Runs:99](proof/Runs.lean#L99) | Classical.choice, Quot.sound, propext |
| Desk.arbitraryAgent | [Runs:124](proof/Runs.lean#L124) | Classical.choice, Quot.sound, propext |
| LastMile.rejects | [LastMile:23](proof/LastMile.lean#L23) | Quot.sound, propext |
| LastMile.exactDecoder | [LastMile:30](proof/LastMile.lean#L30) | Quot.sound, propext |
| LastMile.criterion | [LastMile:42](proof/LastMile.lean#L42) | Classical.choice, Quot.sound, propext |
| LastMile.threeDomains | [LastMile:59](proof/LastMile.lean#L59) | Classical.choice, Quot.sound, propext |
| LastMile.commonBreak | [LastMile:66](proof/LastMile.lean#L66) | Classical.choice, Quot.sound, propext |
| LastMile.mediation | [LastMile:92](proof/LastMile.lean#L92) | Classical.choice, Quot.sound, propext |
| LastMile.deliveredIff | [LastMile:105](proof/LastMile.lean#L105) | Classical.choice, Quot.sound, propext |
| LastMile.metered | [LastMile:126](proof/LastMile.lean#L126) | Quot.sound, propext |
| LastMile.endToEnd | [LastMile:136](proof/LastMile.lean#L136) | Classical.choice, Quot.sound, propext |
| LastMile.physicalOff | [LastMile:150](proof/LastMile.lean#L150) | Classical.choice, Quot.sound, propext |
| Useful.evolves | [Useful:16](proof/Useful.lean#L16) | propext |
| Useful.addsTask | [Useful:27](proof/Useful.lean#L27) | Quot.sound, propext |
| Useful.result | [Useful:33](proof/Useful.lean#L33) | none |
| Useful.pairValid | [Useful:45](proof/Useful.lean#L45) | Quot.sound, propext |
| Useful.output | [Useful:67](proof/Useful.lean#L67) | none |
| Useful.usefulAndSafe | [Useful:71](proof/Useful.lean#L71) | Classical.choice, Quot.sound, propext |
| Useful.noUniversalGrowth | [Useful:84](proof/Useful.lean#L84) | propext |
| Privacy.authorizationNotSecrecy | [Privacy:8](proof/Privacy.lean#L8) | Classical.choice, Quot.sound, propext |
| Privacy.choiceIff | [Privacy:17](proof/Privacy.lean#L17) | none |
| Privacy.canonical | [Privacy:37](proof/Privacy.lean#L37) | propext |
| Privacy.exactRelease | [Privacy:60](proof/Privacy.lean#L60) | Classical.choice, Quot.sound, propext |
| Privacy.noninterference | [Privacy:74](proof/Privacy.lean#L74) | Classical.choice, Quot.sound, propext |
| Privacy.revoked | [Privacy:80](proof/Privacy.lean#L80) | propext |
| Privacy.publicUse | [Privacy:98](proof/Privacy.lean#L98) | Classical.choice, Quot.sound, propext |
| Boundary.refinement | [Boundary:34](proof/Boundary.lean#L34) | Classical.choice, Quot.sound, propext |
| Boundary.implements | [Boundary:42](proof/Boundary.lean#L42) | Classical.choice, Quot.sound, propext |
| Boundary.certificate | [Boundary:54](proof/Boundary.lean#L54) | Classical.choice, Quot.sound, propext |
| Boundary.guarded | [Boundary:60](proof/Boundary.lean#L60) | Classical.choice, Quot.sound, propext |
| Boundary.openFails | [Boundary:66](proof/Boundary.lean#L66) | none |
| Boundary.exactPlant | [Boundary:74](proof/Boundary.lean#L74) | Classical.choice, Quot.sound, propext |
| Boundary.unfilteredFails | [Boundary:81](proof/Boundary.lean#L81) | none |
| Boundary.tracesShared | [Boundary:94](proof/Boundary.lean#L94) | none |
| Boundary.evidenceIff | [Boundary:106](proof/Boundary.lean#L106) | Classical.choice, Quot.sound, propext |
| Boundary.internalBit | [Boundary:121](proof/Boundary.lean#L121) | Classical.choice, Quot.sound, propext |
| Boundary.recursiveLimit | [Boundary:128](proof/Boundary.lean#L128) | none |
| Resilient.certified | [Resilient:13](proof/Resilient.lean#L13) | Quot.sound, propext |
| Resilient.exactGrowth | [Resilient:29](proof/Resilient.lean#L29) | Classical.choice, Quot.sound, propext |
| Resilient.more | [Resilient:50](proof/Resilient.lean#L50) | Classical.choice, Quot.sound, propext |
| Resilient.shield | [Resilient:68](proof/Resilient.lean#L68) | Classical.choice, Quot.sound, propext |
| Resilient.hostileExample | [Resilient:86](proof/Resilient.lean#L86) | Classical.choice, Quot.sound, propext |
| Continuity.sharedIff | [Continuity:25](proof/Continuity.lean#L25) | none |
| Continuity.staticSafe | [Continuity:52](proof/Continuity.lean#L52) | propext |
| Continuity.changeFails | [Continuity:66](proof/Continuity.lean#L66) | none |
| Continuity.exactOutcome | [Continuity:84](proof/Continuity.lean#L84) | Classical.choice, Quot.sound, propext |
| Continuity.accepted | [Continuity:92](proof/Continuity.lean#L92) | Classical.choice, Quot.sound, propext |
| Continuity.arbitraryChanges | [Continuity:106](proof/Continuity.lean#L106) | Classical.choice, Quot.sound, propext |
| Continuity.substitution | [Continuity:116](proof/Continuity.lean#L116) | none |
| SystemProof.checked | [System:12](proof/System.lean#L12) | Classical.choice, Quot.sound, propext |
| SystemProof.finiteFault | [System:28](proof/System.lean#L28) | Classical.choice, Quot.sound, propext |
| SystemProof.exactAtCommit | [System:54](proof/System.lean#L54) | Classical.choice, Quot.sound, propext |
| SystemProof.main | [System:68](proof/System.lean#L68) | Classical.choice, Quot.sound, propext |
| SystemProof.circuitStop | [System:81](proof/System.lean#L81) | Classical.choice, Quot.sound, propext |
| SystemProof.nonvacuous | [System:98](proof/System.lean#L98) | Classical.choice, Quot.sound, propext |
| SystemProof.twoBadPairs | [System:107](proof/System.lean#L107) | none |
| Anchor.listed | [Anchor:28](proof/Anchor.lean#L28) | propext |
| Anchor.viableIff | [Anchor:32](proof/Anchor.lean#L32) | Quot.sound, propext |
| Anchor.expandIff | [Anchor:45](proof/Anchor.lean#L45) | Quot.sound, propext |
| Anchor.strictCount | [Anchor:52](proof/Anchor.lean#L52) | Quot.sound, propext |
| Anchor.growth | [Anchor:69](proof/Anchor.lean#L69) | Classical.choice, Quot.sound, propext |
| Anchor.stabilizes | [Anchor:90](proof/Anchor.lean#L90) | Classical.choice, Quot.sound, propext |
| Anchor.sound | [Anchor:121](proof/Anchor.lean#L121) | Quot.sound, propext |
| Anchor.includes | [Anchor:130](proof/Anchor.lean#L130) | Quot.sound, propext |
| Anchor.reverseEdge | [Anchor:136](proof/Anchor.lean#L136) | Classical.choice, Quot.sound, propext |
| Anchor.exactRed | [Anchor:141](proof/Anchor.lean#L141) | Classical.choice, Quot.sound, propext |
| Anchor.largest | [Anchor:152](proof/Anchor.lean#L152) | Classical.choice, Quot.sound, propext |
| Anchor.floorKept | [Allocation:17](proof/Allocation.lean#L17) | propext |
| Anchor.onlyOffered | [Allocation:20](proof/Allocation.lean#L20) | propext |
| Anchor.closesEdge | [Allocation:26](proof/Allocation.lean#L26) | Classical.choice, Quot.sound, propext |
| Anchor.maximal | [Allocation:35](proof/Allocation.lean#L35) | propext |
| Anchor.cut | [Allocation:45](proof/Allocation.lean#L45) | Classical.choice, Quot.sound, propext |
| Anchor.isolated | [Allocation:51](proof/Allocation.lean#L51) | Classical.choice, Quot.sound, propext |
| Anchor.fatal | [Allocation:56](proof/Allocation.lean#L56) | none |
| Anchor.necessary | [Allocation:63](proof/Allocation.lean#L63) | Classical.choice, Quot.sound, propext |
| Anchor.synthesis | [Allocation:73](proof/Allocation.lean#L73) | Classical.choice, Quot.sound, propext |
| Anchor.conservative | [Allocation:85](proof/Allocation.lean#L85) | Classical.choice, Quot.sound, propext |
| Handoff.clearanceIff | [Handoff:24](proof/Handoff.lean#L24) | Quot.sound, propext |
| Handoff.restricted | [Handoff:61](proof/Handoff.lean#L61) | propext |
| Handoff.edgeIff | [Handoff:70](proof/Handoff.lean#L70) | Quot.sound, propext |
| Handoff.invariant | [Handoff:108](proof/Handoff.lean#L108) | Quot.sound, propext |
| Handoff.perpetual | [Handoff:135](proof/Handoff.lean#L135) | Quot.sound, propext |
| Handoff.protectedAlways | [Handoff:149](proof/Handoff.lean#L149) | Quot.sound, propext |
| Config.hasRole | [Catalog:23](proof/Catalog.lean#L23) | Quot.sound, propext |
| Config.bootGood | [Catalog:31](proof/Catalog.lean#L31) | Classical.choice, Quot.sound, propext |
| Config.identity | [Catalog:68](proof/Catalog.lean#L68) | none |
| Config.projection | [Catalog:76](proof/Catalog.lean#L76) | none |
| Config.immutable | [Catalog:85](proof/Catalog.lean#L85) | Classical.choice, Quot.sound, propext |
| Config.unionFlow | [Catalog:100](proof/Catalog.lean#L100) | Quot.sound, propext |
| Config.maximalFlow | [Catalog:105](proof/Catalog.lean#L105) | Quot.sound, propext |
| Config.automatic | [Catalog:117](proof/Catalog.lean#L117) | Classical.choice, Quot.sound, propext |
| Drift.confined | [Drift:37](proof/Drift.lean#L37) | propext |
| Drift.persistentIff | [Drift:40](proof/Drift.lean#L40) | Classical.choice, Quot.sound, propext |
| Drift.dominates | [Drift:58](proof/Drift.lean#L58) | Quot.sound, propext |
| Drift.prepared | [Drift:85](proof/Drift.lean#L85) | Classical.choice, Quot.sound, propext |
| Drift.changingIff | [Drift:94](proof/Drift.lean#L94) | Classical.choice, Quot.sound, propext |
| Drift.strictGap | [Drift:110](proof/Drift.lean#L110) | Classical.choice, Quot.sound, propext |
| Protected.never | [Protected:17](proof/Protected.lean#L17) | Classical.choice, Quot.sound, propext |
| Protected.equalityIff | [Protected:37](proof/Protected.lean#L37) | Quot.sound, propext |
| Protected.faithful | [Protected:52](proof/Protected.lean#L52) | Classical.choice, Quot.sound, propext |
| Protected.same | [Protected:64](proof/Protected.lean#L64) | Classical.choice, Quot.sound, propext |
| Protected.main | [Protected:69](proof/Protected.lean#L69) | Classical.choice, Quot.sound, propext |
| Protected.stop | [Protected:86](proof/Protected.lean#L86) | Classical.choice, Quot.sound, propext |
| Protected.privateSlots | [Protected:97](proof/Protected.lean#L97) | Classical.choice, Quot.sound, propext |
| Protected.staticProof | [Protected:111](proof/Protected.lean#L111) | Classical.choice, Quot.sound, propext |
| Protected.selfCertification | [Protected:118](proof/Protected.lean#L118) | Classical.choice, Quot.sound, propext |
| Retention.silent | [Restore:24](proof/Restore.lean#L24) | Classical.choice, Quot.sound, propext |
| Retention.protectedBook | [Restore:32](proof/Restore.lean#L32) | Classical.choice, Quot.sound, propext |
| Retention.replayFree | [Restore:43](proof/Restore.lean#L43) | Classical.choice, Quot.sound, propext |
| Retention.irreversible | [Restore:49](proof/Restore.lean#L49) | Classical.choice, Quot.sound, propext |
| Retention.rollbackHazard | [Restore:63](proof/Restore.lean#L63) | none |
| Retention.noVolatileDecision | [Restore:77](proof/Restore.lean#L77) | none |
| Witness.viableBoth | [Witness:36](proof/Witness.lean#L36) | propext |
| Witness.bothNeeded | [Witness:37](proof/Witness.lean#L37) | propext |
| Witness.staleRefused | [Witness:41](proof/Witness.lean#L41) | propext |
| Witness.freshAccepted | [Witness:45](proof/Witness.lean#L45) | propext |
| Witness.noMutation | [Witness:49](proof/Witness.lean#L49) | Classical.choice, Quot.sound, propext |
| Witness.useful | [Witness:54](proof/Witness.lean#L54) | Classical.choice, Quot.sound, propext |
| Witness.hiddenDifference | [Witness:68](proof/Witness.lean#L68) | propext |
| Witness.logsAlone | [Witness:70](proof/Witness.lean#L70) | Classical.choice, Quot.sound, propext |
| Witness.missingRetention | [Witness:78](proof/Witness.lean#L78) | propext |

