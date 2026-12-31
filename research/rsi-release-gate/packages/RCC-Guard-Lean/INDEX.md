# Lean proof index

Theorems and supporting lemmas only. See [all explicit declarations](logs/INDEX.json), [types](logs/Types.log) and [dependencies](logs/Dependencies.log).

| Declaration | Source | Axioms |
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
