# Integrated theorem index

See [types](evidence/bridge/Types.log), [transitive axioms](evidence/bridge/Axioms.log), [all snapshot occurrences](evidence/map.tsv) and the [strict Lua dependency index](evidence/catalog.json). This is not a sum across releases.

|Theorem|Source|Dependencies|
|---|---|---|
| Cross.observationIff | [Observable.lean:17](proof/Observable.lean#L17) | Classical.choice, Quot.sound, propext |
| Cross.observedFull | [Observable.lean:33](proof/Observable.lean#L33) | Classical.choice, Quot.sound, propext |
| Cross.visits | [Observable.lean:62](proof/Observable.lean#L62) | none |
| Cross.fixed | [Observable.lean:84](proof/Observable.lean#L84) | Classical.choice, Quot.sound, propext |
| Cross.residualIff | [Observable.lean:98](proof/Observable.lean#L98) | Classical.choice, Quot.sound, propext |
| Cross.Hidden.nesting | [Hidden.lean:18](proof/Hidden.lean#L18) | none |
| Cross.Hidden.seen | [Hidden.lean:22](proof/Hidden.lean#L22) | Classical.choice, Quot.sound, propext |
| Cross.Hidden.full | [Hidden.lean:51](proof/Hidden.lean#L51) | Classical.choice, Quot.sound, propext |
| Cross.Hidden.incompatible | [Hidden.lean:55](proof/Hidden.lean#L55) | Classical.choice, Quot.sound, propext |
| Cross.Hidden.strict | [Hidden.lean:73](proof/Hidden.lean#L73) | Classical.choice, Quot.sound, propext |
| Cross.Timing.forces | [Timing.lean:7](proof/Timing.lean#L7) | Quot.sound, propext |
| Cross.Timing.exact | [Timing.lean:23](proof/Timing.lean#L23) | Classical.choice, Quot.sound, propext |
| Cross.Timing.sixtySeven | [Timing.lean:60](proof/Timing.lean#L60) | Classical.choice, Quot.sound, propext |
| Cross.Timing.translated | [Timing.lean:65](proof/Timing.lean#L65) | Classical.choice, Quot.sound, propext |
| Cross.Timing.refusal | [Timing.lean:67](proof/Timing.lean#L67) | Classical.choice, Quot.sound, propext |
| Cross.Timing.halfSpeed | [Timing.lean:70](proof/Timing.lean#L70) | Classical.choice, Quot.sound, propext |
| Cross.Unified.extract | [Unified.lean:33](proof/Unified.lean#L33) | Classical.choice, Quot.sound, propext |
| Cross.Unified.joint | [Unified.lean:62](proof/Unified.lean#L62) | Classical.choice, Quot.sound, propext |
| Cross.Unified.transfer | [Unified.lean:104](proof/Unified.lean#L104) | none |
| Cross.Stress.uniform | [Stress.lean:9](proof/Stress.lean#L9) | Classical.choice, Quot.sound, propext |
| Cross.Stress.eventGuard | [Stress.lean:63](proof/Stress.lean#L63) | Quot.sound, propext |
| Cross.Stress.combined | [Stress.lean:69](proof/Stress.lean#L69) | Classical.choice, Quot.sound, propext |
| Cross.Stress.conversion | [Stress.lean:95](proof/Stress.lean#L95) | Classical.choice, Quot.sound, propext |
| Cross.Cost.nested | [Resources.lean:10](proof/Resources.lean#L10) | propext |
| Cross.Cost.separation | [Resources.lean:14](proof/Resources.lean#L14) | Classical.choice, Quot.sound, propext |
| Cross.Cost.jointPrice | [Resources.lean:53](proof/Resources.lean#L53) | Classical.choice, Quot.sound, propext |
| Cross.Cost.test | [Resources.lean:64](proof/Resources.lean#L64) | Classical.choice, Quot.sound, propext |
| Cross.Cost.commonFailure | [Resources.lean:76](proof/Resources.lean#L76) | Classical.choice, Quot.sound, propext |
| Cross.Physical.quorum | [Physical.lean:17](proof/Physical.lean#L17) | Classical.choice, Quot.sound, propext |
| Cross.Physical.operational | [Physical.lean:30](proof/Physical.lean#L30) | propext |
| Cross.Physical.failingEach | [Physical.lean:33](proof/Physical.lean#L33) | Quot.sound, propext |
| Cross.Physical.faultyAggregate | [Physical.lean:37](proof/Physical.lean#L37) | propext |
| Cross.Physical.noUniformPrice | [Physical.lean:42](proof/Physical.lean#L42) | Quot.sound, propext |
| Cross.Oracles.compact | [Physical.lean:50](proof/Physical.lean#L50) | propext |
| Cross.Oracles.offline | [Physical.lean:53](proof/Physical.lean#L53) | Classical.choice, Quot.sound, propext |
| Cross.Oracles.noOnline | [Physical.lean:57](proof/Physical.lean#L57) | none |
| Cross.CoverageLaw.unlimited | [CoverageLaw.lean:10](proof/CoverageLaw.lean#L10) | Classical.choice, Quot.sound, propext |
| Cross.CoverageLaw.stronger | [CoverageLaw.lean:22](proof/CoverageLaw.lean#L22) | Classical.choice, Quot.sound, propext |
| Cross.CoverageLaw.handover | [CoverageLaw.lean:29](proof/CoverageLaw.lean#L29) | Quot.sound, propext |
