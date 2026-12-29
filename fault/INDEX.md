# Fault invariant · 71 extension theorems and lemmas

[Lean statements](evidence/logs/Results.log) · [Source and transitive axiom index](evidence/logs/INDEX.json)

|Declaration|Source|Transitive axioms|
|---|---|---|
| DriftGuard.emptyMass | [Load.lean:17](lean/Load.lean#L17) | propext |
| DriftGuard.included | [Load.lean:19](lean/Load.lean#L19) | propext |
| DriftGuard.total | [Load.lean:27](lean/Load.lean#L27) | propext |
| DriftGuard.add | [Load.lean:29](lean/Load.lean#L29) | Quot.sound, propext |
| DriftGuard.Pulse.activeSub | [Load.lean:54](lean/Load.lean#L54) | propext |
| DriftGuard.Pulse.peakEq | [Load.lean:56](lean/Load.lean#L56) | Quot.sound, propext |
| DriftGuard.Pulse.lower | [Load.lean:60](lean/Load.lean#L60) | Quot.sound, propext |
| DriftGuard.Pulse.attain | [Load.lean:74](lean/Load.lean#L74) | Quot.sound, propext |
| DriftGuard.Pulse.exactTest | [Load.lean:87](lean/Load.lean#L87) | Quot.sound, propext |
| DriftGuard.maximum | [Profile.lean:6](lean/Profile.lean#L6) | Classical.choice, Quot.sound, propext |
| DriftGuard.Game.dominates | [Profile.lean:61](lean/Profile.lean#L61) | Quot.sound, propext |
| DriftGuard.Game.sound | [Profile.lean:73](lean/Profile.lean#L73) | Quot.sound, propext |
| DriftGuard.Game.extract | [Profile.lean:83](lean/Profile.lean#L83) | Classical.choice, Quot.sound, propext |
| DriftGuard.Game.least | [Profile.lean:122](lean/Profile.lean#L122) | Quot.sound, propext |
| DriftGuard.Game.fixed | [Profile.lean:130](lean/Profile.lean#L130) | Classical.choice, Quot.sound, propext |
| DriftGuard.Game.design | [Profile.lean:139](lean/Profile.lean#L139) | Classical.choice, Quot.sound, propext |
| DriftGuard.Continuation.step | [Distinction.lean:17](lean/Distinction.lean#L17) | Quot.sound, propext |
| DriftGuard.Continuation.forward | [Distinction.lean:35](lean/Distinction.lean#L35) | Quot.sound, propext |
| DriftGuard.Continuation.project | [Distinction.lean:46](lean/Distinction.lean#L46) | Classical.choice, Quot.sound, propext |
| DriftGuard.Continuation.backward | [Distinction.lean:57](lean/Distinction.lean#L57) | Classical.choice, Quot.sound, propext |
| DriftGuard.Continuation.equivalence | [Distinction.lean:69](lean/Distinction.lean#L69) | Classical.choice, Quot.sound, propext |
| DriftGuard.Floor.size | [MemoryFloor.lean:13](lean/MemoryFloor.lean#L13) | Quot.sound, propext |
| DriftGuard.Floor.strictValue | [MemoryFloor.lean:19](lean/MemoryFloor.lean#L19) | Quot.sound, propext |
| DriftGuard.Floor.intersection | [MemoryFloor.lean:29](lean/MemoryFloor.lean#L29) | propext |
| DriftGuard.Floor.diag | [MemoryFloor.lean:43](lean/MemoryFloor.lean#L43) | Quot.sound, propext |
| DriftGuard.Floor.totalBound | [MemoryFloor.lean:46](lean/MemoryFloor.lean#L46) | Quot.sound, propext |
| DriftGuard.Floor.agrees | [MemoryFloor.lean:56](lean/MemoryFloor.lean#L56) | Quot.sound, propext |
| DriftGuard.Floor.strictCross | [MemoryFloor.lean:76](lean/MemoryFloor.lean#L76) | Quot.sound, propext |
| DriftGuard.Floor.boundedLanguage | [MemoryFloor.lean:102](lean/MemoryFloor.lean#L102) | Quot.sound, propext |
| DriftGuard.Floor.recoverBit | [MemoryFloor.lean:109](lean/MemoryFloor.lean#L109) | Quot.sound, propext |
| DriftGuard.Floor.futureBit | [MemoryFloor.lean:123](lean/MemoryFloor.lean#L123) | Classical.choice, Quot.sound, propext |
| DriftGuard.Floor.injective | [MemoryFloor.lean:138](lean/MemoryFloor.lean#L138) | Classical.choice, Quot.sound, propext |
| DriftGuard.Floor.listed | [Bits.lean:5](lean/Bits.lean#L5) | propext |
| DriftGuard.Floor.number | [Bits.lean:7](lean/Bits.lean#L7) | Quot.sound, propext |
| DriftGuard.Floor.positiveAt | [Bits.lean:17](lean/Bits.lean#L17) | Quot.sound, propext |
| DriftGuard.Floor.selectEq | [Bits.lean:42](lean/Bits.lean#L42) | Classical.choice, Quot.sound, propext |
| DriftGuard.Floor.setAtEq | [Bits.lean:51](lean/Bits.lean#L51) | Classical.choice, Quot.sound, propext |
| DriftGuard.Floor.finiteCode | [Bits.lean:63](lean/Bits.lean#L63) | Classical.choice, Quot.sound, propext |
| DriftGuard.Floor.memory | [Bits.lean:80](lean/Bits.lean#L80) | Classical.choice, Quot.sound, propext |
| DriftGuard.sensor | [Banks.lean:11](lean/Banks.lean#L11) | Quot.sound, propext |
| DriftGuard.threshold | [Banks.lean:26](lean/Banks.lean#L26) | Classical.choice, Quot.sound, propext |
| DriftGuard.passing | [Banks.lean:48](lean/Banks.lean#L48) | Classical.choice, Quot.sound, propext |
| DriftGuard.smallBank | [Banks.lean:55](lean/Banks.lean#L55) | Quot.sound, propext |
| DriftGuard.Design.nested | [Banks.lean:99](lean/Banks.lean#L99) | propext |
| DriftGuard.Design.readyIff | [ClosureLaw.lean:37](lean/ClosureLaw.lean#L37) | Classical.choice, Quot.sound, propext |
| DriftGuard.Design.paths | [ClosureLaw.lean:54](lean/ClosureLaw.lean#L54) | Quot.sound, propext |
| DriftGuard.Design.clock | [ClosureLaw.lean:68](lean/ClosureLaw.lean#L68) | none |
| DriftGuard.Design.law | [ClosureLaw.lean:85](lean/ClosureLaw.lean#L85) | Classical.choice, Quot.sound, propext |
| DriftGuard.Design.main | [ClosureLaw.lean:104](lean/ClosureLaw.lean#L104) | Classical.choice, Quot.sound, propext |
| DriftGuard.Design.sharp | [ClosureLaw.lean:112](lean/ClosureLaw.lean#L112) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.sum | [ExamplePlant.lean:6](lean/ExamplePlant.lean#L6) | propext |
| DriftGuard.Alternating.Param.reviewAt | [ExamplePlant.lean:45](lean/ExamplePlant.lean#L45) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.Param.quota | [ExamplePlant.lean:60](lean/ExamplePlant.lean#L60) | Quot.sound, propext |
| DriftGuard.Alternating.Param.cap | [ExamplePlant.lean:72](lean/ExamplePlant.lean#L72) | Quot.sound, propext |
| DriftGuard.Alternating.Param.atPeak | [ExamplePlant.lean:80](lean/ExamplePlant.lean#L80) | Quot.sound, propext |
| DriftGuard.Alternating.Param.service | [ExamplePlant.lean:86](lean/ExamplePlant.lean#L86) | Quot.sound, propext |
| DriftGuard.Alternating.Param.visit | [ExamplePlant.lean:95](lean/ExamplePlant.lean#L95) | Quot.sound, propext |
| DriftGuard.Alternating.Param.cycles | [ExamplePlant.lean:101](lean/ExamplePlant.lean#L101) | Quot.sound, propext |
| DriftGuard.Alternating.Param.needed | [ExamplePlant.lean:116](lean/ExamplePlant.lean#L116) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.Param.bounded | [Repair.lean:6](lean/Repair.lean#L6) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.Param.enough | [Repair.lean:26](lean/Repair.lean#L26) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.Param.ruleIff | [Repair.lean:47](lean/Repair.lean#L47) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.Param.optimum | [Repair.lean:50](lean/Repair.lean#L50) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.sustainable | [Repair.lean:64](lean/Repair.lean#L64) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.aggressive | [Repair.lean:67](lean/Repair.lean#L67) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.repairGap | [Repair.lean:69](lean/Repair.lean#L69) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.bridgeGap | [Repair.lean:72](lean/Repair.lean#L72) | Classical.choice, Quot.sound, propext |
| DriftGuard.Alternating.slopeGap | [Repair.lean:76](lean/Repair.lean#L76) | Classical.choice, Quot.sound, propext |
| DriftGuard.Refute.rectangle | [Refute.lean:8](lean/Refute.lean#L8) | Quot.sound, propext |
| DriftGuard.Refute.copies | [Refute.lean:28](lean/Refute.lean#L28) | Quot.sound, propext |
| DriftGuard.Refute.surge | [Refute.lean:44](lean/Refute.lean#L44) | Classical.choice, Quot.sound, propext |
