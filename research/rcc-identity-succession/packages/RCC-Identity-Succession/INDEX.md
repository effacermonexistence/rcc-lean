# Identity succession · proof index

[Paper](README.md) · [한국어](REPORT.ko.md) · [372 indexed declarations](evidence/index.json) · [Types](evidence/types.log) · [Axioms](evidence/axioms.log)

A dash denotes no reported axiom dependencies. Counts include proof helpers.

## Added · 91

### Aliases.lean

Statement | Dependencies
---|---
[IS.blockers](proof/Aliases.lean#L15) | propext, Classical.choice, Quot.sound
[IS.base](proof/Aliases.lean#L33) | propext, Classical.choice, Quot.sound
[IS.broad](proof/Aliases.lean#L47) | propext, Classical.choice, Quot.sound
[IS.equivalent](proof/Aliases.lean#L55) | propext
[IS.stalled](proof/Aliases.lean#L68) | propext, Classical.choice, Quot.sound
[IS.reuse](proof/Aliases.lean#L78) | propext, Classical.choice, Quot.sound
[IS.binaryBase](proof/Aliases.lean#L105) | propext, Classical.choice, Quot.sound
[IS.binaryBound](proof/Aliases.lean#L147) | propext, Classical.choice, Quot.sound

### Lift.lean

Statement | Dependencies
---|---
[IS.Tile.fixed](proof/Lift.lean#L44) | —
[IS.Tile.cap](proof/Lift.lean#L49) | propext, Quot.sound
[IS.Tile.separate](proof/Lift.lean#L62) | —
[IS.Tile.fail](proof/Lift.lean#L73) | propext, Classical.choice, Quot.sound
[IS.Tile.publicWorks](proof/Lift.lean#L91) | propext, Classical.choice
[IS.Tile.dropCase](proof/Lift.lean#L106) | propext, Classical.choice, Quot.sound
[IS.Tile.force](proof/Lift.lean#L165) | propext, Classical.choice, Quot.sound

### Menu.lean

Statement | Dependencies
---|---
[IS.starCount](proof/Menu.lean#L66) | propext, Quot.sound
[IS.groupCount](proof/Menu.lean#L87) | propext, Quot.sound
[IS.sharpTwo](proof/Menu.lean#L102) | propext, Classical.choice, Quot.sound
[IS.sharpThree](proof/Menu.lean#L108) | propext, Classical.choice, Quot.sound
[IS.gap](proof/Menu.lean#L116) | propext, Quot.sound
[IS.inherited](proof/Menu.lean#L122) | propext

### Continuum.lean

Statement | Dependencies
---|---
[IS.Core.now](proof/Continuum.lean#L20) | —
[IS.Core.future](proof/Continuum.lean#L22) | Quot.sound
[IS.Core.invariantIff](proof/Continuum.lean#L27) | Quot.sound
[IS.Core.extend](proof/Continuum.lean#L51) | —
[IS.Core.continuationIff](proof/Continuum.lean#L57) | Quot.sound
[IS.Core.noGainInside](proof/Continuum.lean#L71) | —
[IS.Core.countdown](proof/Continuum.lean#L81) | propext, Quot.sound
[IS.Core.delayed](proof/Continuum.lean#L89) | propext, Quot.sound
[IS.Core.unpack](proof/Continuum.lean#L113) | —
[IS.Core.liveIff](proof/Continuum.lean#L123) | propext, Quot.sound
[IS.Core.improves](proof/Continuum.lean#L134) | propext, Quot.sound
[IS.Core.unbounded](proof/Continuum.lean#L145) | propext, Quot.sound
[IS.Core.mixed](proof/Continuum.lean#L152) | propext, Quot.sound

### Succession.lean

Statement | Dependencies
---|---
[IS.runIff](proof/Succession.lean#L13) | propext
[IS.finishes](proof/Succession.lean#L31) | —
[IS.Interface.keeps](proof/Succession.lean#L56) | —
[IS.Interface.operational](proof/Succession.lean#L69) | propext, Quot.sound
[IS.Interface.implementation](proof/Succession.lean#L92) | propext, Quot.sound
[IS.Interface.failureBound](proof/Succession.lean#L96) | propext, Classical.choice, Quot.sound

### Transfer.lean

Statement | Dependencies
---|---
[IS.Latch.immediate](proof/Transfer.lean#L20) | —
[IS.Latch.oneStep](proof/Transfer.lean#L24) | —
[IS.Latch.nextVersion](proof/Transfer.lean#L29) | Quot.sound
[IS.Latch.validIff](proof/Transfer.lean#L37) | Quot.sound
[IS.Latch.unending](proof/Transfer.lean#L47) | propext, Quot.sound
[IS.Latch.realizes](proof/Transfer.lean#L64) | propext, Quot.sound
[IS.Latch.transfer](proof/Transfer.lean#L79) | propext, Quot.sound
[IS.Latch.identical](proof/Transfer.lean#L90) | propext, Quot.sound
[IS.Latch.operationalTwo](proof/Transfer.lean#L94) | propext, Classical.choice, Quot.sound
[IS.Latch.operationalThree](proof/Transfer.lean#L99) | propext, Classical.choice, Quot.sound

### Rewrite.lean

Statement | Dependencies
---|---
[IS.Rewrite.total](proof/Rewrite.lean#L18) | —
[IS.Rewrite.notFrozen](proof/Rewrite.lean#L21) | propext, Quot.sound
[IS.Rewrite.cap](proof/Rewrite.lean#L26) | propext, Quot.sound
[IS.Rewrite.stuck](proof/Rewrite.lean#L39) | propext, Classical.choice, Quot.sound
[IS.Rewrite.openCase](proof/Rewrite.lean#L53) | propext, Classical.choice
[IS.Rewrite.smaller](proof/Rewrite.lean#L65) | propext, Classical.choice, Quot.sound
[IS.Rewrite.sharp](proof/Rewrite.lean#L104) | propext, Classical.choice, Quot.sound
[IS.Rewrite.operational](proof/Rewrite.lean#L124) | propext, Classical.choice, Quot.sound
[IS.Rewrite.penalty](proof/Rewrite.lean#L129) | propext, Quot.sound

### Dictionary.lean

Statement | Dependencies
---|---
[IS.Interface.noAliasCost](proof/Dictionary.lean#L18) | propext, Classical.choice
[IS.Interface.sameCertificates](proof/Dictionary.lean#L37) | propext, Classical.choice, Quot.sound
[IS.Interface.arbitraryMenu](proof/Dictionary.lean#L41) | propext, Classical.choice, Quot.sound
[IS.Interface.anyReply](proof/Dictionary.lean#L48) | propext, Classical.choice, Quot.sound
[IS.Replica.dictionary](proof/Dictionary.lean#L72) | propext, Quot.sound
[IS.Replica.collapse](proof/Dictionary.lean#L87) | propext, Classical.choice, Quot.sound
[IS.Replica.sharedSharp](proof/Dictionary.lean#L113) | propext, Classical.choice, Quot.sound
[IS.Replica.extra](proof/Dictionary.lean#L121) | propext, Quot.sound

### Tables.lean

Statement | Dependencies
---|---
[IS.Tables.fixed](proof/Tables.lean#L12) | —
[IS.Tables.cap](proof/Tables.lean#L15) | propext, Quot.sound
[IS.Tables.policy](proof/Tables.lean#L23) | —
[IS.Tables.equivalence](proof/Tables.lean#L43) | propext, Quot.sound
[IS.Tables.sim](proof/Tables.lean#L51) | propext
[IS.Tables.pull](proof/Tables.lean#L69) | propext, Classical.choice, Quot.sound
[IS.Tables.boolean](proof/Tables.lean#L94) | propext, Classical.choice, Quot.sound
[IS.Tables.ternary](proof/Tables.lean#L99) | propext, Classical.choice, Quot.sound
[IS.Tables.translate](proof/Tables.lean#L107) | —
[IS.Tables.lower](proof/Tables.lean#L113) | Classical.choice, Quot.sound
[IS.Tables.saturated](proof/Tables.lean#L141) | propext, Classical.choice, Quot.sound

### Indefinite.lean

Statement | Dependencies
---|---
[IS.Core.progress](proof/Indefinite.lean#L10) | —
[IS.Core.regionIff](proof/Indefinite.lean#L17) | Classical.choice
[IS.Core.necessary](proof/Indefinite.lean#L34) | propext, Quot.sound
[IS.Core.freeIff](proof/Indefinite.lean#L40) | propext, Classical.choice, Quot.sound
[IS.Core.finitePaths](proof/Indefinite.lean#L58) | propext, Quot.sound
[IS.Core.noInfinite](proof/Indefinite.lean#L73) | propext, Quot.sound
[IS.Core.unrestrictedButBlocked](proof/Indefinite.lean#L88) | propext, Classical.choice, Quot.sound

### Coordinates.lean

Statement | Dependencies
---|---
[IS.Coordinates.fixed](proof/Coordinates.lean#L21) | —
[IS.Coordinates.leaf](proof/Coordinates.lean#L27) | propext, Classical.choice, Quot.sound
[IS.Coordinates.fail](proof/Coordinates.lean#L56) | propext, Classical.choice, Quot.sound
[IS.Coordinates.visible](proof/Coordinates.lean#L73) | propext, Classical.choice
[IS.Coordinates.dropCase](proof/Coordinates.lean#L87) | propext, Classical.choice, Quot.sound
[IS.Coordinates.sharp](proof/Coordinates.lean#L149) | propext, Classical.choice, Quot.sound

## Retained · 114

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

### RCCBoundary.lean

Statement | Dependencies
---|---
[RCC.noUniformGuarantee](proof/RCCBoundary.lean#L22) | —
[RCC.someTaskCannotBeGuaranteed](proof/RCCBoundary.lean#L38) | propext, Classical.choice, Quot.sound
[RCC.exactCriterion](proof/RCCBoundary.lean#L53) | propext, Classical.choice, Quot.sound
[RCC.partialAccessCanStillBeExact](proof/RCCBoundary.lean#L98) | —
[RCC.hiddenTargetCannotBeGuaranteed](proof/RCCBoundary.lean#L107) | —

### Audit.lean

Statement | Dependencies
---|---
[IW.weaken](proof/Audit.lean#L31) | —
[IW.zero](proof/Audit.lean#L36) | —
[IW.split](proof/Audit.lean#L45) | propext, Classical.choice
[IW.leafExact](proof/Audit.lean#L63) | propext, Classical.choice, Quot.sound
[IW.leafActions](proof/Audit.lean#L87) | propext, Classical.choice, Quot.sound
[IW.slotParts](proof/Audit.lean#L112) | propext, Quot.sound
[IW.rebuild](proof/Audit.lean#L116) | propext, Quot.sound
[IW.perQuery](proof/Audit.lean#L119) | propext, Classical.choice, Quot.sound
[IW.iterate](proof/Audit.lean#L148) | propext, Classical.choice, Quot.sound
[IW.upper](proof/Audit.lean#L164) | propext, Classical.choice, Quot.sound

### Shadow.lean

Statement | Dependencies
---|---
[IW.Shadow.blanks](proof/Shadow.lean#L31) | propext
[IW.Shadow.impossible](proof/Shadow.lean#L37) | propext, Classical.choice
[IW.Shadow.known](proof/Shadow.lean#L50) | propext, Classical.choice
[IW.Shadow.absent](proof/Shadow.lean#L64) | propext, Classical.choice, Quot.sound
[IW.Shadow.missingIff](proof/Shadow.lean#L116) | propext, Classical.choice, Quot.sound

### Size.lean

Statement | Dependencies
---|---
[RCC.Battery.injectionSize](proof/Size.lean#L5) | propext, Quot.sound
[IW.Shadow.enumerate](proof/Size.lean#L47) | propext, Classical.choice, Quot.sound
[IW.Shadow.lower](proof/Size.lean#L77) | propext, Classical.choice, Quot.sound
[IW.Shadow.boolCount](proof/Size.lean#L96) | propext, Classical.choice, Quot.sound
[IW.Shadow.sharpBinary](proof/Size.lean#L106) | propext, Classical.choice, Quot.sound
[IW.Shadow.sharpActions](proof/Size.lean#L113) | propext, Classical.choice, Quot.sound

### Binary.lean

Statement | Dependencies
---|---
[IW.Binary.oneIff](proof/Binary.lean#L16) | propext, Classical.choice
[IW.Binary.collision](proof/Binary.lean#L31) | propext, Classical.choice, Quot.sound
[IW.Binary.forced](proof/Binary.lean#L47) | propext
[IW.Binary.one](proof/Binary.lean#L53) | propext, Classical.choice, Quot.sound
[IW.Binary.upperBits](proof/Binary.lean#L91) | propext, Classical.choice, Quot.sound

### TwoReply.lean

Statement | Dependencies
---|---
[IW.TwoReply.law](proof/TwoReply.lean#L30) | propext
[IW.TwoReply.bad](proof/TwoReply.lean#L45) | propext, Classical.choice, Quot.sound
[IW.TwoReply.publicWorks](proof/TwoReply.lean#L62) | propext, Classical.choice
[IW.TwoReply.recover](proof/TwoReply.lean#L77) | propext, Classical.choice, Quot.sound
[IW.TwoReply.classify](proof/TwoReply.lean#L136) | propext, Classical.choice, Quot.sound
[IW.TwoReply.tagBij](proof/TwoReply.lean#L147) | propext
[IW.TwoReply.sharp](proof/TwoReply.lean#L158) | propext, Classical.choice, Quot.sound

### Anchor.lean

Statement | Dependencies
---|---
[IW.perCell](proof/Anchor.lean#L11) | Classical.choice
[IW.reduction](proof/Anchor.lean#L28) | propext, Classical.choice, Quot.sound
[IW.Shadow.represent](proof/Anchor.lean#L51) | propext, Classical.choice, Quot.sound
[IW.Shadow.universal](proof/Anchor.lean#L66) | propext, Classical.choice, Quot.sound
[IW.Shadow.binaryRepresentation](proof/Anchor.lean#L91) | propext, Classical.choice, Quot.sound
[IW.TwoReply.represent](proof/Anchor.lean#L102) | propext, Classical.choice, Quot.sound
[IW.TwoReply.bitRepresentation](proof/Anchor.lean#L114) | propext, Classical.choice, Quot.sound

### Identity.lean

Statement | Dependencies
---|---
[IW.Identity.interiorIff](proof/Identity.lean#L13) | propext, Classical.choice, Quot.sound
[IW.Identity.sameBehavior](proof/Identity.lean#L25) | Quot.sound
[IW.Identity.hiddenLabel](proof/Identity.lean#L33) | Quot.sound
[IW.Identity.rebootWithoutLabel](proof/Identity.lean#L39) | Quot.sound
[IW.Identity.constantIff](proof/Identity.lean#L47) | propext, Quot.sound
[IW.Identity.endPair](proof/Identity.lean#L61) | propext, Classical.choice, Quot.sound
[IW.Identity.identityAudit](proof/Identity.lean#L82) | propext, Classical.choice, Quot.sound
[IW.Identity.faithful](proof/Identity.lean#L91) | propext
[IW.Identity.sameDecision](proof/Identity.lean#L99) | propext, Quot.sound
[IW.Identity.sharpProfiles](proof/Identity.lean#L109) | propext, Classical.choice, Quot.sound
[IW.Identity.sharpProfilesBit](proof/Identity.lean#L117) | propext, Classical.choice, Quot.sound

### Continuity.lean

Statement | Dependencies
---|---
[IW.Shadow.bitPersists](proof/Continuity.lean#L8) | propext
[IW.Shadow.noTime](proof/Continuity.lean#L13) | propext, Classical.choice, Quot.sound
[IW.Shadow.tagIndependent](proof/Continuity.lean#L37) | propext, Quot.sound
[IW.Shadow.addressHelps](proof/Continuity.lean#L41) | propext, Classical.choice, Quot.sound
[IW.Shadow.separateCopies](proof/Continuity.lean#L54) | propext
[IW.Shadow.gap](proof/Continuity.lean#L65) | propext, Classical.choice, Quot.sound

### Mutation.lean

Statement | Dependencies
---|---
[IW.Mutation.lost](proof/Mutation.lean#L20) | propext, Quot.sound
[IW.Mutation.failAll](proof/Mutation.lean#L25) | propext, Classical.choice, Quot.sound
[IW.Mutation.falsePreserved](proof/Mutation.lean#L41) | propext, Classical.choice
[IW.Mutation.dropOne](proof/Mutation.lean#L50) | propext, Classical.choice, Quot.sound
[IW.Mutation.changedSharp](proof/Mutation.lean#L90) | propext, Classical.choice, Quot.sound
[IW.Mutation.strictPrice](proof/Mutation.lean#L109) | propext, Quot.sound

### Census.lean

Statement | Dependencies
---|---
[IW.Census.reads](proof/Census.lean#L17) | —
[IW.Census.sameWidth](proof/Census.lean#L37) | propext, Quot.sound
[IW.Census.pull](proof/Census.lean#L43) | propext, Classical.choice, Quot.sound
[IW.Census.simulate](proof/Census.lean#L67) | propext
[IW.Census.sharpTwo](proof/Census.lean#L87) | propext, Classical.choice, Quot.sound
[IW.Census.sharpThree](proof/Census.lean#L98) | propext, Classical.choice, Quot.sound
[IW.Census.singleton](proof/Census.lean#L108) | Quot.sound

### Profiles.lean

Statement | Dependencies
---|---
[IW.Profiles.three](proof/Profiles.lean#L11) | propext, Classical.choice
[IW.Profiles.first](proof/Profiles.lean#L36) | propext, Classical.choice, Quot.sound
[IW.Profiles.upper](proof/Profiles.lean#L105) | propext, Classical.choice, Quot.sound

### Limits.lean

Statement | Dependencies
---|---
[IW.padding](proof/Limits.lean#L11) | propext, Classical.choice
[IW.Passive.exhaustive](proof/Limits.lean#L42) | propext, Classical.choice, Quot.sound
[IW.Passive.collision](proof/Limits.lean#L62) | propext, Classical.choice
[IW.Passive.pairs](proof/Limits.lean#L74) | propext, Classical.choice, Quot.sound

### Alphabet.lean

Statement | Dependencies
---|---
[IW.Census.commute](proof/Alphabet.lean#L12) | —
[IW.Census.mono](proof/Alphabet.lean#L18) | Classical.choice, Quot.sound
[IW.Census.large](proof/Alphabet.lean#L43) | propext, Classical.choice, Quot.sound
[IW.Census.constantClass](proof/Alphabet.lean#L50) | propext, Classical.choice, Quot.sound
[IW.Census.exactAlphabet](proof/Alphabet.lean#L99) | propext, Classical.choice, Quot.sound
[IW.Census.depthZero](proof/Alphabet.lean#L125) | propext, Classical.choice, Quot.sound
