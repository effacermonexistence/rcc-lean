# Proof index · 82 additions and 32 retained

[Paper](README.md) · [한국어](REPORT.ko.md) · [All 204 declarations](evidence/index.json) · [New signatures](evidence/types.log) · [Axiom audit](evidence/axioms.log)

A dash indicates no reported axiom dependencies. The index includes support lemmas.

## Added

Statement | Lean dependencies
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
[IW.Shadow.blanks](proof/Shadow.lean#L31) | propext
[IW.Shadow.impossible](proof/Shadow.lean#L37) | propext, Classical.choice
[IW.Shadow.known](proof/Shadow.lean#L50) | propext, Classical.choice
[IW.Shadow.absent](proof/Shadow.lean#L64) | propext, Classical.choice, Quot.sound
[IW.Shadow.missingIff](proof/Shadow.lean#L116) | propext, Classical.choice, Quot.sound
[IW.Shadow.enumerate](proof/Size.lean#L47) | propext, Classical.choice, Quot.sound
[IW.Shadow.lower](proof/Size.lean#L77) | propext, Classical.choice, Quot.sound
[IW.Shadow.boolCount](proof/Size.lean#L96) | propext, Classical.choice, Quot.sound
[IW.Shadow.sharpBinary](proof/Size.lean#L106) | propext, Classical.choice, Quot.sound
[IW.Shadow.sharpActions](proof/Size.lean#L113) | propext, Classical.choice, Quot.sound
[IW.Binary.oneIff](proof/Binary.lean#L16) | propext, Classical.choice
[IW.Binary.collision](proof/Binary.lean#L31) | propext, Classical.choice, Quot.sound
[IW.Binary.forced](proof/Binary.lean#L47) | propext
[IW.Binary.one](proof/Binary.lean#L53) | propext, Classical.choice, Quot.sound
[IW.Binary.upperBits](proof/Binary.lean#L91) | propext, Classical.choice, Quot.sound
[IW.TwoReply.law](proof/TwoReply.lean#L30) | propext
[IW.TwoReply.bad](proof/TwoReply.lean#L45) | propext, Classical.choice, Quot.sound
[IW.TwoReply.publicWorks](proof/TwoReply.lean#L62) | propext, Classical.choice
[IW.TwoReply.recover](proof/TwoReply.lean#L77) | propext, Classical.choice, Quot.sound
[IW.TwoReply.classify](proof/TwoReply.lean#L136) | propext, Classical.choice, Quot.sound
[IW.TwoReply.tagBij](proof/TwoReply.lean#L147) | propext
[IW.TwoReply.sharp](proof/TwoReply.lean#L158) | propext, Classical.choice, Quot.sound
[IW.perCell](proof/Anchor.lean#L11) | Classical.choice
[IW.reduction](proof/Anchor.lean#L28) | propext, Classical.choice, Quot.sound
[IW.Shadow.represent](proof/Anchor.lean#L51) | propext, Classical.choice, Quot.sound
[IW.Shadow.universal](proof/Anchor.lean#L66) | propext, Classical.choice, Quot.sound
[IW.Shadow.binaryRepresentation](proof/Anchor.lean#L91) | propext, Classical.choice, Quot.sound
[IW.TwoReply.represent](proof/Anchor.lean#L102) | propext, Classical.choice, Quot.sound
[IW.TwoReply.bitRepresentation](proof/Anchor.lean#L114) | propext, Classical.choice, Quot.sound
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
[IW.Shadow.bitPersists](proof/Continuity.lean#L8) | propext
[IW.Shadow.noTime](proof/Continuity.lean#L13) | propext, Classical.choice, Quot.sound
[IW.Shadow.tagIndependent](proof/Continuity.lean#L37) | propext, Quot.sound
[IW.Shadow.addressHelps](proof/Continuity.lean#L41) | propext, Classical.choice, Quot.sound
[IW.Shadow.separateCopies](proof/Continuity.lean#L54) | propext
[IW.Shadow.gap](proof/Continuity.lean#L65) | propext, Classical.choice, Quot.sound
[IW.Mutation.lost](proof/Mutation.lean#L20) | propext, Quot.sound
[IW.Mutation.failAll](proof/Mutation.lean#L25) | propext, Classical.choice, Quot.sound
[IW.Mutation.falsePreserved](proof/Mutation.lean#L41) | propext, Classical.choice
[IW.Mutation.dropOne](proof/Mutation.lean#L50) | propext, Classical.choice, Quot.sound
[IW.Mutation.changedSharp](proof/Mutation.lean#L90) | propext, Classical.choice, Quot.sound
[IW.Mutation.strictPrice](proof/Mutation.lean#L109) | propext, Quot.sound
[IW.Census.reads](proof/Census.lean#L17) | —
[IW.Census.sameWidth](proof/Census.lean#L37) | propext, Quot.sound
[IW.Census.pull](proof/Census.lean#L43) | propext, Classical.choice, Quot.sound
[IW.Census.simulate](proof/Census.lean#L67) | propext
[IW.Census.sharpTwo](proof/Census.lean#L87) | propext, Classical.choice, Quot.sound
[IW.Census.sharpThree](proof/Census.lean#L98) | propext, Classical.choice, Quot.sound
[IW.Census.singleton](proof/Census.lean#L108) | Quot.sound
[IW.Profiles.three](proof/Profiles.lean#L11) | propext, Classical.choice
[IW.Profiles.first](proof/Profiles.lean#L36) | propext, Classical.choice, Quot.sound
[IW.Profiles.upper](proof/Profiles.lean#L105) | propext, Classical.choice, Quot.sound
[IW.padding](proof/Limits.lean#L11) | propext, Classical.choice
[IW.Passive.exhaustive](proof/Limits.lean#L42) | propext, Classical.choice, Quot.sound
[IW.Passive.collision](proof/Limits.lean#L62) | propext, Classical.choice
[IW.Passive.pairs](proof/Limits.lean#L74) | propext, Classical.choice, Quot.sound
[IW.Census.commute](proof/Alphabet.lean#L12) | —
[IW.Census.mono](proof/Alphabet.lean#L18) | Classical.choice, Quot.sound
[IW.Census.large](proof/Alphabet.lean#L43) | propext, Classical.choice, Quot.sound
[IW.Census.constantClass](proof/Alphabet.lean#L50) | propext, Classical.choice, Quot.sound
[IW.Census.exactAlphabet](proof/Alphabet.lean#L99) | propext, Classical.choice, Quot.sound
[IW.Census.depthZero](proof/Alphabet.lean#L125) | propext, Classical.choice, Quot.sound

## Retained

Statement | Lean dependencies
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
[RCC.noUniformGuarantee](proof/RCCBoundary.lean#L22) | —
[RCC.someTaskCannotBeGuaranteed](proof/RCCBoundary.lean#L38) | propext, Classical.choice, Quot.sound
[RCC.exactCriterion](proof/RCCBoundary.lean#L53) | propext, Classical.choice, Quot.sound
[RCC.partialAccessCanStillBeExact](proof/RCCBoundary.lean#L98) | —
[RCC.hiddenTargetCannotBeGuaranteed](proof/RCCBoundary.lean#L107) | —
[RCC.Battery.injectionSize](proof/Size.lean#L5) | propext, Quot.sound
