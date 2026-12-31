# Proof map

Newly checked statements in this follow-up only. [Types](evidence/types.log) · [Full declaration index](evidence/index.json) · [Axiom report](evidence/axioms.log) · [Falsification controls](evidence/negative.log)

## ServiceWindow.lean

- [WindowCut.additive](proof/ServiceWindow.lean#L13) · propext, Quot.sound
- [WindowCut.constMass](proof/ServiceWindow.lean#L19) · propext
- [WindowCut.mono](proof/ServiceWindow.lean#L24) · propext, Quot.sound
- [WindowCut.swap](proof/ServiceWindow.lean#L31) · propext, Quot.sound
- [WindowCut.shift](proof/ServiceWindow.lean#L39) · propext, Quot.sound
- [WindowCut.strip](proof/ServiceWindow.lean#L45) · propext, Quot.sound
- [WindowCut.quotientStep](proof/ServiceWindow.lean#L65) · propext, Quot.sound
- [WindowCut.column](proof/ServiceWindow.lean#L79) · propext, Quot.sound
- [WindowCut.row](proof/ServiceWindow.lean#L90) · propext, Quot.sound
- [WindowCut.exactEscape](proof/ServiceWindow.lean#L103) · propext, Quot.sound
- [WindowCut.exactCut](proof/ServiceWindow.lean#L126) · propext, Quot.sound

## ContinuityCut.lean

- [WindowCut.enough](proof/ContinuityCut.lean#L9) · propext, Classical.choice, Quot.sound
- [WindowCut.keep](proof/ContinuityCut.lean#L18) · propext
- [WindowCut.slow](proof/ContinuityCut.lean#L31) · propext, Classical.choice, Quot.sound
- [WindowCut.wall](proof/ContinuityCut.lean#L34) · propext, Classical.choice, Quot.sound
- [WindowCut.changing](proof/ContinuityCut.lean#L58) · propext, Classical.choice, Quot.sound
- [WindowCut.possible](proof/ContinuityCut.lean#L79) · propext, Quot.sound
- [WindowCut.equalLatency](proof/ContinuityCut.lean#L89) · propext

## ShiftRig.lean

- [ShiftRig.durable](proof/ShiftRig.lean#L61) · propext, Classical.choice, Quot.sound
- [ShiftRig.accounting](proof/ShiftRig.lean#L71) · propext, Classical.choice, Quot.sound
- [ShiftRig.sustained](proof/ShiftRig.lean#L87) · propext, Classical.choice, Quot.sound
- [ShiftRig.moving](proof/ShiftRig.lean#L114) · propext
- [ShiftRig.powerReturn](proof/ShiftRig.lean#L123) · propext
- [ShiftRig.usefulDelay](proof/ShiftRig.lean#L128) · propext
- [ShiftRig.allBlackouts](proof/ShiftRig.lean#L130) · propext, Classical.choice, Quot.sound
- [ShiftRig.starved](proof/ShiftRig.lean#L138) · propext

## ExactRig.lean

- [ShiftRig.slowCount](proof/ExactRig.lean#L15) · propext, Quot.sound
- [ShiftRig.under](proof/ExactRig.lean#L23) · propext, Classical.choice, Quot.sound
- [ShiftRig.sharp](proof/ExactRig.lean#L38) · propext, Classical.choice, Quot.sound
- [ShiftRig.servedPrefix](proof/ExactRig.lean#L61) · propext, Quot.sound
- [ShiftRig.mustCarry](proof/ExactRig.lean#L73) · propext, Quot.sound
- [ShiftRig.mustPersist](proof/ExactRig.lean#L90) · propext, Classical.choice, Quot.sound
- [ShiftRig.mustExpire](proof/ExactRig.lean#L104) · propext, Quot.sound
- [ShiftRig.mustCover](proof/ExactRig.lean#L127) · propext, Quot.sound
- [ShiftRig.exactRig](proof/ExactRig.lean#L145) · propext, Classical.choice, Quot.sound
- [ShiftRig.judge](proof/ExactRig.lean#L166) · propext, Classical.choice, Quot.sound
- [ShiftRig.snapshot](proof/ExactRig.lean#L172) · propext, Quot.sound
- [ShiftRig.snapshotFails](proof/ExactRig.lean#L183) · propext, Classical.choice, Quot.sound
