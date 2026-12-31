# Statement map

New statements only; do not sum across overlapping snapshots. [All explicit declarations](evidence/proof/index.json) · [New types](evidence/proof/types.txt) · [Dependencies](evidence/proof/axioms.txt) · [False assertions](evidence/proof/rejected.txt)

## proof/Aperture.lean

- [Aperture.bracket](proof/Aperture.lean#L17) — propext, Classical.choice, Quot.sound
- [Aperture.gap](proof/Aperture.lean#L27) — propext, Classical.choice, Quot.sound
- [Aperture.anyWidthLost](proof/Aperture.lean#L42) — propext, Quot.sound
- [Aperture.exactJitter](proof/Aperture.lean#L57) — propext, Classical.choice, Quot.sound
- [Aperture.consistent](proof/Aperture.lean#L74) — Classical.choice
- [Aperture.commonOffset](proof/Aperture.lean#L82) — no axioms
- [Aperture.separates](proof/Aperture.lean#L95) — propext, Classical.choice, Quot.sound
- [Aperture.witness](proof/Aperture.lean#L109) — propext, Classical.choice, Quot.sound

## proof/Finality.lean

- [Finality.maximal](proof/Finality.lean#L13) — no axioms
- [Finality.mandatory](proof/Finality.lean#L19) — no axioms
- [Finality.blindStop](proof/Finality.lean#L28) — no axioms
- [Finality.noBlindService](proof/Finality.lean#L37) — no axioms
- [Finality.vetoWorks](proof/Finality.lean#L44) — propext, Quot.sound
- [Finality.delay](proof/Finality.lean#L54) — propext, Quot.sound
- [Finality.delaySharp](proof/Finality.lean#L62) — propext, Quot.sound
- [Finality.fromRig](proof/Finality.lean#L78) — propext, Classical.choice, Quot.sound
- [Finality.monitor](proof/Finality.lean#L92) — no axioms

## proof/BridgeAll.lean

- [CompleteCut.reflects](proof/BridgeAll.lean#L28) — propext, Classical.choice, Quot.sound
- [CompleteCut.matchIff](proof/BridgeAll.lean#L37) — no axioms
- [CompleteCut.lastCheck](proof/BridgeAll.lean#L62) — propext, Classical.choice, Quot.sound
- [CompleteCut.observed](proof/BridgeAll.lean#L83) — no axioms
- [CompleteCut.directExact](proof/BridgeAll.lean#L96) — no axioms
- [CompleteCut.endToEnd](proof/BridgeAll.lean#L118) — propext, Classical.choice, Quot.sound

## proof/Enforced.lean

- [CompleteCut.composed](proof/Enforced.lean#L18) — propext, Classical.choice, Quot.sound
- [CompleteCut.checkedHistory](proof/Enforced.lean#L53) — propext, Classical.choice, Quot.sound
- [CompleteCut.useful](proof/Enforced.lean#L73) — propext, Classical.choice, Quot.sound
- [CompleteCut.omission](proof/Enforced.lean#L81) — propext, Classical.choice, Quot.sound
- [CompleteCut.duplicate](proof/Enforced.lean#L88) — propext, Classical.choice, Quot.sound
- [CompleteCut.persistentGrowth](proof/Enforced.lean#L93) — propext, Classical.choice, Quot.sound

## proof/Bench.lean

- [Bench.checkRow](proof/Bench.lean#L49) — propext, Classical.choice, Quot.sound
- [Bench.safe](proof/Bench.lean#L55) — propext, Classical.choice, Quot.sound
- [Bench.nontrivial](proof/Bench.lean#L62) — propext

## proof/TraceCheck.lean

- [TraceCheck.origin](proof/TraceCheck.lean#L21) — propext, Quot.sound
- [TraceCheck.correct](proof/TraceCheck.lean#L40) — propext, Classical.choice, Quot.sound
- [TraceCheck.onGrid](proof/TraceCheck.lean#L53) — propext
- [TraceCheck.projection](proof/TraceCheck.lean#L61) — propext
- [TraceCheck.label](proof/TraceCheck.lean#L66) — propext
- [TraceCheck.ordered](proof/TraceCheck.lean#L74) — propext, Classical.choice, Quot.sound
- [TraceCheck.uniqueSlots](proof/TraceCheck.lean#L96) — propext, Classical.choice, Quot.sound

## proof/ScopeLaw.lean

- [ScopeLaw.structural](proof/ScopeLaw.lean#L19) — propext, Classical.choice, Quot.sound
- [ScopeLaw.continuous](proof/ScopeLaw.lean#L38) — propext, Classical.choice, Quot.sound
- [ScopeLaw.sameCommitDifferentHarm](proof/ScopeLaw.lean#L56) — propext, Classical.choice, Quot.sound
- [ScopeLaw.realService](proof/ScopeLaw.lean#L81) — propext, Classical.choice, Quot.sound

## proof/Jitter.lean

- [Jitter.exact](proof/Jitter.lean#L14) — propext, Classical.choice, Quot.sound
- [Jitter.edge](proof/Jitter.lean#L50) — propext, Classical.choice, Quot.sound
- [Jitter.hold](proof/Jitter.lean#L60) — propext, Quot.sound
- [Jitter.countsLost](proof/Jitter.lean#L75) — no axioms
