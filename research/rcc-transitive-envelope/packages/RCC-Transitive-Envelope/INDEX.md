# New proof statements

74 additions in 11 modules. The 471 named statements in the compiled closure are not disjoint from the earlier research. See [all 962 explicit declarations](evidence/proof/index.json) · [new types](evidence/proof/types.log) · [axiom dependencies](evidence/proof/modular.log) · [false assertions](evidence/proof/negative.log).

## Ingredients

- [Ingredients.spreadIff](proof/Ingredients.lean#L30) · propext, Quot.sound
- [Ingredients.increases](proof/Ingredients.lean#L35) · propext, Classical.choice, Quot.sound
- [Ingredients.stable](proof/Ingredients.lean#L51) · propext, Classical.choice, Quot.sound
- [Ingredients.exact](proof/Ingredients.lean#L75) · propext, Classical.choice, Quot.sound
- [Ingredients.safeIff](proof/Ingredients.lean#L103) · propext, Classical.choice, Quot.sound

## CarryScope

- [CarryScope.arriveIff](proof/CarryScope.lean#L25) · propext, Quot.sound
- [CarryScope.up](proof/CarryScope.lean#L29) · propext, Classical.choice, Quot.sound
- [CarryScope.maximal](proof/CarryScope.lean#L48) · propext, Classical.choice, Quot.sound
- [CarryScope.envelope](proof/CarryScope.lean#L52) · propext, Classical.choice, Quot.sound
- [CarryScope.exactSchedule](proof/CarryScope.lean#L62) · propext, Classical.choice, Quot.sound
- [CarryScope.concat](proof/CarryScope.lean#L82) · propext
- [CarryScope.reject](proof/CarryScope.lean#L92) · propext
- [CarryScope.split](proof/CarryScope.lean#L103) · propext
- [CarryScope.oldQueue](proof/CarryScope.lean#L106) · propext
- [CarryScope.exclusive](proof/CarryScope.lean#L112) · propext

## PolicyFrontier

- [PolicyFrontier.cached](proof/PolicyFrontier.lean#L10) · propext, Quot.sound
- [PolicyFrontier.memo](proof/PolicyFrontier.lean#L15) · propext, Quot.sound
- [PolicyFrontier.evaluator](proof/PolicyFrontier.lean#L24) · propext, Quot.sound
- [PolicyFrontier.smaller](proof/PolicyFrontier.lean#L28) · propext, Classical.choice, Quot.sound
- [PolicyFrontier.future](proof/PolicyFrontier.lean#L35) · propext, Classical.choice, Quot.sound
- [PolicyFrontier.singleton](proof/PolicyFrontier.lean#L52) · propext, Classical.choice, Quot.sound
- [PolicyFrontier.orderExact](proof/PolicyFrontier.lean#L71) · propext, Classical.choice, Quot.sound
- [PolicyFrontier.lossless](proof/PolicyFrontier.lean#L85) · propext, Classical.choice, Quot.sound
- [PolicyFrontier.prune](proof/PolicyFrontier.lean#L104) · propext, Classical.choice, Quot.sound
- [PolicyFrontier.jointTest](proof/PolicyFrontier.lean#L115) · propext, Classical.choice, Quot.sound
- [PolicyFrontier.completeFrontier](proof/PolicyFrontier.lean#L154) · propext, Classical.choice, Quot.sound

## Router

- [Router.vote](proof/Router.lean#L56) · propext
- [Router.payload](proof/Router.lean#L76) · propext
- [Router.rawVeto](proof/Router.lean#L101) · propext
- [Router.erasure](proof/Router.lean#L106) · no axioms

## Confinement

- [Confinement.noAdditional](proof/Confinement.lean#L26) · propext, Classical.choice, Quot.sound
- [Confinement.deliveries](proof/Confinement.lean#L33) · propext, Classical.choice, Quot.sound
- [Confinement.coreBoundary](proof/Confinement.lean#L37) · propext, Classical.choice, Quot.sound
- [Confinement.transferSafety](proof/Confinement.lean#L57) · propext, Classical.choice, Quot.sound
- [Confinement.typed](proof/Confinement.lean#L64) · propext, Classical.choice, Quot.sound
- [Confinement.single](proof/Confinement.lean#L73) · propext, Classical.choice, Quot.sound
- [Confinement.shutdown](proof/Confinement.lean#L78) · propext, Classical.choice, Quot.sound
- [Confinement.ordered](proof/Confinement.lean#L84) · propext, Classical.choice, Quot.sound
- [Confinement.totalBudget](proof/Confinement.lean#L95) · propext, Classical.choice, Quot.sound
- [Confinement.noOldEpoch](proof/Confinement.lean#L102) · propext, Classical.choice, Quot.sound

## VersionGate

- [VersionGate.holds](proof/VersionGate.lean#L13) · propext, Classical.choice, Quot.sound
- [VersionGate.after](proof/VersionGate.lean#L24) · propext, Classical.choice, Quot.sound
- [VersionGate.policy](proof/VersionGate.lean#L37) · propext, Classical.choice, Quot.sound
- [VersionGate.consistent](proof/VersionGate.lean#L55) · propext, Quot.sound
- [VersionGate.forever](proof/VersionGate.lean#L61) · propext, Classical.choice, Quot.sound
- [VersionGate.useful](proof/VersionGate.lean#L107) · propext, Classical.choice, Quot.sound

## UpgradeLink

- [UpgradeLink.priority](proof/UpgradeLink.lean#L12) · propext
- [UpgradeLink.fences](proof/UpgradeLink.lean#L14) · propext
- [UpgradeLink.gateLaw](proof/UpgradeLink.lean#L49) · propext, Classical.choice, Quot.sound
- [UpgradeLink.detailed](proof/UpgradeLink.lean#L90) · propext, Classical.choice, Quot.sound
- [UpgradeLink.richTransfer](proof/UpgradeLink.lean#L96) · propext, Classical.choice, Quot.sound

## FixtureMap

- [FixtureMap.link](proof/FixtureMap.lean#L27) · propext, Classical.choice, Quot.sound
- [FixtureMap.queueCounter](proof/FixtureMap.lean#L39) · propext, Quot.sound
- [FixtureMap.removed](proof/FixtureMap.lean#L48) · propext, Quot.sound

## DenseEval

- [DenseEval.row](proof/DenseEval.lean#L12) · propext, Quot.sound
- [DenseEval.equivalent](proof/DenseEval.lean#L24) · propext, Quot.sound
- [DenseEval.coincide](proof/DenseEval.lean#L32) · propext, Quot.sound

## AtReceiver

- [AtReceiver.stepIff](proof/AtReceiver.lean#L38) · propext, Quot.sound
- [AtReceiver.memory](proof/AtReceiver.lean#L43) · propext, Quot.sound
- [AtReceiver.output](proof/AtReceiver.lean#L58) · propext, Classical.choice, Quot.sound
- [AtReceiver.atMostOnce](proof/AtReceiver.lean#L67) · propext, Classical.choice, Quot.sound
- [AtReceiver.service](proof/AtReceiver.lean#L74) · propext, Classical.choice, Quot.sound
- [AtReceiver.endToEnd](proof/AtReceiver.lean#L94) · propext, Classical.choice, Quot.sound
- [AtReceiver.veto](proof/AtReceiver.lean#L103) · propext, Classical.choice, Quot.sound
- [AtReceiver.lostAck](proof/AtReceiver.lean#L115) · no axioms
- [AtReceiver.propagate](proof/AtReceiver.lean#L122) · propext, Classical.choice, Quot.sound
- [AtReceiver.timing](proof/AtReceiver.lean#L131) · propext, Classical.choice, Quot.sound

## TerminalFence

- [TerminalFence.expiry](proof/TerminalFence.lean#L10) · propext, Classical.choice, Quot.sound
- [TerminalFence.nonexpanding](proof/TerminalFence.lean#L19) · propext, Quot.sound
- [TerminalFence.allDescendants](proof/TerminalFence.lean#L25) · propext, Classical.choice, Quot.sound
- [TerminalFence.across](proof/TerminalFence.lean#L35) · propext, Classical.choice, Quot.sound
- [TerminalFence.sound](proof/TerminalFence.lean#L59) · propext, Classical.choice, Quot.sound
- [TerminalFence.exact](proof/TerminalFence.lean#L70) · propext, Quot.sound
- [TerminalFence.drifting](proof/TerminalFence.lean#L90) · propext, Quot.sound

