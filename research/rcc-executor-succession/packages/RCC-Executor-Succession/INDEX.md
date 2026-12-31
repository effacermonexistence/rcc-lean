# Executor Succession · Lean proof index

Ben Bae · Lua (AI collaborator) · Omar AGI

206 named statements including 108 inherited. [Types](evidence/proof/types.log) · [Explicit declarations](evidence/proof/index.json) · [Axiom output](evidence/proof/axioms.log).

P = propext, C = Classical.choice, Q = Quot.sound, – = no reported axiom dependency.

## New

### Terminal · 8

| Statement | Axioms |
|---|---|
| [Terminal.dueIff](proof/Terminal.lean#L75) | P |
| [Terminal.permits](proof/Terminal.lean#L79) | P |
| [Terminal.downOK](proof/Terminal.lean#L95) | P Q |
| [Terminal.rewriteBoth](proof/Terminal.lean#L98) | P |
| [Terminal.together](proof/Terminal.lean#L111) | P Q |
| [Terminal.sufficient](proof/Terminal.lean#L124) | P Q |
| [Terminal.refl](proof/Terminal.lean#L132) | – |
| [Terminal.trans](proof/Terminal.lean#L133) | – |

### Futures · 9

| Statement | Axioms |
|---|---|
| [Futures.now](proof/Futures.lean#L6) | – |
| [Futures.tail](proof/Futures.lean#L9) | – |
| [Futures.isolate](proof/Futures.lean#L16) | P C Q |
| [Futures.keepDebt](proof/Futures.lean#L38) | P C Q |
| [Futures.timing](proof/Futures.lean#L52) | P Q |
| [Futures.necessary](proof/Futures.lean#L74) | P C Q |
| [Futures.exact](proof/Futures.lean#L88) | P C Q |
| [Futures.same](proof/Futures.lean#L98) | P Q |
| [Futures.quotient](proof/Futures.lean#L103) | P C Q |

### Merge · 9

| Statement | Axioms |
|---|---|
| [Merge.compare](proof/Merge.lean#L19) | P C Q |
| [Merge.glb](proof/Merge.lean#L24) | P Q |
| [Merge.active](proof/Merge.lean#L29) | P |
| [Merge.lower](proof/Merge.lean#L32) | P C Q |
| [Merge.greatest](proof/Merge.lean#L42) | P C Q |
| [Merge.iffCommon](proof/Merge.lean#L51) | P C Q |
| [Merge.deadline](proof/Merge.lean#L64) | P |
| [Merge.choice](proof/Merge.lean#L72) | P C Q |
| [Merge.countInsufficient](proof/Merge.lean#L81) | P C Q |

### WordBudget · 14

| Statement | Axioms |
|---|---|
| [WordBudget.small](proof/WordBudget.lean#L18) | P Q |
| [WordBudget.number](proof/WordBudget.lean#L22) | P C Q |
| [WordBudget.finiteSlot](proof/WordBudget.lean#L27) | P C Q |
| [WordBudget.smallWord](proof/WordBudget.lean#L40) | P Q |
| [WordBudget.readSmall](proof/WordBudget.lean#L51) | P |
| [WordBudget.round](proof/WordBudget.lean#L58) | P Q |
| [WordBudget.back](proof/WordBudget.lean#L70) | P Q |
| [WordBudget.inRange](proof/WordBudget.lean#L92) | P Q |
| [WordBudget.loaded](proof/WordBudget.lean#L99) | P C Q |
| [WordBudget.decode](proof/WordBudget.lean#L104) | P Q |
| [WordBudget.rerank](proof/WordBudget.lean#L123) | P C Q |
| [WordBudget.unchanged](proof/WordBudget.lean#L136) | P Q |
| [WordBudget.full](proof/WordBudget.lean#L143) | P |
| [WordBudget.minimum](proof/WordBudget.lean#L154) | P C Q |

### Succession · 6

| Statement | Axioms |
|---|---|
| [Succession.oneStep](proof/Succession.lean#L22) | P C Q |
| [Succession.substitution](proof/Succession.lean#L50) | P C Q |
| [Succession.traceSafe](proof/Succession.lean#L65) | P Q |
| [Succession.latched](proof/Succession.lean#L76) | P |
| [Succession.directFailure](proof/Succession.lean#L95) | P Q |
| [Succession.deadlocked](proof/Succession.lean#L107) | – |

### TimedSwap · 9

| Statement | Axioms |
|---|---|
| [TimedSwap.preserve](proof/TimedSwap.lean#L41) | P Q |
| [TimedSwap.advance](proof/TimedSwap.lean#L53) | P Q |
| [TimedSwap.lineage](proof/TimedSwap.lean#L85) | P Q |
| [TimedSwap.attributed](proof/TimedSwap.lean#L100) | P C Q |
| [TimedSwap.stop](proof/TimedSwap.lean#L113) | P C Q |
| [TimedSwap.reset](proof/TimedSwap.lean#L124) | P |
| [TimedSwap.freshStart](proof/TimedSwap.lean#L131) | – |
| [TimedSwap.certify](proof/TimedSwap.lean#L148) | – |
| [TimedSwap.rawStop](proof/TimedSwap.lean#L162) | P C Q |

### Perpetual · 10

| Statement | Axioms |
|---|---|
| [Perpetual.decodes](proof/Perpetual.lean#L37) | P Q |
| [Perpetual.mono](proof/Perpetual.lean#L40) | P Q |
| [Perpetual.unchanged](proof/Perpetual.lean#L49) | P |
| [Perpetual.completed](proof/Perpetual.lean#L52) | P Q |
| [Perpetual.conforms](proof/Perpetual.lean#L58) | P Q |
| [Perpetual.fresh](proof/Perpetual.lean#L85) | P C Q |
| [Perpetual.authentic](proof/Perpetual.lean#L97) | P C Q |
| [Perpetual.stream](proof/Perpetual.lean#L103) | – |
| [Perpetual.productive](proof/Perpetual.lean#L115) | P C Q |
| [Perpetual.mayStop](proof/Perpetual.lean#L122) | – |

### Overlap · 6

| Statement | Axioms |
|---|---|
| [Overlap.backwards](proof/Overlap.lean#L10) | P |
| [Overlap.reach](proof/Overlap.lean#L28) | P |
| [Overlap.once](proof/Overlap.lean#L41) | P |
| [Overlap.exact](proof/Overlap.lean#L55) | P |
| [Overlap.noLiveOverlap](proof/Overlap.lean#L67) | P C Q |
| [Overlap.copied](proof/Overlap.lean#L79) | P |

### Pause · 6

| Statement | Axioms |
|---|---|
| [Pause.after](proof/Pause.lean#L17) | P Q |
| [Pause.exact](proof/Pause.lean#L56) | P C Q |
| [Pause.existsNext](proof/Pause.lean#L66) | P Q |
| [Pause.chain](proof/Pause.lean#L72) | P |
| [Pause.noReset](proof/Pause.lean#L83) | P C Q |
| [Pause.monotone](proof/Pause.lean#L92) | P C Q |

### TransferCheck · 12

| Statement | Axioms |
|---|---|
| [TransferCheck.pairingSpec](proof/TransferCheck.lean#L18) | P |
| [TransferCheck.kindSpec](proof/TransferCheck.lean#L20) | P |
| [TransferCheck.timeSpec](proof/TransferCheck.lean#L22) | P Q |
| [TransferCheck.grantsSpec](proof/TransferCheck.lean#L28) | P |
| [TransferCheck.logical](proof/TransferCheck.lean#L44) | – |
| [TransferCheck.reflects](proof/TransferCheck.lean#L47) | P Q |
| [TransferCheck.audit](proof/TransferCheck.lean#L54) | P C Q |
| [TransferCheck.timing](proof/TransferCheck.lean#L58) | P C Q |
| [TransferCheck.agreement](proof/TransferCheck.lean#L64) | P C Q |
| [TransferCheck.deadlines](proof/TransferCheck.lean#L79) | – |
| [TransferCheck.dropped](proof/TransferCheck.lean#L83) | – |
| [TransferCheck.bits](proof/TransferCheck.lean#L87) | – |

### Conservative · 9

| Statement | Axioms |
|---|---|
| [Conservative.safe](proof/Conservative.lean#L12) | P Q |
| [Conservative.limited](proof/Conservative.lean#L27) | P |
| [Conservative.bitLt](proof/Conservative.lean#L30) | – |
| [Conservative.codeRange](proof/Conservative.lean#L32) | P Q |
| [Conservative.plusWord](proof/Conservative.lean#L36) | P Q |
| [Conservative.recover](proof/Conservative.lean#L46) | P Q |
| [Conservative.inverse](proof/Conservative.lean#L63) | P Q |
| [Conservative.agree](proof/Conservative.lean#L81) | P Q |
| [Conservative.minimum](proof/Conservative.lean#L94) | P C Q |

## Inherited

### Drain · 10

| Statement | Axioms |
|---|---|
| [Drain.bound](proof/Drain.lean#L35) | – |
| [Drain.marginal](proof/Drain.lean#L43) | P C Q |
| [Drain.spend](proof/Drain.lean#L54) | P C Q |
| [Drain.upper](proof/Drain.lean#L62) | P C Q |
| [Drain.waits](proof/Drain.lean#L83) | P Q |
| [Drain.realizes](proof/Drain.lean#L90) | P Q |
| [Drain.attainable](proof/Drain.lean#L99) | P Q |
| [Drain.ceiling](proof/Drain.lean#L103) | P C Q |
| [Drain.exact](proof/Drain.lean#L107) | P C Q |
| [Drain.quietIff](proof/Drain.lean#L113) | P Q |

### Arrival · 12

| Statement | Axioms |
|---|---|
| [Arrival.concat](proof/Arrival.lean#L23) | P Q |
| [Arrival.compare](proof/Arrival.lean#L30) | P Q |
| [Arrival.before](proof/Arrival.lean#L39) | P Q |
| [Arrival.trim](proof/Arrival.lean#L48) | P Q |
| [Arrival.limit](proof/Arrival.lean#L55) | P Q |
| [Arrival.ordered](proof/Arrival.lean#L67) | P Q |
| [Arrival.aligned](proof/Arrival.lean#L70) | P C Q |
| [Arrival.boundWindow](proof/Arrival.lean#L83) | P C Q |
| [Arrival.maximal](proof/Arrival.lean#L87) | P C Q |
| [Arrival.exactFIFO](proof/Arrival.lean#L92) | P C Q |
| [Arrival.exactAny](proof/Arrival.lean#L99) | P C Q |
| [Arrival.sliding](proof/Arrival.lean#L108) | P C Q |

### Tail · 8

| Statement | Axioms |
|---|---|
| [Tail.decreasing](proof/Tail.lean#L22) | P Q |
| [Tail.remaining](proof/Tail.lean#L32) | P Q |
| [Tail.linear](proof/Tail.lean#L38) | P Q |
| [Tail.noInput](proof/Tail.lean#L45) | P Q |
| [Tail.pulse](proof/Tail.lean#L49) | P Q |
| [Tail.burst](proof/Tail.lean#L66) | P C Q |
| [Tail.tailBudget](proof/Tail.lean#L80) | P C Q |
| [Tail.silence](proof/Tail.lean#L98) | P C Q |

### Sink · 9

| Statement | Axioms |
|---|---|
| [Sink.order](proof/Sink.lean#L28) | P |
| [Sink.noResidual](proof/Sink.lean#L33) | P |
| [Sink.fixed](proof/Sink.lean#L45) | P |
| [Sink.ackIff](proof/Sink.lean#L57) | P C Q |
| [Sink.drained](proof/Sink.lean#L79) | P C Q |
| [Sink.capacity](proof/Sink.lean#L85) | P Q |
| [Sink.outstanding](proof/Sink.lean#L91) | – |
| [Sink.batch](proof/Sink.lean#L97) | P Q |
| [Sink.idleForever](proof/Sink.lean#L104) | – |

### Mobile · 11

| Statement | Axioms |
|---|---|
| [Mobile.member](proof/Mobile.lean#L13) | P Q |
| [Mobile.once](proof/Mobile.lean#L24) | P Q |
| [Mobile.shorter](proof/Mobile.lean#L29) | P C Q |
| [Mobile.sizeBound](proof/Mobile.lean#L45) | P C Q |
| [Mobile.countSize](proof/Mobile.lean#L47) | P C Q |
| [Mobile.standard](proof/Mobile.lean#L49) | P C Q |
| [Mobile.residual](proof/Mobile.lean#L64) | P C Q |
| [Mobile.filtered](proof/Mobile.lean#L85) | P Q |
| [Mobile.executable](proof/Mobile.lean#L98) | P C Q |
| [Mobile.exact](proof/Mobile.lean#L121) | P C Q |
| [Mobile.maximal](proof/Mobile.lean#L125) | P C Q |

### Capacity · 8

| Statement | Axioms |
|---|---|
| [WindowBudget.gather](proof/Capacity.lean#L5) | P Q |
| [WindowBudget.ceiling](proof/Capacity.lean#L21) | P C Q |
| [WindowBudget.spreadOK](proof/Capacity.lean#L32) | P Q |
| [WindowBudget.sharp](proof/Capacity.lean#L53) | P C Q |
| [WindowBudget.pooledIff](proof/Capacity.lean#L76) | P C Q |
| [WindowBudget.serviceIff](proof/Capacity.lean#L96) | P C Q |
| [WindowBudget.oneRow](proof/Capacity.lean#L122) | P C Q |
| [WindowBudget.burstIff](proof/Capacity.lean#L129) | P C Q |

### OnlineWindow · 9

| Statement | Axioms |
|---|---|
| [OnlineWindow.collected](proof/OnlineWindow.lean#L19) | P Q |
| [OnlineWindow.block](proof/OnlineWindow.lean#L36) | P C Q |
| [OnlineWindow.terminal](proof/OnlineWindow.lean#L50) | P C Q |
| [OnlineWindow.useful](proof/OnlineWindow.lean#L63) | P C Q |
| [OnlineWindow.tight](proof/OnlineWindow.lean#L69) | P C Q |
| [OnlineWindow.lostStop](proof/OnlineWindow.lean#L91) | P C Q |
| [OnlineWindow.delayIndistinguishable](proof/OnlineWindow.lean#L98) | – |
| [OnlineWindow.progress](proof/OnlineWindow.lean#L111) | P C Q |
| [OnlineWindow.sunk](proof/OnlineWindow.lean#L124) | P |

### Turnover · 9

| Statement | Axioms |
|---|---|
| [Turnover.exact](proof/Turnover.lean#L12) | P C Q |
| [Turnover.splitNames](proof/Turnover.lean#L22) | P |
| [Turnover.cost](proof/Turnover.lean#L26) | P Q |
| [Turnover.upper](proof/Turnover.lean#L31) | P C Q |
| [Turnover.arrange](proof/Turnover.lean#L49) | P C Q |
| [Turnover.fill](proof/Turnover.lean#L64) | P C Q |
| [Turnover.frontier](proof/Turnover.lean#L92) | P C Q |
| [Turnover.singleton](proof/Turnover.lean#L120) | P C Q |
| [Turnover.hiddenReset](proof/Turnover.lean#L133) | P C Q |

### Switching · 6

| Statement | Axioms |
|---|---|
| [Switching.refused](proof/Switching.lean#L26) | P C Q |
| [Switching.endToEnd](proof/Switching.lean#L37) | P C Q |
| [Switching.sharp](proof/Switching.lean#L48) | P C Q |
| [Switching.live](proof/Switching.lean#L63) | P C Q |
| [Switching.receiptTimeFails](proof/Switching.lean#L83) | P C Q |
| [Switching.detached](proof/Switching.lean#L103) | P Q |

### Counterviews · 10

| Statement | Axioms |
|---|---|
| [Counterviews.information](proof/Counterviews.lean#L10) | P Q |
| [Counterviews.cannotCompress](proof/Counterviews.lean#L14) | P Q |
| [Counterviews.notOne](proof/Counterviews.lean#L20) | P Q |
| [Counterviews.swap](proof/Counterviews.lean#L26) | P Q |
| [Counterviews.hidden](proof/Counterviews.lean#L30) | P C Q |
| [Counterviews.copying](proof/Counterviews.lean#L34) | P Q |
| [Counterviews.samePool](proof/Counterviews.lean#L40) | P C Q |
| [Counterviews.serviceGap](proof/Counterviews.lean#L45) | P C Q |
| [Counterviews.turnoverGap](proof/Counterviews.lean#L50) | P C Q |
| [Counterviews.exampleTime](proof/Counterviews.lean#L57) | P C Q |

### HiddenChanges · 9

| Statement | Axioms |
|---|---|
| [HiddenChanges.evaluator](proof/HiddenChanges.lean#L16) | P C Q |
| [HiddenChanges.exact](proof/HiddenChanges.lean#L55) | P C Q |
| [HiddenChanges.canonical](proof/HiddenChanges.lean#L58) | P C Q |
| [HiddenChanges.nesting](proof/HiddenChanges.lean#L65) | P C Q |
| [HiddenChanges.ceiling](proof/HiddenChanges.lean#L71) | P C Q |
| [HiddenChanges.shape](proof/HiddenChanges.lean#L79) | P C Q |
| [HiddenChanges.frontier](proof/HiddenChanges.lean#L98) | P C Q |
| [HiddenChanges.each](proof/HiddenChanges.lean#L125) | P C Q |
| [HiddenChanges.strict](proof/HiddenChanges.lean#L145) | P Q |

### Integrated · 7

| Statement | Axioms |
|---|---|
| [Integrated.infer](proof/Integrated.lean#L13) | P Q |
| [Integrated.guarantee](proof/Integrated.lean#L29) | P C Q |
| [Integrated.burstGrant](proof/Integrated.lean#L38) | P C Q |
| [Integrated.tight](proof/Integrated.lean#L46) | P C Q |
| [Integrated.cutoff](proof/Integrated.lean#L75) | P C Q |
| [Integrated.joint](proof/Integrated.lean#L90) | P C Q |
| [Integrated.queue](proof/Integrated.lean#L108) | P C Q |
