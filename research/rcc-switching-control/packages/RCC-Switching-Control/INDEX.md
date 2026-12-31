# Switching control · Lean proof index

Ben Bae · Lua (AI collaborator) · Omar AGI

108 named statements including 39 inherited. [All explicit declarations](evidence/proof/index.json) · [Axiom output](evidence/proof/axioms.log).

P = propext, C = Classical.choice, Q = Quot.sound, – = no reported axiom dependency.

## New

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
