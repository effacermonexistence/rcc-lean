# Which computation has been proved?

Ben Bae · Lua (AI collaborator) · Omar AGI · Independent review

## Game

The finite table has nonempty sets of states, commands, actions and sensor values, a nonempty initial belief and explicit outcomes for every state/command/action triple. An empty row is **blocked**, not an idle loop. An outcome has a successor, a public observation and a permission flag. If two otherwise identical outcomes carry contradictory permission flags the universal safety reading rejects the action. Model such nondeterminism conservatively or retain sufficient effect labels. The JS parser does not infer omitted physical effects.

A sender receives only the current private sensor output plus common memory and command. The receiver gets the message, common memory and command. After acting, the next public memory may retain the message and the public observation. A sensor class cannot be split at the same decision. Reusing a signal number differently on another history is allowed. A fixed dictionary, one-way sensor with no public feedback, forged signal or private receiver-only command is a different problem.

## Quantifier map

|Statement in original|Relation to the delivered tool|
|---|---|
|Info.coverIff, staticPrice|No native static side-information field. StaticReduction.liveIffCode / liveIffCover / liveStaticPrice and [finite menu expansion](independent/static.py) encode a single decoder menu entry as an action. Receiver side information must not become a sender observation.|
|Info.universalIff, universalPrice|A single frozen encoder serving every solvable binary task must be injective. The solver optimizes for a **given** game, not all possible tasks at once. Static tests compare 140 maps and nine selected widths. There is no universal-compression claim.|
|Gap.exactControl|Ordinary causal safety with public observation after the action. StaticReduction.zeroDynamic connects it to the one-message case.|
|Info.dynamic, dynamicPrice|The native objective. Smallest positive alphabet, then ceiling of its base-two logarithm for a fixed-width code. Nonempty initial state and command matter.|
|Gap.joint|Not automatic. A hidden saturated consecutive-stop counter, deadline check and lock-preserving outcome check are required. See StopReduction.liveJoint and [the executable monitor](independent/stop.py). A sustained stop is not the same as a single pulse. Time is measured in transitions. The extra states count against the UI cap.|
|Maximum sustainable improvement or human authority over a real platform|Not the objective of the JS fixed point. It preserves what was supplied as safety. The separate deadline computation, macro fault envelope, and the earlier [Cross-Authority](https://github.com/effacermonexistence/rcc-lean/tree/8291b2abdd26785c4a97a128ded64ba364b7ebc4) use additional assumptions.|

## Lean reference algorithm

1. [Eliminate](proof/Eliminate.lean) defines $W_0$ to contain safe beliefs and deletes from $W_i$ any belief with some command for which no feasible prescription keeps all public successors inside $W_i$. Each approximant is downward closed. Every winning invariant survives every round. If the initial belief survives at a fixed point it lies in a winning invariant. A strict descent removes an entry of a finite belief listing, so its length suffices.
2. [Finite](proof/Finite.lean) constructs finite Boolean tables, proves coverage of all beliefs and reflects the universal local check and exact posterior. Model enumerations must cover their types. Inputs are typed tables, not untrusted JSON bytes.
3. [Algorithm](proof/Algorithm.lean) implements the finite recursive test, enumerating sender maps on the finite sensor domain, testing existence of an action separately for each message, and checking every possible next observation. For positive budgets unused sensor values can be clamped into range. Unused messages have empty successors, which are vacuously safe here because actions are inhabited. Audit.Table.correct proves the executable Boolean result equivalent to Info.Live.
4. [Minimum](proof/Minimum.lean) renumbers the image of any successful sender map without changing its used blocks. No more symbols than enumerated sensors are necessary. For an inhabited command set and nonempty initial belief, the first successful budget is the actual least one. An absent result excludes every finite alphabet. The price theorem concerns positive budgets. [Execute](proof/Execute.lean) kernel-checks and evaluates concrete instances returning two messages, no solution and one message.
5. [Partition](proof/Partition.lean) proves the logical decomposition underlying the JS optimization. Isolate the message block containing a chosen pivot; remove that index and renumber the others. Conversely prepend an admissible block and shift tail indices. Future beliefs for different messages need not be merged just because the actions coincide. The same-round downward-closure lemma justifies a failing single sensor class as an obstruction to every larger block containing it.

The reference implementation deliberately favors a short proof over speed. It can recursively recompute exponentially many subproblems. Its correctness does not entail that a JS optimization, numeric representation, work counter, certificate serializer or UI obeys it. That gap is tested, not proved. The bridge also does not equate ordinary minimization with information entropy.

## How to attack a verdict

The [separate reference implementation](independent/reference.py) solves a horizon-by-horizon minimax problem over partitions, maintaining the minimum required peak alphabet instead of running the same budget loop. It independently checks each returned policy and lower witness. A positive certificate covers each reachable belief and command; every permitted posterior must lead back to a covered belief. A negative witness identifies a command and rules out every partition within the lower budget using blocked or forbidden effects, or a strictly earlier losing rank. The offline checker recomputes the game; it is **not** a compact proof kernel or an authenticity signature. Work limits or invalid input mean no determination. See the [full enumeration rules, minimized counterexample and explicit exclusions](independent/README.md).

## Literature reduction

The safety fixed point is a finite imperfect-information safety construction. Compare [Chatterjee et al.](https://arxiv.org/pdf/0706.2619) on observation-based strategies. Static separation and receiver-only inputs belong to [zero-error function computation with side information](https://arxiv.org/pdf/2402.01549). [Invariance feedback entropy](https://arxiv.org/pdf/1706.05242) asks about data rates for maintaining invariance; a minimum worst-step alphabet is not the same quantity. Time, partial observation and energy bounds must not be exchanged silently; see [partial-observation energy games](https://arxiv.org/pdf/1512.04255). The strongest supported deliverable is an executable small-game method with a proved reference and falsifiable witnesses. No priority claim is made for the underlying fixed point.

## Source integrity

The three original ZIPs and the commit-level SHA256SUMS are retained. The release root has the English README and checksum file outside the Lab ZIP. [Input manifest](originals/ROOT.sha256). The 10 Gap and 26 Info declarations are inherited once, not three times. The two supplemental semantics reductions contribute nine theorems and lemmas. The executable reference plus policy-decomposition proof contributes 34. [Type extraction](evidence/lean/Types.log) · [Axiom audit](evidence/lean/Closure.log) · [Five paired controls](evidence/lean/Reject.log). The new release tests preserve the original rejection cases separately.
