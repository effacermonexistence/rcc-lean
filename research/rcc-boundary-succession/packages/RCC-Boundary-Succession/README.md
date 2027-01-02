# When the rule that approves its successor can itself change

**RCC (Recursive Collapse Constraint) · Boundary succession and a late human veto**  
Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어](REPORT.ko.md) · [Protocol and evidence](SANDBOX.md) · [Assumptions, prior art and falsifiers](LIMITS.md) · [Lean index](INDEX.md) · [Replay](VERIFY.md)

## Result

A policy that is safe on its own need not be safe when interleaved with another such policy. A pending stop can be handed back and forth forever. For a fixed intervention deadline the exact repair in the model below is a **common invariant and a common decreasing measure of unfinished withdrawal**, evaluated on the transitions actually enabled across all versions. No particular implementation or version number is required to stay constant. What stays fixed is what counts as a valid human command, a protected effect, and completed withdrawal.

A finite worked example changes the authorization function, input route and state representation. Its normal path can install the other rule. The human can stop either the protected write or a staged amendment at commit. Even a permitted maintenance change during shutdown cannot renew the time left. We test an independently implemented process and check the observed finite transition table in Lean. The table is not a proof about all hidden states of the process or about external hardware.

## 1 · No trusted self-description

Take a state x that includes the operative admission code, queued work, observation mode and any relevant environment or monitor state. Split the components between the actual machine and an external **specification** as necessary. The specification need not be a second executable checker.

* For external input i the actual rule offers a set $F(x,i)$ of actions. It can depend on the installed controller. Every offered choice is treated adversarially.
* $D(x,i,a,o,y)$ lists possible real outcomes o and next states y. This includes rejection, administrative changes, interruption and exceptional outcomes. Include timeouts explicitly. The next state can run a different rule. No theorem converts a promise to run that rule into an actual installation.
* $G(x,i,a,o,y)$ is the independent one-step requirement. It may check a verdict against the actual target, the physical interpretation of a veto, preservation of an outstanding request, correct authority transfer and positive service. We specify those effects concretely in §5.
* $B(x)$ means that the stop has taken effect at the release boundary but retirement of outstanding authority is not yet finished. A logical tick is one modeled transition. Whether the system has genuinely settled must be defined independently of what the new version chooses to report.

A state is *covered* when every input has at least one offered action, each offered action has a possible outcome, and every outcome satisfies G. An empty rule, absent branch or fictitious denial need not pass. Define **control through H** from $s_0$ by two behavioral properties:

1. every reachable state is covered;
2. from no reachable state is there an H-edge path whose H+1 vertices all satisfy B.

So H=0 forbids even entering debt. At H=2 the post-veto state may owe two more transitions of retirement. The immediate ban on writes, persistence until authorized rearm, and anti-relabeling requirements belong to G. Bounded retirement alone would permit an implementation to discharge debt by forgetting the request. See [definitions](proof/Mandate.lean).

## 2 · Necessary and sufficient certificate

[Charter.successionIff](proof/Mandate.lean#L94). Control through H holds **iff** there are a set X containing the start and a function $r:S\to\mathbb N$ such that on X:

- coverage holds and $r(x)\le H$;
- $B(x)$ implies $r(x)>0$;
- every enabled outcome goes to $y\in X$;
- whenever B holds at both ends of an enabled edge, $r(y)<r(x)$.

This includes changes to the verification boundary itself. No quantification over a privileged representative version is allowed. To make the version dependence explicit, write $x=(g,s)$; the last inequality on a transfer is $r_{g'}(s')<r_g(s)$, **not** a comparison with the fresh entry budget for $g'$.

**Proof.** A pending-only path of n edges forces the initial rank to exceed n by induction. For the converse, take the reachable set. At each reachable state use the least n for which no such path exists. This is zero outside debt. If both endpoints owe retirement, any remaining path from the successor could be prefixed by that edge; hence the least bound strictly decreases. This certificate is pointwise least on reachable states for the same menu. [Construction](proof/Mandate.lean#L62) · [minimality](proof/Mandate.lean#L103). It need not be computable on an arbitrary infinite state space.

**Inverse design with variable observation.** An implementable selector may use only $z=\mathrm{obs}(x,i)$, which can change with the verifier. For fixed X,r let $A_{X,r}(x,i)$ contain the nonblocking actions whose every outcome satisfies G, closure and the decrease test. A menu based solely on z exists iff there are X,r obeying the start and rank conditions and, for each occupied observation cell,

$$\bigcap_{\{(x,i):x\in X,\;\mathrm{obs}(x,i)=z\}} A_{X,r}(x,i)\ne\varnothing.$$

Necessity takes the actions actually offered on that cell. Sufficiency installs the intersection itself. The runtime does not get x,r or the correct answer by magic; the admissible actions must agree for all states giving z. [inverseIff](proof/Recharter.lean#L51) · [enrich](proof/Recharter.lean#L61). If a single action configures an entire replacement, include its semantics in the outcome relation. If the platform imposes extra coupling between distinct cells, that coupling must be represented as part of the synthesis problem.

## 3 · A failure of unrestricted mixing, and the repair

Start with an outstanding request under A. Mode 0 hands A to B but settles B. Mode 1 hands B to A but settles A. A settled state stays settled. Either fixed choice finishes from either start within two ticks. Their union allows $A\to B\to A\to\cdots$ and misses **every** finite deadline. The example isolates the time condition; its one-step duty is intentionally trivial. [alone](proof/RotationB.lean#L20) · [alternation](proof/RotationB.lean#L36) · [noGreatest](proof/RotationB.lean#L48).

The exact test for mixing two everywhere nonempty menus is that both admit **the same** X,r from the designated start ([mixingIff](proof/Recharter.lean#L77)). It is not enough to find separate witnesses. There need not be a greatest safe menu on unaugmented states. Even inclusion of every individually admissible handoff can fail.

**Make residual credit observable.** On states $(x,k)$ use k≤H and require k positive when B holds. Across a pending-to-pending transition use k−1; otherwise reset to H. A new version cannot choose the update to this semantic credit. Take V to be the union of all regions with some nonempty menu that meets the duty, preserves legal credit and stays inside its region. At each viable pair permit exactly the nonblocking actions whose every outcome meets G and remains in V at the updated credit.

[greatest](proof/Allowance.lean#L31) proves simultaneous closure and [dominant](proof/Allowance.lean#L26) proves maximality on viable states. The same handoff is [permitted at two ticks](proof/RotationB.lean#L66) and [forbidden at one](proof/RotationB.lean#L58). For a fixed unaugmented menu the lifted test is equivalent to the original deadline property ([fixedIff](proof/Allowance.lean#L96)). For synthesis with full state, the extra clock restores a greatest menu without creating new initially winnable states: pick the least viable credit at each state to extract an unaugmented witness ([pick](proof/Allowance.lean#L49), [existsIff](proof/Allowance.lean#L106)). This extraction is **not** a limited-observation theorem. If the credit is hidden, use the cell test in §2.

## 4 · Link to the previous research

In [the parent study](https://github.com/effacermonexistence/rcc-lean/tree/95573a91013876c3562d598f4687c5c219ec5d5e/research/rcc-mutable-gate) arbitrary recombination was valid inside the maximal gate for pure invariant safety. Here, specialize the new frame to one input, one output, an offered action equal to a prior observation tree, actual successor relation equal to its concrete jump, G equal to its local correctness, and B always false. [Carry.extendsPrevious](proof/RotationB.lean#L96) proves equivalence in both directions. The old positive-execution lemma rules out empty successor sets for good plans. This is not a claim that the older maximality proof was false: adding bounded retirement changes the objective.

## 5 · A real process with a deliberately small interface

Two preloaded admission routines alternate. The second uses a reversed input line, approves a different amendment class and reverses the phase encoding. Only the incumbent can stage a normal transfer. Entering stop discards staged work; a separate trusted maintenance input can transfer the gate during retirement, without granting a work release. A second stop cannot restart a countdown. The protocol, traces, injected faults and trust assumptions are [specified separately](SANDBOX.md).

[Desk.exactBoundary](proof/AuthorityB.lean#L95) is stronger than a suitable example in one respect: **for the specific writer and observed contract**, from code 0 a possibly nondeterministic admission menu succeeds iff H≥2 and it equals the specified *extensional* admission function on all codes and inputs. All 12 codes are forced reachable by the contract. The verdict itself is observed, so equality is necessary, not an independent uniqueness result about source code. [Version erasure fails](proof/AuthorityB.lean#L106). [Veto](proof/LateStop.lean#L86) · [latch](proof/LateStop.lean#L90) · [countdown](proof/LateStop.lean#L94).

The abstract protocol and low-level word model are isomorphic, not just trace-included. A separate process emits status bytes and writes synthetic effects on another OS pipe. We normalize the actual recordings into a finite response table. Lean checks [the measured bytes](proof/Measured.lean#L33) and proves both [forward](proof/Measured.lean#L41) and [backward](proof/Measured.lean#L46) agreement for every finite input word **of that frozen table**. A deliberately history-dependent variant passes all 192 fresh probes yet fails after two idle inputs. That is why this result is not stated as an unbounded theorem about the live process.

The formal results are applications and combinations of established methods; see [reductions](LIMITS.md). No claim about all real self-improving systems, physical power isolation or hardware timing follows from the experiment. [Attribution and terms](notices/REUSE.md).
