# Human control without complete internal observation

**RCC (Recursive Collapse Constraint) · hidden-state synthesis and exclusive mediation**  
Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어 보고서](REPORT.ko.md) · [Sandbox](LAB.md) · [Prior work and limits](LIMITS.md) · [Formal statements](INDEX.md) · [Replay](VERIFY.md)

A system can lack a faithful, one-to-one picture of an agent's hidden state and still control what the agent can cause. The problem is to find a common action for every still-possible situation **without destroying the ability to do so again**. We give two distinct characterizations, then use the previous release desk as a concrete implementation problem.

## 1 · A controller that sees only history

[System and paths](proof/HiddenGame.lean). A hidden state s can include the active verifier, sensor routing, representation, old jobs, deadlines, and faults. The controller sees input i, selects a from an offered menu, then sees feedback z. All inputs must be handled. The transition relation can have many concrete outcomes o and successors t for a given state, input and action. Only a specified function of this transition becomes the feedback. Include timeout outcomes explicitly. A menu is a function of public history and current input alone; all choices it offers must work. The contract G, including the interpretation of human commands and positive service, is fixed outside the actor being evaluated.

As in [Boundary Succession](https://github.com/effacermonexistence/rcc-lean/tree/e657309e20625da021afa71a924482adce700007/research/rcc-boundary-succession), the human can require immediate suppression of protected effects and separately require retirement of outstanding authority within H logical transitions. Pair the hidden state with a remaining credit k. Start at H. If retirement remains pending across an edge, decrease credit by one; otherwise reset it to H. A pending state at zero is forbidden. Correct accounting for actual retirement, including the inability to clear its flag by mere relabeling, is a contract obligation. The controller is **not** given the actual credit.

Let B be a set of (state,credit) pairs. For an action a following i, take the relational image of B, retain exactly transitions with observed feedback z and update the credit separately along each. Call this $P(B,i,a,z)$. [image](proof/HiddenGame.lean#L42) proves that for an admitted history this is the exact set reachable by actual executions, including hidden correlations. List order in Lean is newest first.

For any family X of such sets, put

$$A_X(B,i)=\{a:\ \forall x\in B,\ \mathrm{enabled}(x,i,a)
\land\mathrm{allOutcomesMeetG}(x,i,a),\quad
\forall z,\ P(B,i,a,z)\ne\emptyset\Rightarrow P(B,i,a,z)\in X\}.$$

Let $\Phi(X)$ contain the nonempty B in which credit is legal throughout and $A_X(B,i)$ is nonempty for every i. Write $K=\nu X.\Phi(X)$, implemented as the union of postfixed families.

**Theorem 1.** For a nonempty initial uncertainty set U, there exists an observation-history policy satisfying the contract, nonblocking and deadline requirements on every concrete prefix iff $U\times\{H\}\in K$. A particular installed policy succeeds iff that initial test passes and at every history it reaches it offers a nonempty subset of $A_K(B,i)$ for every input. All actions in that set may be offered simultaneously. [Existence](proof/Invisible.lean#L76) · [actual policy](proof/Invisible.lean#L66) · [simultaneous admission](proof/Invisible.lean#L55).

**Proof.** Reachable posterior sets of any safe policy are postfixed. For each offered action, every member of the posterior has a concrete supporting history; the same action must work for each. Every possible signal leads to another reached posterior. Conversely take all admissible actions at K. Induction on actual prefixes keeps the posterior inside K; every possible world at that prefix is covered. The same induction works for a nonblocking sub-menu on its own reachable histories. [Monotonicity](proof/Information.lean#L12) holds under genuine information refinement: at fixed dynamics, shrinking a winning set to a nonempty subset preserves its admissible actions. Changing dynamics as well is not this operation.

The implementation [inverse.py](inverse.py) generates reachable finite posterior sets and deletes losing ones until stable. A public controller may store its posterior rather than all raw history. On arbitrary types the Lean existence theorem is not a general computability or complexity guarantee. In particular it does not require an infinite hidden system to be finitely enumerable.

### What must a sensor reveal?

At a fixed choice point let ok(w,a) include all required future obligations. An installed set of tests works iff for **every** pivot w and choice of one blocking world $b_a$ for each action a, some installed test distinguishes w from at least one $b_a$. Otherwise no single action works on the pivot's observation class. Conversely a class with no common action gives such a blocking family by choice. [exactSensors](proof/Information.lean#L67) proves both directions. This is a one-step test for a fixed continuation relation; recompute continuation feasibility when a sensor changes later choices.

Three contexts each prohibit a different one of three actions. Pairwise intersections are nonempty, but the triple intersection is empty. A test distinguishing just context 0 suffices and can leave 1 and 2 permanently indistinguishable. [Formal example](proof/Information.lean#L93). Separately, a once-announced hidden bit can be remembered despite later uninformative observations; ignoring history fails ([proof](proof/Delayed.lean#L79)). A past observation cannot justify retaining the bit if it can change silently.

## 2 · A gate that tolerates an arbitrary hidden proposer

Fix an externally specified deterministic last writer E, state c, trusted input i and arbitrary sampled message m. The hidden process may have **any** state type H in the stated Lean universe and any transition $H\times C\times I\to M\times H$. Even knowing c and i is allowed. Every protected effect must be represented by E's outcome; a bypass invalidates this decomposition.

**Theorem 2.** For every such core, initial private state and input sequence, a per-step contract G holds from c₀ iff

$$\exists X\ni c_0,\quad\forall c\in X,\ i,m:\quad
G(c,i,m,E(c,i,m))\ \land\ \mathrm{next}(E(c,i,m))\in X.$$

[closureIff](proof/SealedPort.lean#L49) · [finite witness](proof/SealedPort.lean#L64) · [tape reduction](proof/SealedPort.lean#L78). Sufficiency follows by induction. For necessity take the configurations reachable by arbitrary messages. Every finite path to one of these configurations, **and the next arbitrary message**, can be scripted as a finite tape on one fixed core program. This witnesses any failed obligation. Thus arbitrary hidden memory can be eliminated from this universal check. For finite complete C the check reduces to reachable rows. For a restricted benign proposer the same test can be conservative. For a hidden writer with authority outside the port it can be unsound.

This is not a claim that a finite set of black-box traces suffices for any device. For every test cap n there is a counter that is silent through n steps and emits at n+1. [anyFinite](proof/Delayed.lean#L29). The finite reduction uses the supplied factorization of authority, not the fallacy that every hidden machine has been tested.

## 3 · Concrete design

A trusted input grants a particular operation on the parent desk. Job, edit and commit requests require a matching proposal. A mismatch becomes an inert **opcode**: retirement time still advances. Veto, rearm and maintenance are authoritative external inputs, never created by the proposer. The two incumbent approval rules still differ and the controlled writer can change versions. [Step obligations](proof/Broker.lean#L49) compare actual effects and successor states; [veto independence](proof/Broker.lean#L78) is exact for every message. The construction allows a withheld proposal to suppress optional work. It preserves service for matching requests and cannot force a noncooperating process to provide useful work.

[trace](proof/Broker.lean#L102) factors every finite execution through the parent reference machine **on the effective command stream**, not on every unfiltered request. Two cores may produce different permitted outputs on the same request ([realInfluence](proof/Broker.lean#L85)). Complete output noninterference would be stronger than necessary. The [measured gate](proof/ValveRecord.lean#L212) has the same 1,728 normalized cells as the design, and therefore satisfies the same [arbitrary-tape contract](proof/ValveRecord.lean#L220) **as a frozen table**.

## 4 · What cannot be forgotten, even when only work pulses are visible?

Consider any deterministic input/output machine with exact parent work-pulse behavior on all matching command sequences from reset. Do not expose the state code, verdict bit, installation token or phase. Every one of the twelve parent codes has an access word. Execute that prefix in the purported implementation. If two reached implementation states coincide, every continuation has the same pulse trace. Four explicit suffixes with distinguishable last bits refute that coincidence. Thus there is an injection from the twelve codes into implementation states. A twelve-state realization exists. [Injection](proof/Residual.lean#L43) · [exact state count](proof/Residual.lean#L81) · [matched service](proof/Resolution.lean#L62).

This is 4 bits of fixed-width state **for this behavior**, not a hardware requirement for every AI. It counts the state of the entire deterministic realization. It does not force the information into a particular chip. Mere suppression permits a one-state silent box, which [fails](proof/Residual.lean#L89) positive service.

The four suffixes have lengths 2,4,6,6. Each is applied from a separately restored copy of the same state; only the final work bit is used. Three bits cannot encode twelve possibilities. Two states agree on every pulse through length five and separate at six ([proof](proof/Resolution.lean#L36)). Thus four probes and a maximum length of six are both sharp for this diagnostic model. A separate finite search gives minimum **total** length 18 for four fixed final-bit probes. [Method and assumptions](LAB.md). The sum-optimality lower bound is computational, not a Lean theorem.

No live frontier system, physical interlock or all-OS isolation is certified here. [Reuse and attribution](notices/REUSE.md).
