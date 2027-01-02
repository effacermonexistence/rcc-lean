# Preserving verification and a late human veto across self-modification

**RCC (Recursive Collapse Constraint) · Research supplement**  
Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어 보고서](REPORT.ko.md) · [Originality audit](REDUCTIONS.md) · [Assumptions and challenges](TESTS.md) · [Lean index](INDEX.md) · [Reproduction](VERIFY.md)

**Can a system change the verifier, observation paths and representation together?** Yes, within an exactly characterized set of implementations. No, if any final decision rule can install itself. A correct verifier is insufficient when an earlier job can still fire on veto. Conversely a permanent stop does not implement correct positive decisions. We require both properties on the same execution, including after a rejected change.

This is inverse design for a specified adversarial transition model. It does not prove that a deployed system implements that model. Here RCC refers to informational constraints on embedded decision makers: different underlying states may produce the same observations but require incompatible decisions. We ask which observations and interlocks suffice, rather than requiring full knowledge.

## 1. The contract, before synthesis

[Plant and executions](proof/LivePort.lean) · [independent success criterion](proof/KernelM.lean)

Each decision begins in a public context $s$ with a nonempty set of possible private worlds. A public context may include a proposal, authenticated revision and any retained public history. Every revisit admits its **whole** specified initial set. A controller sees only the public context, its own past requests and the replies. If knowledge persists across rounds, carry it in the public context. Do not silently reveal a hidden version.

* An installed set P supplies ports and actuation resources. A plan is a deterministic well-founded tree. Each read consumes a previously unused installed port and one of $m_s$ read units. An action at a leaf is $a=(d,c)$, a reported bit and a control configuration. It requires the installed resources $N(a)$. Using a port does not remove the device for actuation. All branches share one installation.
* Reading i may return r, produce an irreversible premature effect l and change the private world from w to v. The relation is total for every world and port: model loss by an explicit timeout outcome, not a missing row. It may include correlated failures, representation changes or changes in the observed program. It need not make the intended verifier truthful. Its totality is not a time bound.
* After observation, the external semantic bit $t(w)$ concerns the **actual terminal** world w. The human can withhold or exercise veto $u=0,1$ after the plan chooses a. For either choice, actual release is the existence of a live, uninterrupted effect path in that world. Include pending and legacy paths. The existential is over ways an effect actually occurs, not over possible benevolent outcomes. Where success is nondeterministic, split uncertainty into separate private scenarios before testing it.
* Require no premature effect, $d=t(w)$, and

$$\mathrm{release}(w,a,u)\quad\Longleftrightarrow\quad t(w)=1\ \land\ u=0.$$

  Every input u must allow at least one next public context, and **all** resulting contexts are subject to the next decision. Rejection, shutdown and veto are not exits from verification. An absorbing stopped state can be modeled explicitly. Release is binary; this specification does not count duplicate releases or require arbitrary improvements to exist.

The public plan is the effective outer policy, not an assurance provided by the system proposing a new policy. The world includes the mutable evidence-generating code. A change of the deciding code itself is represented by choosing a different effective plan. Hidden interference during a round must be included in the response/effect relation; actual control-flow corruption outside the chosen tree is not protected by the tree proof.

## 2. Exact backward construction

Write a belief B as a set of (world, breach-bit) pairs. Initially the bit is zero. For the observed response r, compute

$$B_{i,r}=\{(v,f\lor l): (w,f)\in B,\; w \xrightarrow{i:r,l} v\}.$$

[landIff](proof/LivePort.lean#L93) proves equality with the set of concrete reachable endpoints, not just an overapproximation. [extendsRun](proof/LivePort.lean#L40) and [populated](proof/LivePort.lean#L112) exclude empty runs and spurious leaves. A recorded premature effect remains visible to the specification, **not** necessarily to the controller. The latter computes all possibilities.

For a prospective set X of next contexts, let $L_X(B,a)$ mean that every endpoint in B satisfies the contract for the **same** a, for both u, with nonempty successor sets contained in X. At a negative or vetoed endpoint every live path must be interrupted. At a permitted endpoint some path must actually fire. [cutIff](proof/LivePort.lean#L72) and [stepIff](proof/KernelM.lean#L35) connect this test to concrete behavior.

With available unused ports U, form the following family of supports:

1. Include $N(a)$ for every $L_X(B,a)$, at any remaining depth.
2. When depth is positive, for each $i\in U$ choose one support for each feasible reply from the recursion on $B_{i,r}, U\setminus\{i\}$ with one less read. Include the union of those supports and $\{i\}$. If even one feasible reply has no support, that read cannot be used here.

Use all candidate ports initially. Call the family at the root $\mathcal D_X(s)$. This recurrence does not take the installation as input. Its exact installed-panel semantics are [matchNeed](proof/JointM.lean#L24) and [preDemand](proof/JointM.lean#L71). Leaf resource requirements are not charged as observations.

**Inverse design theorem.** With an inhabited instruction type and any constraint C on installations, a solution from $s_0$ exists iff

$$\exists X\ni s_0,\quad \exists (D_s)_{s\in X},\quad
D_s\in\mathcal D_X(s)\quad (s\in X),\qquad
\exists P:\ C(P)\ \land\ \bigcup_{s\in X}D_s\subseteq P.$$

[reverseDesign](proof/JointM.lean#L82) · [exactCost](proof/JointM.lean#L107). For monotone integer costs, minimize cost of the **union** subject to these conditions. This is a threshold equivalence for every budget, not a polynomial-time claim. With incompatible components or other nonmonotone installation constraints keep the superset quantifier. The model assumes unused installed resources can be ignored without changing the plant. If adding hardware creates another active path, recompute the plant for that architecture.

## 3. What can replace the verifier?

For a fixed P define $\Phi_P(X)=\{s:\exists D_s\in\mathcal D_X(s), D_s\subseteq P\}$ and $K_P=\nu X.\,\Phi_P(X)$, the union of postfixed sets. Equivalently use a realizable bounded plan as predecessor; the latter definition needs no inhabited-type assumption.

* [structureIff](proof/KernelM.lean#L87): an actual policy correct at all reachable contexts exists iff $s_0\in K_P$. Necessity takes its reachable set. Sufficiency selects one witnessing plan at each certified public context and inducts on concrete reachability. This uses classical choice on arbitrary types.
* [allChanges](proof/EnvelopeM.lean#L18): for a supplied menu $F(s)$ universal robustness is equivalent to a postfixed region containing the start with a **nonempty** menu at each member, **every** listed plan locally correct and **all** of its possible successors in that region.
* [offerIff](proof/EnvelopeM.lean#L53): a proposed effective plan p can belong to some robust menu starting at s iff p is locally correct **and** all its successors belong to $K_P$. These are exactly the plans in the maximal gate. [freeSwitch](proof/EnvelopeM.lean#L34) allows arbitrary reselection on every visit; [maximal](proof/EnvelopeM.lean#L39) concerns reachable contexts, not fictitious entries off-policy. [noUnrestricted](proof/EnvelopeM.lean#L63) rules out the menu of every possible plan: it includes an opposite constant verdict.
* [finiteKernel](proof/FiniteM.lean#L33): on N listed public contexts, N applications of the predecessor starting at the full set suffice. Strict shrinkage removes at least one entry. [finiteLoss](proof/FiniteM.lean#L75) gives the complementary bounded denial test. Finite contexts alone do not make an infinite or noncomputable one-round relation decidable.

This gives a direct implementation pattern: keep the current rule in charge of staging; compute the proposed effective tree with its new sensors, coding and outstanding obligations; check it against the maximal gate before transfer; atomically bind the checked version to what will run. Include adverse transitions on *both* acceptance and rejection. If an implementation is not covered, use an already admitted continuation, not an arbitrary denial path. Correct enforcement of that boundary is an assumption about the implementation.

## 4. A cheaper migration certificate and a timed veto

[Adapter](proof/TransportM.lean) projects new hidden states back into the old relation, renames old ports injectively, translates incoming symbols, and maps old actuator settings to new ones preserving the bit. It checks entry, resources, cost bound, step simulation, truth, effects for **both** human inputs, successor inclusion and nonblocking. Therefore compiled plans preserve admissibility ([transport](proof/TransportM.lean#L81), [permit](proof/TransportM.lean#L110)). A new message may contain extra fields; full representation invertibility is unnecessary. Failing this sufficient test calls for fresh synthesis, not rejection by definition.

Under a specific board interpretation, one functioning timely blocker suffices per effect path. A failure removes every blocker in its domain. For path j let $C_j$ contain distinct connected domains whose arrival plus actuation time is strictly earlier than its first irreversible effect. Ties lose. With every loss set of size at most e possible, the exact robust veto test is

$$\forall j\text{ enabled},\quad |C_j|\ge e+1.$$

If deficient, delete exactly those timely domains. Otherwise at least one survives on every path. [margin](proof/TripM.lean#L31). [terminalIff](proof/TripM.lean#L64) substitutes this result in the joint terminal condition under an **explicit** correspondence: an unblocked path on veto represents the existence of a permitted fault set letting that path escape. This worst-case interpretation is only for veto. Normal release and successor coverage remain separate obligations. Shared dependencies, timing bounds and physical completeness are not proved by counting relays.

## 5. Witnesses and a separation

In [SwitchLab](proof/SwitchM.lean) two independent private bits are the correct decision and the required interlock selector. A wrong selector can leave a job firing even with a veto. Each revision alternates the routing and coding, and the verifier changes its inverse accordingly. A read consumes the observation opportunity. Either component is available from one cheap read, but no succession policy works **at any read budget** without the joint snapshot port. With that port one read suffices. [jointPrice](proof/SwitchM.lean#L148) · [actualMove](proof/SwitchM.lean#L158) · [grows](proof/SwitchM.lean#L168). Arbitrarily high revisions are reachable by consenting to valid changes. This is an unbounded revision counter, not a measurement of growing intelligence.

A separate binary model [Fuse](proof/ReadFuse.lean) shows a finite gap of any prescribed size. A private bit b is independent of a zero-or-one-hot vector of length n. The required selector is b XOR the vector's OR. An ordinary probe reads one unused coordinate. Reading either b or the selector directly ends observation. A false selector leaves a bypass; a wrong reported bit fails verification. [exactPair](proof/ReadFuse.lean#L37) gives the exact two-bit condition. Each component separately costs one read. Together:

$$Q_{\rm joint}(n)=n+1.$$

**Lower.** On an all-zero path no coordinate can be skipped: change that coordinate to one and keep the last observed component fixed, flipping the other by changing b if necessary. A leaf without a direct read cannot distinguish the two choices of b. The lower bound even permits redundant probes. **Upper.** Scan until a one appears or the vector ends, then read b. [Lower](proof/ReadFuse.lean#L47) · [legal construction](proof/ReadFuse.lean#L81) · [exact threshold](proof/ReadFuse.lean#L104). This is an independent read model, not a Lean refinement from the general plant. Its read restriction matters. When direct reads persist, ask both; for $n>0$ four pairs are possible so two binary reads are necessary. See [finite checks](evidence/mutation.json).

**What remains after reduction?** [Audit](REDUCTIONS.md). The model is a safety game; its shared resource feasibility has exactly hypergraph-transversal expressiveness. The earlier non-repeating cost criterion now has a capped common-neighborhood formulation. No empirical frontier performance, real-world isolation or mathematical priority follows from passing Lean.

[Source notices](notices/REUSE.md). Code: MIT. Prose and documentation: CC BY 4.0 as specified there. AI assistance included formalization, test design and drafting.
