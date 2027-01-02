# Control when both the mediator and the last software writer can change

**RCC (Recursive Collapse Constraint) · Research supplement**  
Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어](REPORT.ko.md) · [Experiment and counterexamples](LAB.md) · [Limits and prior art](LIMITS.md) · [Proof index](INDEX.md) · [Reproduce](VERIFY.md)

**If “last writer” means a party with unrestricted unilateral power over the actual protected effect, a universal human veto is impossible.** If it means the last software role in a particular arrangement, its identity need not be trusted. Remove its unilateral power. A constrained relation between combinations of capabilities and actual effects can preserve the veto even if the mediator and writer act together. That relation and bounds on joint failures are material premises. We do not eliminate every premise by adding yet another trusted program.

We distinguish (i) human refusal, (ii) obligatory positive service, (iii) retirement of outstanding authority, and (iv) a changing physical response relation. A permanently silent installation meets (i) in isolation; it need not meet (ii). The paper concerns a single binary outcome per modeled evaluation. Include identity, timing, count or destination in separate obligations if those distinctions matter.

## 1 · Equivalence to an ideal reachable cone

[Endpoint.lean](proof/Endpoint.lean) reuses [the earlier certificate](proof/Mandate.lean#L94). State x includes relevant installed rules, carry-over and pending rights. For each trusted input i, a ranges over all jointly possible choices of mediator, writer, faults and environment. They may be correlated and adversarial. A boolean proposition E(x,i,a) denotes **whether the effect actually occurs**, not an acknowledgment. The target is

$$G(x,i,a)=\neg\mathrm{Stop}(x,i)\land\mathrm{Required}(x,i,a).$$

Specify Required independently of a hostile party's report. Use a mandatory-service class fixed before the adversary acts when noncooperation is to be tolerated. Next(x,i,a,b) may depend on the actual bit b. The same relation, external duties, possible choices and debt flag are used when evaluating different E. Every input must have a choice; every possible choice must have a nonempty successor set. Every possible outcome must meet the target and the extra duties, including constraints on transfers. No path from a reachable pending state may stay pending for H further transitions. In the parent law this is equivalent to closure and a bounded common decreasing rank on pending-to-pending transitions.

Let R be the state/input/choice rows reachable under G, including all possible choices at every reachable state. Denote the full objective by C. Then

$$C(E)\iff C(G)\land\forall z\in R,\;E(z)=G(z).$$

[replaceIff](proof/Endpoint.lean#L73). In the forward direction, actual coverage forces bit agreement on the actual invariant. Substitution preserves the transition relation there, so the **ideal** reachable cone is contained in that invariant. Conversely transfer the ideal certificate using row equality. This avoids discarding rows that a candidate suppresses by making a prior error.

A single possible release under stop contradicts the objective. So does an unavoidable refusal in a required row. [Unilateral failure](proof/Endpoint.lean#L99) · [strike](proof/Endpoint.lean#L104) · [unrestricted replacement](proof/RegimesE.lean#L68).

### Rewrites of the response mechanism itself

For a nonempty family V of effective responses on that common plant, let L be the pointwise AND and U the pointwise OR of their bits. Neither extremum need itself be offered.

$$\big(\forall E\in V,\ C(E)\big)\iff C(L)\land C(U).$$

[allVariants](proof/RegimesE.lean#L34). Every possible replacement must return the same required bit on the ideal cone. Hence the two extremes agree there as well, and conversely. For an order interval it suffices to check endpoints. [Any state-dependent mixture](proof/RegimesE.lean#L58) of this already-certified family also works. This result is not permission to mix arbitrary isolated proofs: if two variants leave different residual rights, those differences must be represented in the enlarged state and choices **before** checking each map. Checking two different plants separately does not meet this premise.

## 2 · Inverse physical response, without an assumed voter algorithm

For row z let D(z) be a direct release outside the selected network, t(z) the actual wiring mode, and S(z) the active contacts. Seek a law $F_t$ increasing under inclusion with

$$E(z)=D(z)\lor F_{t(z)}(S(z)).$$

The mode is not necessarily an announced version. If there is no reliable way to distinguish versions use the same mode. If a faulty selection is possible, enumerate that selection. Rows requiring a positive network response have $G=1,D=0$; negative rows have $G=0$.

[designIff](proof/Topology.lean#L30). A solution exists iff C(G) holds and:

1. no negative row has a direct release;
2. for each positive network row p and negative row v in the same mode, $S(p)\setminus S(v)\ne\varnothing$.

Necessity is monotonicity. For sufficiency take one series path containing all of S(p) per positive network row and join those paths in parallel. This is the least monotone completion. The largest completion permits a set only if it is not contained in a negative set of the same mode. [All solutions lie in this interval](proof/SeparationE.lean#L40). With arbitrary, not necessarily monotone logic, replace noncontainment by inequality ([proof](proof/SeparationE.lean#L86)). Neither arbitrary *design freedom* nor an invisible mode label is a guarantee against arbitrary *later corruption*.

When only an installed subset of contacts is observable, it must hit every directed difference set. [panelIff](proof/RegimesE.lean#L82) includes the installation budget. Adding a component that can itself energize a bad path is different. For a given library of jointly enabled resource subsets, pick one witness path per positive case. Their **union** must contain no whole forbidden path from any negative case. This condition is necessary and sufficient even with an upper bound on monotone cost: compress a feasible installation to the chosen witnesses or use the union itself. [budgetIff](proof/Topology.lean#L98). An empty forbidden path models a permanent bypass.

## 3 · Moving control, retained effects and a sharp resource boundary

Consider n distinct fault domains, binary contacts and a common instantaneous observation of the accumulated mask. This is a worst-case set model, not an independence or probability claim.

- During required service at least n−d domains act. The others may withhold selectively. All subsets with that guarantee are possible.
- Under veto at most r effective domains remain initially. Each of w intervals can contribute f more. Contacts can overlap and may disappear, but retention throughout the window is possible. All positions are symmetric in this special model.
- Up to e more prerequisites on **each route** can be bypassed. On the service side a whole route can be suppressed; at most a route occurrences may be lost. Distinct copies count separately only if that outage model is warranted.
- A route is a conjunction. A single satisfied route suffices. An effect is not undone by a later veto. When an episode is already irrevocable do not silently turn it into an uncommitted row.

Write $K=r+wf+e$. [complete](proof/ThresholdE.lean#L47) proves that after w intervals the reachable masks are **exactly** those of size at most $r+wf$ in this saturated model. For the converse split off the last f positions as needed. [exposedIff](proof/ThresholdE.lean#L63) absorbs e additional domains. A selective short can activate a route precisely when its uncovered prerequisites can be bridged ([geometryIff](proof/ForceE.lean#L30)).

**Fixed topology.** All routes must require strictly more than K contacts. Every service mask must contain at least a+1 route occurrences. Both conditions are necessary and sufficient. [diagramIff](proof/RealizationE.lean#L9) · [selective omissions and route failures](proof/SelectiveE.lean#L99) · [changing topology family](proof/ForceE.lean#L52). These conditions do not assume a silent untrusted actor will serve every incident route consistently. The observations in the OS lab are a smaller, synchronized subset.

**Synthesis.** With no cap on the number of installable routes, a design exists exactly when

$$n>d+r+wf+e,\qquad n_{\min}=d+r+wf+e+1.$$

Use every q-subset as a path with $K<q\le n-d$ and replicate each a+1 times. The Lean construction enumerates the finite masks, not hypothetical future fault locations. [Construction](proof/RealizationE.lean#L93) · [exact inverse](proof/SelectiveE.lean#L112). At equality in the minimum, a service mask with exactly K+1 contacts can only be served by a route equal to that mask on the inventory. Hence every such mask needs a+1 copies: $(a+1)\binom{n}{K+1}$ routes at the boundary ([tight](proof/ThresholdE.lean#L119), with the binomial count by elementary counting). This is not a minimum route count for larger n, and copies sharing failures may not be independent resources.

If $n\le d+r+wf+e$, the same effective mask can be required for service and permitted under veto. Even an arbitrary Boolean readout of **that mask alone** cannot distinguish equal inputs. [No-shorts version](proof/MobileE.lean#L127) · [arbitrary correlated fault-set criterion](proof/MobileE.lean#L27). With restricted correlated faults a numerical bound based only on cardinalities may not be necessary. If the adverse family cannot span all positions, recalculate the set criterion.

**An unobservable revision costs more.** When a single layout must serve a family B and e,a are fixed, exact feasibility requires

$$\forall i,j\in B:\quad d_i+r_j+w_j f_j+e<n.$$

One revision's worst service demand must be compared with **another's** worst refusal case. [across](proof/ForceE.lean#L65) includes arbitrary families. With n=5, one revision has (d,K)=(3,1), the other (1,3). Each works separately; a shared layout fails. [Counterexample](proof/ForceE.lean#L95).

**No unbounded carry.** With f positive and no bound on how long earlier effects may accumulate, no fixed finite n can succeed for every w, even with a different decision law for each w. [noLifetime](proof/MobileE.lean#L136). The proof does not grant a mechanism for expiring rights. Expiry must be achieved at the real endpoint, or all unexpired effects must be counted.

## 4 · Execution evidence and boundary

The [worker](contact.py) and [test harness](pipes.py) implement a controlled contact analogue on empty OS pipes. A route becomes readable as EOF when its last writer reference is gone, without a program tallying votes to open it. These are actual kernel effects, **not** an external electrical switch. [Measured route masks](proof/PipeRows.lean#L18) coincide with their incidence models at all 160 masks. An [abstract composition](proof/ClockE.lean#L48) uses the measured seven-domain table with every next revision number available, an explicit contact bound, immediate stop, and a two-tick retirement rule. [One tick fails](proof/ClockE.lean#L73). The bound on the input to this composition is supplied. No automatic causal relationship between an AI's capabilities and these bounds is asserted.

The practical design question is which actions independently suffice for a real effect, across concurrent and retired versions, and who can change those actions. If the adversary can add a direct effective route, change the outcome definition, or force enough contacts in one exposure window, the theorem identifies failure rather than promising protection.

[Proof scope](VERIFY.md) · [Notices and terms](notices/REUSE.md).
