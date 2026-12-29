# Prior-art matrix · 1.4.0

[Per-theorem exact Lean types](classification.json) · [443 identifiers and source locations](../verification/INDEX.md) · [Narrative comparison and limits](README.md)

Families group related proofs, not one-to-one claims of equivalence to the cited paper. A comparison can be a contrast. The classifier uses the proved type for quantifiers, the following rows for interpretation. Technical lemmas inherit a family comparison unless separately classified. Confidence concerns reduction, **not priority**: high for stated identities and counterexamples, moderate for analogies, low for historical clearance.

## A · RCCAdoption, RCCChannels, RCCReduction, RCCGraph, RCCFutureEvidence, RCCExample, RCCAlphabet, RCCSeparation, Reduction

[Pawlak 1982; Feizi and Médard 2010](https://arxiv.org/abs/1011.5496)

| Comparison | Scope |
|---|---|
| Assumptions | Pointwise safety, fixed trial, side information. |
| Quantifiers | One view or all coarsenings of the same source; not all utilities. |
| Forward | Select hazard-free classes. For robustness union conflicts over coarsenings. |
| Reverse | An unblocked merged pair admits an indicator; a proper coloring excludes every such pair. See reductions and the active-support specialization. |
| Residual | RCC repair objective and minimal support summary; parent counting/rough-set arguments elementary. |

## B · Service

[Lindley 1952; Le Boudec and Thiran 2001](https://leboudec.github.io/netcal/)

| Comparison | Scope |
|---|---|
| Assumptions | Discrete work-conserving queue. |
| Quantifiers | Uniform over all intervals, not just a time average. |
| Forward | Unroll reflected partial sums. |
| Reverse | Interval excess bounds every backlog by induction. |
| Residual | An integer specialization, not a new stability theorem. |

## D · Deadline, Slots, Band

[Balka and Keleti 2024 Thm 7.7; compare Shannon 1948](https://arxiv.org/abs/2308.02639)

| Comparison | Scope |
|---|---|
| Assumptions | One anticipatory message stream, irrevocable outputs, homogeneous branching by depth. |
| Quantifiers | Each finite deadline simultaneously, not separate codes per depth. |
| Forward | Disjoint extensions give integer slots. Stationary binary-to-ternary impossibility follows also by a Lipschitz map. |
| Reverse | Allocate slots and trace prefixes back. Qualitative nonexistence alone gives no finite lower bound; variable schedules may not be self-similar. |
| Residual | Quantitative finite obstruction and time-varying divisibility criterion isolated for review. |

## F · RCCBoundary, RCCScope, RCCStructuralFailure, FourOnly, Observer, Compression, FourBridge, RCCConditions, RCCAlignment

[Moses 2016 Thm 3.1; Mathlib Function.factorsThrough_iff](https://arxiv.org/abs/1606.07525)

| Comparison | Scope |
|---|---|
| Assumptions | Deterministic local action, pooled view, fixed target. |
| Quantifiers | For each policy a bad world vs one bad world for all. |
| Forward | Equal observations force equal actions. |
| Reverse | Define the common target on each fibre; choose a default off-image. For sets of valid actions require a common selection. |
| Residual | Failure vocabulary and source-premise audit, not a stronger factorization law. |

## L · Cells, RCCBattery, Families

[Fomin, Lokshtanov, Panolan and Saurabh 2013](https://arxiv.org/abs/1304.4626)

| Comparison | Scope |
|---|---|
| Assumptions | Admissible old supports, arbitrary realizable trials. |
| Quantifiers | Every disjoint pair or singleton and forbidden support must be served somewhere. |
| Forward | Expand partitions into their cells; take the demanded positive and negative sets. |
| Reverse | Realize a missed demand with two views. A row gives a binary test but not necessarily an optimal packing. |
| Residual | General support-to-test interface; not a new row-separation condition. |

## M · RCCRounds, Binary

[Bae 2026, round labels; compare de Werra 1971](https://www.numdam.org/item/M2AN_1971__5_3_3_0/)

| Comparison | Scope |
|---|---|
| Assumptions | All singleton and pair cells; compare proper edge colorings, not merely local balance. |
| Quantifiers | Worst case over all trials. |
| Forward | Pairs are matching edges, singletons are idle vertices. Binary complements cannot both be small from five points. |
| Reverse | Round-robin or use one bit per cell. Ordinary edge coloring alone does not enforce residual capacity. |
| Residual | A constrained scheduling specialization. No dependence on a degree-balancing theorem. |

## O · RCCOntology, RCCWitnesses, RCCFalsification

[Bae 2026, archived ontology](https://github.com/effacermonexistence/rcc-lean/tree/v1.2.0/fidelity)

| Comparison | Scope |
|---|---|
| Assumptions | Operational predicates for process or information conflicts. |
| Quantifiers | Existential separating traces, not all systems. |
| Forward | Unfold the predicates on the given finite trace. |
| Reverse | A detector output cannot imply a hidden cause without identifiability. |
| Residual | Formalization choice and examples, no external detection theorem. |

## P · CausalCone, Locality, History, PhysicalBoundary, Feedback, Neighbor, LineWorld, IncomingWave, Horizon

[Bär, Ginoux and Pfäffle 2007, Thm 3.2.11 (analogy); Bae 2026](https://arxiv.org/abs/0806.1036)

| Comparison | Scope |
|---|---|
| Assumptions | Finite propagation and admissible witnesses in discrete models. |
| Quantifiers | Decision-time distinction, not impossibility at every later time. |
| Forward | Induct over information paths. Vary outside a cone while preserving the queried history. |
| Reverse | Outside variation alone need not survive; use persistence or explicit shift. No converse to the continuous PDE theorem. |
| Residual | Conditional physical interpretation and examples, not a theorem of cosmology. |

## Q · RCCActive, QueryCost

[Saettler, Laber and Cicalese 2014](https://arxiv.org/abs/1406.3655)

| Comparison | Scope |
|---|---|
| Assumptions | Point queries with the null input and independent singleton alternatives. |
| Quantifiers | Worst path of an adaptive policy, not distributional average. |
| Forward | Flip one unasked coordinate; retained classes bound candidate positions. |
| Reverse | Enumerate remaining coordinates. General decision-tree instances need not reduce back. |
| Residual | Passive/active examples share a single repair task. |

## S · Antichains

[Sperner 1928; Zhao and Zhang 2024 Thm 19](https://arxiv.org/abs/2402.05596)

| Comparison | Scope |
|---|---|
| Assumptions | Coincidence sets at an anchor. |
| Quantifiers | All ordered competitors at that anchor, not just existence. |
| Forward | Singleton hazards force noncontainment. |
| Reverse | An antichain at one anchor does not give a code. All anchors, distinct signatures and the outsider requirements do. |
| Residual | Independent chain proof of a known bound. |

## T · RCCDynamics, RCCPremises, RCCRecurrence, RCCRecurrenceBridge, RCCPersistence, RCCQuantifierBridge, RCCInevitability, RCCCounts, RCCNullRecurrence, RCCRunSize

[Bae 2026, scope Q1–Q7; comparison: Bousquet et al. 2021](https://arxiv.org/abs/2011.04483)

| Comparison | Scope |
|---|---|
| Assumptions | Binary history or explicit run classes, possibly a null ideal; not iid PAC. |
| Quantifiers | Late witnesses vs one run vs all runs vs almost surely for each rule. |
| Forward | Announce a deterministic next bit. An eventually correct run is named by its last-error prefix; finite prefixes are countable. |
| Reverse | A listing allows prediction from the earliest compatible path. For a fixed rule the exceptions are countable; singletons null suffice under countable closure. No reverse transfer to general learning rates. |
| Residual | Elementary enumeration/diagonal argument and controlled separation, not a new probabilistic law. |

## U · Trials

[Boole inequality; Alon, Moshkovitz and Safra 2006](https://web.math.princeton.edu/~nalon/PDFS/GPGames1.pdf)

| Comparison | Scope |
|---|---|
| Assumptions | Uniform list draws with replacement, bounded per-demand misses. |
| Quantifiers | Some sequence covers every demand. |
| Forward | Count rectangular failure sets and sum their sizes. |
| Reverse | A successful sequence need not make the union bound below one. |
| Residual | No new probabilistic inequality. |

## V · ChangingViews, CapacityTest, SideInformation, MenuCriterion

[Witsenhausen 1976](https://doi.org/10.1109/TIT.1976.1055607)

| Comparison | Scope |
|---|---|
| Assumptions | One-shot view with side messages; some channels selected before observing. |
| Quantifiers | A common decoder vs a different decoder per mode. |
| Forward | Count conflicting messages or join incompatible vertices. |
| Reverse | Use labels within each class; joint observability is not arbitrary query access. |
| Residual | Access schedule changes the input, not the counting principle. |

## W · BinaryWork, Calibration, Robust, Results

[Xu et al. 2020; contrast only](https://arxiv.org/abs/2002.10689)

| Comparison | Scope |
|---|---|
| Assumptions | Specified fan-in, masks, unknown modes, exact rather than estimated behavior. |
| Quantifiers | All relevant inputs under one computation budget. |
| Forward | Unroll dependence; parity needs all essential variables, ambiguous modes need one common rule. |
| Reverse | Balanced XOR construction or mode adjustment when permitted. Not a reverse equivalence with predictive information. |
| Residual | Joint parameterization of elementary observability and resource obstructions. |

## Z · Certification

[Witsenhausen 1976; Necula 1997](https://doi.org/10.1145/263699.263712)

| Comparison | Scope |
|---|---|
| Assumptions | Exact outputs, arbitrary deterministic decoder with a default; induction requires base. |
| Quantifiers | Uniform across admissible worlds for each stage. |
| Forward | Equal messages in one view must agree. Preservation chains require initial validity. |
| Reverse | Proper coloring decodes exactly; implications alone may all be vacuous. No claim about deciding unrestricted programs. |
| Residual | Application to successor verdicts, separate trust premise. |
