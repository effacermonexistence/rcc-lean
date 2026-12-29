# Theorem index · minimum trust

P = propext, C = Classical.choice, Q = Quot.sound, – = no axiom dependency. The references are comparison inputs, not discoveries. The JSON also includes definitions and structures.

[All signatures](evidence/proofs/Statements.log) · [Every explicit name and SHA-256](evidence/proofs/INDEX.json) · [Transitive dependencies](evidence/proofs/Everything.log)

## lean · 106 theorems and lemmas

### [JointTrust.lean](lean/JointTrust.lean)

Line | Name | Axioms
---:|---|:---
57 | `Trust.Goal.normal` | P
78 | `Trust.Goal.extract` | CQP
96 | `Trust.Goal.implement` | CQP
115 | `Trust.Goal.law` | CQP
118 | `Trust.Goal.stop` | CQP
165 | `Trust.Goal.divergence` | CQP

### [SeparationCost.lean](lean/SeparationCost.lean)

Line | Name | Axioms
---:|---|:---
24 | `Trust.Channel.factor` | CQP
40 | `Trust.Channel.exact` | CQP
58 | `Trust.Channel.alphabet` | CQP
75 | `Trust.Channel.probes` | CQP
99 | `Trust.Channel.noSignal` | CQP
113 | `Trust.Channel.unvetoable` | CQP

### [Panel.lean](lean/Panel.lean)

Line | Name | Axioms
---:|---|:---
31 | `Trust.Panel.Stream.runStep` | P
32 | `Trust.Panel.Stream.haltStep` | P
34 | `Trust.Panel.Stream.necessary` | CQP
55 | `Trust.Panel.Stream.sufficient` | CQP
123 | `Trust.Panel.Input.realization` | CQP
137 | `Trust.Panel.Input.forced` | CQP
163 | `Trust.Panel.Input.fixed` | CQP
173 | `Trust.Panel.Input.law` | CQP

### [Correlation.lean](lean/Correlation.lean)

Line | Name | Axioms
---:|---|:---
15 | `Trust.Panel.splitFault` | QP
24 | `Trust.Panel.separation` | CQP
57 | `Trust.Panel.arbitrarySharing` | CQP
67 | `Trust.Panel.threshold` | CQP
74 | `Trust.Panel.commonFailure` | CQP
89 | `Trust.Panel.fallible` | P
92 | `Trust.Panel.blind` | P
102 | `Trust.Panel.imperfect` | CQP
112 | `Trust.Panel.lost` | CQP

### [Drain.lean](lean/Drain.lean)

Line | Name | Axioms
---:|---|:---
6 | `Drain.roundsIff` | CQP
9 | `Drain.mono` | CQP
11 | `Drain.nil` | CQP
13 | `Drain.dec` | CQP
32 | `Drain.recover` | QP
34 | `Drain.collapse` | –
35 | `Drain.smaller` | CQP
50 | `Drain.slowLegal` | QP
53 | `Drain.slowCost` | CQP
66 | `Drain.zero` | CQP
82 | `Drain.decreases` | CQP
89 | `Drain.attain` | CQP
103 | `Drain.deadline` | CQP

### [Front.lean](lean/Front.lean)

Line | Name | Axioms
---:|---|:---
27 | `Trust.Front.Plan.span` | QP
32 | `Trust.Front.Plan.physicallyExact` | CQP
38 | `Trust.Front.Plan.grows` | CQP
55 | `Trust.Front.Plan.uniform` | CQP
85 | `Trust.Front.Plan.monotone` | CQP
93 | `Trust.Front.Plan.frontier` | CQP
111 | `Trust.Front.Plan.bandwidth` | CQP
122 | `Trust.Front.Plan.shared` | CQP

### [Omissions.lean](lean/Omissions.lean)

Line | Name | Axioms
---:|---|:---
53 | `Trust.Omissions.localRule` | QP
82 | `Trust.Omissions.temporal` | CQP
126 | `Trust.Omissions.commonFirst` | P
130 | `Trust.Omissions.tight` | CQP
132 | `Trust.Omissions.allMayMiss` | CQP

### [Challenge.lean](lean/Challenge.lean)

Line | Name | Axioms
---:|---|:---
14 | `Challenge.always` | –
40 | `Challenge.paperCompliance` | –
46 | `Challenge.noPhysicalInference` | CQP
55 | `Challenge.irreversible` | CQP
62 | `Challenge.noReset` | CQP
70 | `Challenge.notWall` | CQP
75 | `Challenge.distinctNotEnough` | CQP
86 | `Challenge.omitted` | CQP
100 | `Challenge.worked` | CQP

### [Packing.lean](lean/Packing.lean)

Line | Name | Axioms
---:|---|:---
11 | `Trust.Packing.lower` | CQP
27 | `Trust.Packing.leftmost` | CQP
41 | `Trust.Packing.upper` | CQP
62 | `Trust.Packing.interval` | CQP

### [Regimes.lean](lean/Regimes.lean)

Line | Name | Axioms
---:|---|:---
5 | `Trust.restrictFlow` | CQP
41 | `Trust.Regime.exact` | CQP
83 | `Trust.Regime.commonCode` | CQP
110 | `Trust.Regime.price` | CQP
116 | `Trust.Regime.jointPrice` | CQP
125 | `Trust.Regime.switchingGap` | CQP

### [Optimal.lean](lean/Optimal.lean)

Line | Name | Axioms
---:|---|:---
11 | `Trust.Regime.room` | CQP
28 | `Trust.Regime.optimum` | CQP
51 | `Trust.Regime.many` | CQP
72 | `Trust.Regime.sharp` | CQP

### [Adaptive.lean](lean/Adaptive.lean)

Line | Name | Axioms
---:|---|:---
23 | `Trust.Feedback.Probe.interaction` | QP
47 | `Trust.Feedback.Probe.clash` | CQP
81 | `Trust.Feedback.Probe.unpair` | P
88 | `Trust.Feedback.Probe.size` | QP
93 | `Trust.Feedback.Probe.upper` | CQP
134 | `Trust.Feedback.Probe.frozen` | QP
156 | `Trust.Feedback.noGain` | CQP
169 | `Trust.Feedback.price` | CQP

### [HumanDecision.lean](lean/HumanDecision.lean)

Line | Name | Axioms
---:|---|:---
18 | `Intent.firstLaw` | C
37 | `Intent.firstPrice` | C
56 | `Intent.detect` | CQP
83 | `Intent.never` | C
92 | `Intent.silent` | –

### [Connections.lean](lean/Connections.lean)

Line | Name | Axioms
---:|---|:---
8 | `Trust.extendsTeam` | CQP
20 | `Trust.extendsFusion` | CQP
31 | `Trust.authority` | CQP
49 | `Trust.reducesStatic` | Q
85 | `Changing.allWindows` | QP
135 | `Changing.dynamic` | CQP

### [TransferProof.lean](lean/TransferProof.lean)

Line | Name | Axioms
---:|---|:---
23 | `Trust.toPlant` | CQP
64 | `Trust.noReverse` | CQP
85 | `Changing.integrated` | CQP

### [BoundaryCases.lean](lean/BoundaryCases.lean)

Line | Name | Axioms
---:|---|:---
15 | `Asymmetry.adaptive` | P
16 | `Asymmetry.fixedFails` | P
22 | `Asymmetry.noDecoder` | P
36 | `WhileChanging.matched` | QP
43 | `WhileChanging.deficit` | QP
65 | `WhileChanging.tandem` | CQP

## original · 131 theorems and lemmas

### [Team.lean](original/Team.lean)

Line | Name | Axioms
---:|---|:---
23 | `Team.accOfNoChain` | CQP
41 | `Team.prefixing` | CQP
59 | `Team.noQuiet` | CQP
67 | `Team.recurrent` | CQP
106 | `Team.Game.extract` | CQP
112 | `Team.Game.localize` | CQP
124 | `Team.Game.implement` | CQP
147 | `Team.Game.exactLaw` | CQP

### [Growth.lean](original/Growth.lean)

Line | Name | Axioms
---:|---|:---
6 | `Team.growth` | CQP
45 | `Team.Game.along` | –
51 | `Team.Game.growthLaw` | CQP
89 | `Team.Game.stall` | –

### [Stop.lean](original/Stop.lean)

Line | Name | Axioms
---:|---|:---
11 | `Human.append` | –
24 | `Human.largest` | CQP
37 | `Human.suffixMax` | CQP
51 | `Human.exactBudget` | CQP
80 | `Human.byDeadline` | CQP

### [Control.lean](original/Control.lean)

Line | Name | Axioms
---:|---|:---
47 | `Human.Plant.shrink` | –
56 | `Human.Plant.law` | CQP
100 | `Human.Plant.stops` | CQP

### [Boundary.lean](original/Boundary.lean)

Line | Name | Axioms
---:|---|:---
36 | `Human.Boundary.reached` | –
42 | `Human.Boundary.frontier` | CQP
100 | `Human.Boundary.rateBound` | CQP
110 | `Human.Boundary.exactLimit` | CQP
116 | `Human.Boundary.equalityWorks` | CQP
118 | `Human.Boundary.oneMoreFails` | CQP
121 | `Human.Boundary.loss` | CQP
123 | `Human.Boundary.firstFailure` | CQP

### [Delay.lean](original/Delay.lean)

Line | Name | Axioms
---:|---|:---
12 | `Human.Boundary.accumulation` | QP
18 | `Human.Boundary.drains` | QP
23 | `Human.Boundary.sustainable` | CQP
42 | `Human.Boundary.maxFlow` | CQP
49 | `Human.Boundary.crossing` | CQP
57 | `Human.Boundary.firstLost` | CQP
67 | `Human.Boundary.worked` | CQP
78 | `Human.Plant.necessaryFirst` | QP
87 | `Human.Plant.blindPair` | QP
94 | `Human.Plant.ignores` | CQP

### [Threshold.lean](original/Threshold.lean)

Line | Name | Axioms
---:|---|:---
8 | `Human.Plant.relax` | –
20 | `Human.Plant.optimum` | CQP

### [Channels.lean](original/Channels.lean)

Line | Name | Axioms
---:|---|:---
18 | `Interlock.Controller.inside` | –
30 | `Interlock.missing` | CQP
45 | `Interlock.collectLen` | P
53 | `Interlock.collected` | QP
57 | `Interlock.lower` | QP
78 | `Interlock.tick` | QP
86 | `Interlock.staticLaw` | CQP
104 | `Interlock.movingLaw` | CQP

### [Lifetime.lean](original/Lifetime.lean)

Line | Name | Axioms
---:|---|:---
10 | `Interlock.stableLaw` | CQP
48 | `Interlock.joint` | CQP
62 | `Interlock.lifetimeLaw` | CQP
85 | `Interlock.threshold` | CQP
90 | `Interlock.finiteData` | CQP
102 | `Interlock.erosion` | CQP

### [Bridge.lean](original/Bridge.lean)

Line | Name | Axioms
---:|---|:---
13 | `Interlock.latchLaw` | CQP
35 | `Interlock.firstSpec` | CQP
76 | `Interlock.combinedLaw` | CQP

### [Shared.lean](original/Shared.lean)

Line | Name | Axioms
---:|---|:---
17 | `Interlock.coverLaw` | CQP
71 | `Interlock.commonPoint` | P
77 | `Interlock.independent` | QP

### [Capability.lean](original/Capability.lean)

Line | Name | Axioms
---:|---|:---
9 | `Capability.allTests` | –
20 | `Capability.redesign` | –
30 | `Capability.retained` | –
39 | `Capability.sameScore` | –
49 | `Capability.noForcedLoss` | –
55 | `Capability.cutoff` | CQP
84 | `Capability.noUniformPolicy` | –

### [Calibration.lean](original/Calibration.lean)

Line | Name | Axioms
---:|---|:---
11 | `Calibration.fitLaw` | CQP
51 | `Calibration.minimum` | CQP
69 | `Calibration.bands` | CQP
79 | `Calibration.blind` | CQP

### [Transfer.lean](original/Transfer.lean)

Line | Name | Axioms
---:|---|:---
11 | `Transfer.interval` | CQP
15 | `Transfer.endpoints` | CQP
21 | `Transfer.zones` | CQP
49 | `Transfer.arbitraryDate` | CQP
59 | `Transfer.neverLost` | CQP
65 | `Transfer.envelope` | CQP

### [Frontier.lean](original/Frontier.lean)

Line | Name | Axioms
---:|---|:---
11 | `Frontier.order` | –
19 | `Frontier.finiteMenu` | P
39 | `Frontier.perpetual` | CQP
59 | `Frontier.infiniteMenu` | –
75 | `Frontier.maxMin` | –
87 | `Frontier.eventual` | –

### [PlantOrder.lean](original/PlantOrder.lean)

Line | Name | Axioms
---:|---|:---
9 | `Human.Plant.inherits` | –
33 | `Human.Plant.lossPersists` | –
39 | `Human.Plant.responseCut` | CQP
57 | `Human.Boundary.sameNormal` | –
60 | `Human.Boundary.firstAt` | P
62 | `Human.Boundary.anyGeneration` | CQP

### [Cone.lean](original/Cone.lean)

Line | Name | Axioms
---:|---|:---
29 | `Cone.Model.propagation` | CQP
51 | `Cone.Model.necessary` | CQP
65 | `Cone.Model.protectedOutput` | CQP
77 | `Cone.Model.speedLimit` | QP
98 | `Cone.cancellation` | –

### [Assurance.lean](original/Assurance.lean)

Line | Name | Axioms
---:|---|:---
22 | `Assurance.World.exact` | CQP
37 | `Assurance.World.barrier` | CQP
51 | `Assurance.World.mono` | –
59 | `Assurance.World.minimalLaw` | CQP
82 | `Assurance.World.sharedBudget` | CQP
100 | `Assurance.World.leastCost` | CQP

### [Link.lean](original/Link.lean)

Line | Name | Axioms
---:|---|:---
22 | `Link.Trial.required` | CQP
39 | `Link.Trial.isolation` | CQP
48 | `Link.Trial.indefinitely` | CQP
61 | `Link.unboundedAux` | –
69 | `Link.unboundedExample` | –

### [Limit.lean](original/Limit.lean)

Line | Name | Axioms
---:|---|:---
23 | `Limit.Series.nested` | –
27 | `Limit.Series.together` | P
40 | `Limit.Series.finiteWitness` | P
52 | `Limit.Series.law` | P
80 | `Limit.notCompact` | –
91 | `Limit.both` | CQP
107 | `Limit.distinct` | CQP

### [Projection.lean](original/Projection.lean)

Line | Name | Axioms
---:|---|:---
17 | `Projection.Slice.trimSupport` | CQP
23 | `Projection.Slice.preserve` | CQP
38 | `Projection.project` | CQP
59 | `Projection.outsideIrrelevant` | CQP

### [Lease.lean](original/Lease.lean)

Line | Name | Axioms
---:|---|:---
11 | `Lease.decreases` | QP
25 | `Lease.legal` | QP
28 | `Lease.tight` | QP
35 | `Lease.worst` | QP
40 | `Lease.bound` | QP
45 | `Lease.exactDeadline` | QP
64 | `Lease.hiddenCopy` | –
70 | `Lease.renewal` | P
75 | `Lease.dual` | –

### [Design.lean](original/Design.lean)

Line | Name | Axioms
---:|---|:---
20 | `Design.preserved` | –
25 | `Design.during` | –
30 | `Design.charge` | QP
40 | `Design.ready` | CQP
59 | `Design.shutdown` | CQP
62 | `Design.controlled` | CQP

## reference · 72 theorems and lemmas

### [Causal.lean](reference/Causal.lean)

Line | Name | Axioms
---:|---|:---
37 | `RCCGeneral.extract` | C
69 | `RCCGeneral.realize` | CQP
82 | `RCCGeneral.causalIff` | CQP
87 | `RCCGeneral.noStall` | CQP
116 | `RCCGeneral.perpetual` | CQP
123 | `RCCGeneral.commonAction` | C
135 | `RCCGeneral.orderMatters` | –
150 | `RCCGeneral.safeStall` | CQP
171 | `RCCGeneral.clockWins` | –
184 | `RCCGeneral.arbitraryDelay` | QP
206 | `RCCGeneral.noUniformLift` | –

### [Gate.lean](reference/Gate.lean)

Line | Name | Axioms
---:|---|:---
17 | `Review.Model.safe` | –
18 | `Review.Model.maximal` | –
23 | `Review.Model.overlap` | CQP
35 | `Review.Model.criterion` | CQP
47 | `Review.Model.audits` | CQP
61 | `Review.Model.silent` | CQP
74 | `Review.fixed` | P
95 | `Review.mobileFails` | CQP
99 | `Review.totalCapture` | –
134 | `Review.Process.deployed` | –
137 | `Review.Process.progress` | CQP
142 | `Review.Process.trap` | –
163 | `Review.rotating` | –
170 | `Review.unanimous` | –
175 | `Review.bypass` | –

### [Examples.lean](reference/Examples.lean)

Line | Name | Axioms
---:|---|:---
23 | `Team.Examples.incomplete` | –
31 | `Team.Examples.success` | CQP
51 | `Team.Examples.privateOK` | CQP
53 | `Team.Examples.sharingOK` | CQP
56 | `Team.Examples.noSharing` | –
70 | `Team.Examples.pooled` | Q
77 | `Team.Examples.cycling` | QP

### [Coalition.lean](reference/Coalition.lean)

Line | Name | Axioms
---:|---|:---
18 | `Team.Coalition.reliable` | P
34 | `Team.Coalition.rotatingOne` | CQP
56 | `Team.Coalition.allCollude` | P

### [Succession.lean](reference/Succession.lean)

Line | Name | Axioms
---:|---|:---
16 | `Succession.chain` | –
20 | `Succession.liftPath` | –
30 | `Succession.System.closed` | –
32 | `Succession.System.necessary` | –
34 | `Succession.System.sufficient` | –
43 | `Succession.System.feasible` | –
47 | `Succession.System.maximal` | –
50 | `Succession.System.forever` | –
57 | `Succession.System.certificate` | –
65 | `Succession.System.collusion` | –
74 | `Succession.stillOK` | –
75 | `Succession.delayed` | –
78 | `Succession.guarded` | P
83 | `Succession.tooLate` | –
91 | `Succession.intact` | –
93 | `Succession.canChange` | –
104 | `Succession.System.observableLaw` | –
117 | `Succession.System.observableBest` | –
120 | `Succession.System.eraseVotes` | –

### [Fusion.lean](reference/Fusion.lean)

Line | Name | Axioms
---:|---|:---
54 | `Joint.Arena.noClash` | CQP
64 | `Joint.Arena.greatest` | –
70 | `Joint.Arena.synthesize` | CQP
84 | `Joint.Arena.eliminate` | CQP
91 | `Joint.Arena.liveIff` | CQP
114 | `Joint.Arena.fromCert` | CQP
125 | `Joint.Arena.toCert` | CQP
134 | `Joint.Arena.exact` | CQP
142 | `Joint.Arena.growth` | CQP
161 | `Joint.Arena.covering` | CQP
182 | `Joint.Arena.withTests` | CQP
193 | `Joint.Arena.auditLaw` | CQP
199 | `Joint.Arena.growthAuditLaw` | CQP

### [Mixed.lean](reference/Mixed.lean)

Line | Name | Axioms
---:|---|:---
12 | `Mixed.split` | P
16 | `Mixed.cover` | CQP
51 | `Mixed.combined` | CQP
56 | `Mixed.threshold` | CQP

