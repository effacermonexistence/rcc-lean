# Integrated theorem index · 503 distinct source-level theorems

P = propext · C = Classical.choice · Q = Quot.sound · – = no axiom dependencies. File links point to the archived original, not a rewritten source. Lines are one-based.

The three shared modules are counted once. The 71 added here include helper lemmas and counterexamples. This is not a count of new scientific findings. See [machine-readable inventory](evidence/build/Integrated.json).

## lean · 71

### [lean/BoxControl.lean](lean/BoxControl.lean)

Line | Name | Dependencies
---:|---|---
20 | `Twin.switching` | CQP
40 | `Twin.lockNeeded` | CQP
48 | `Twin.costIff` | CQP
58 | `Twin.minimum` | CQP
64 | `Twin.collapse` | CQP
74 | `Twin.original` | CQP

### [lean/Boxes.lean](lean/Boxes.lean)

Line | Name | Dependencies
---:|---|---
32 | `Twin.exactAt` | CQP
39 | `Twin.zeroCount` | P
40 | `Twin.fullCount` | P
41 | `Twin.overlap` | CQP
47 | `Twin.necessity` | CQP
81 | `Twin.read` | QP
85 | `Twin.sufficesAt` | CQP
98 | `Twin.chooseCut` | CQP
116 | `Twin.toBoxes` | CQP
121 | `Twin.fromBoxes` | CQP
126 | `Twin.coloring` | CQP
132 | `Twin.price` | CQP

### [lean/CommonTag.lean](lean/CommonTag.lean)

Line | Name | Dependencies
---:|---|---
11 | `OneTag.readIff` | CQP
25 | `OneTag.enforceIff` | CQP
39 | `OneTag.unionLaw` | CQP
50 | `OneTag.timed` | CQP
74 | `OneTag.full` | CQP

### [lean/Coupled.lean](lean/Coupled.lean)

Line | Name | Dependencies
---:|---|---
45 | `Coupled.need` | CQP
86 | `Coupled.realize` | CQP
144 | `Coupled.law` | CQP

### [lean/DesignCut.lean](lean/DesignCut.lean)

Line | Name | Dependencies
---:|---|---
57 | `Lifecycle.Plant.info` | CQP
70 | `Lifecycle.Plant.physical` | CQP
84 | `Lifecycle.Plant.certificate` | CQP
125 | `Lifecycle.Plant.jointCut` | CQP

### [lean/Failures.lean](lean/Failures.lean)

Line | Name | Dependencies
---:|---|---
8 | `Audit.causality` | CQP
34 | `Audit.cutsNotEnough` | CQP
49 | `Audit.scopeGap` | CQP
77 | `Audit.search` | CQP
87 | `Audit.threshold` | CQP
98 | `Audit.zeroIsNotEmpty` | QP
110 | `Audit.triple` | CQP

### [lean/Five.lean](lean/Five.lean)

Line | Name | Dependencies
---:|---|---
15 | `Twin.Five.between` | CQP
30 | `Twin.Five.packTwo` | P
33 | `Twin.Five.notTwo` | CQP
56 | `Twin.Five.three` | P
61 | `Twin.Five.exact` | CQP

### [lean/Mutable.lean](lean/Mutable.lean)

Line | Name | Dependencies
---:|---|---
30 | `Mutable.regular` | P
34 | `Mutable.total` | P
38 | `Mutable.necessary` | CQP
93 | `Mutable.sufficient` | CQP
133 | `Mutable.exact` | CQP

### [lean/MutablePrice.lean](lean/MutablePrice.lean)

Line | Name | Dependencies
---:|---|---
20 | `Mutable.robust` | CQP
46 | `Mutable.budget` | CQP
55 | `Mutable.unitPrice` | CQP
65 | `Mutable.lateGap` | CQP
88 | `Mutable.alternating` | CQP
106 | `Mutable.paysOnce` | CQP

### [lean/Realization.lean](lean/Realization.lean)

Line | Name | Dependencies
---:|---|---
17 | `Geometry.point` | CQP
22 | `Geometry.rectangles` | CQP
33 | `Geometry.live` | –
36 | `Geometry.coloring` | CQP

### [lean/ReserveBridge.lean](lean/ReserveBridge.lean)

Line | Name | Dependencies
---:|---|---
20 | `Authority.Plant.transfer` | CQP
59 | `Authority.Plant.assemble` | CQP
100 | `Authority.Plant.reserveIff` | CQP
105 | `Authority.Plant.commonIff` | –

### [lean/Scope.lean](lean/Scope.lean)

Line | Name | Dependencies
---:|---|---
8 | `Coupled.priced` | CQP
18 | `Coupled.four` | CQP
34 | `Coupled.underpriced` | CQP
89 | `Authority.Plant.extendEach` | CQP

### [lean/StrictShare.lean](lean/StrictShare.lean)

Line | Name | Dependencies
---:|---|---
10 | `SplitExample.separately` | CQP
26 | `SplitExample.different` | QP
36 | `SplitExample.exact` | CQP
59 | `SplitExample.rigBridge` | CQP

### [lean/Trade.lean](lean/Trade.lean)

Line | Name | Dependencies
---:|---|---
6 | `SplitExample.trade` | CQP
42 | `SplitExample.cheapest` | CQP

## Joint-Control/new · 26

### [original/Joint-Control/Example.lean](original/Joint-Control/Example.lean)

Line | Name | Dependencies
---:|---|---
31 | `TestRig.api` | P
37 | `TestRig.good` | CQP
74 | `TestRig.operational` | CQP
109 | `TestRig.pairCheck` | P
111 | `TestRig.tripleCheck` | –
113 | `TestRig.costs` | CQP
155 | `TestRig.majority` | QP
166 | `TestRig.sensors` | CQP
175 | `TestRig.exactMinimum` | CQP
192 | `TestRig.noNewEvidence` | CQP
208 | `TestRig.charged` | CQP
228 | `TestRig.nonvacuous` | P

### [original/Joint-Control/Joint.lean](original/Joint-Control/Joint.lean)

Line | Name | Dependencies
---:|---|---
13 | `Joint.recover` | CQP
30 | `Joint.deterministic` | CQP
40 | `Joint.equalRec` | QP
58 | `Joint.splitCost` | CQP
82 | `Joint.wireFull` | CQP
96 | `Joint.executablePath` | CQP

### [original/Joint-Control/Online.lean](original/Joint-Control/Online.lean)

Line | Name | Dependencies
---:|---|---
12 | `Guard.fromLease` | CQP
19 | `Guard.permanent` | CQP
40 | `Guard.System.frontier` | CQP
45 | `Guard.System.fullFrontier` | CQP
56 | `Guard.System.actual` | CQP
77 | `Guard.prune` | –
103 | `Guard.intersection` | C
129 | `Guard.System.composed` | CQP

## Minimum-Trust/new · 30

### [original/Minimum-Trust/Authority.lean](original/Minimum-Trust/Authority.lean)

Line | Name | Dependencies
---:|---|---
35 | `Authority.Plant.halts` | CQP
64 | `Authority.Plant.exactStructure` | CQP

### [original/Minimum-Trust/Boundary.lean](original/Minimum-Trust/Boundary.lean)

Line | Name | Dependencies
---:|---|---
4 | `Relay.fixedIff` | CQP
13 | `Relay.uniform` | CQP
33 | `Relay.everyMember` | P
41 | `Relay.working` | CQP
51 | `Authority.Plant.restartDefeats` | CQP
78 | `Relay.noLatch` | CQP
91 | `Relay.endToEnd` | CQP

### [original/Minimum-Trust/Cuts.lean](original/Minimum-Trust/Cuts.lean)

Line | Name | Dependencies
---:|---|---
13 | `Authority.Plant.gapIff` | –
24 | `Authority.Plant.progress` | –
28 | `Authority.Plant.sharedPath` | CQP
38 | `Authority.Plant.strictDelay` | CQP
45 | `Authority.Plant.cutBeforeDeadline` | CQP
56 | `Authority.Plant.noInformation` | CQP
63 | `Authority.Plant.noPhysical` | CQP

### [original/Minimum-Trust/Relay.lean](original/Minimum-Trust/Relay.lean)

Line | Name | Dependencies
---:|---|---
33 | `Relay.oneTick` | CQP
85 | `Relay.separate` | CQP
118 | `Relay.exactVotes` | QP
137 | `Relay.both` | CQP
160 | `Relay.price` | CQP
170 | `Relay.zero` | CQP

### [original/Minimum-Trust/Trust.lean](original/Minimum-Trust/Trust.lean)

Line | Name | Dependencies
---:|---|---
17 | `Trust.Model.witness` | –
21 | `Trust.Model.hitting` | CQP
35 | `Trust.Model.exact` | CQP
39 | `Trust.Model.noAssumption` | QP
41 | `Trust.Model.positive` | CQP
51 | `Trust.Model.free` | QP
64 | `Trust.Model.essential` | CQP
89 | `Trust.cannotFree` | CQP

## Joint-Control/inherited · 202

### [original/Joint-Control/Block.lean](original/Joint-Control/Block.lean)

Line | Name | Dependencies
---:|---|---
14 | `Challenge.Block.upper` | –
19 | `Challenge.Block.ceiling` | P
23 | `Challenge.Block.lo` | –
25 | `Challenge.Block.contain` | QP
38 | `Challenge.Block.takeBox` | P
40 | `Challenge.Block.ancestor` | QP
44 | `Challenge.Block.locate` | QP
67 | `Challenge.Block.oneCross` | QP
89 | `Challenge.Block.marked` | –
91 | `Challenge.Block.standard` | –
93 | `Challenge.Block.fixed` | CQP
115 | `Challenge.Block.bucket` | CQP
134 | `Challenge.Block.compose` | QP
137 | `Challenge.Block.received` | CQP
142 | `Challenge.Block.detect` | CQP
154 | `Challenge.Block.unique` | QP
166 | `Challenge.Block.timely` | CQP

### [original/Joint-Control/Chunks.lean](original/Joint-Control/Chunks.lean)

Line | Name | Dependencies
---:|---|---
10 | `RCC16.clockSpacing` | CQP
43 | `RCC16.flatRun` | CQP
49 | `RCC16.bitsLength` | –
54 | `RCC16.countAdd` | P
61 | `RCC16.segment` | QP
77 | `RCC16.limits` | CQP
166 | `RCC16.many` | CQP

### [original/Joint-Control/ClockGap.lean](original/Joint-Control/ClockGap.lean)

Line | Name | Dependencies
---:|---|---
19 | `RCC15.Clock.step` | P
25 | `RCC15.Clock.drift` | CQP
43 | `RCC15.Clock.distinct` | CQP
59 | `RCC15.Clock.largeBlock` | CQP

### [original/Joint-Control/Conclusions.lean](original/Joint-Control/Conclusions.lean)

Line | Name | Dependencies
---:|---|---
6 | `RCC16.conditional` | CQP
10 | `RCC16.bounded` | CQP
31 | `RCC16.linear` | P

### [original/Joint-Control/Control.lean](original/Joint-Control/Control.lean)

Line | Name | Dependencies
---:|---|---
47 | `Human.Plant.shrink` | –
56 | `Human.Plant.law` | CQP
100 | `Human.Plant.stops` | CQP

### [original/Joint-Control/Credit.lean](original/Joint-Control/Credit.lean)

Line | Name | Dependencies
---:|---|---
8 | `RCC16.dropOne` | QP
18 | `RCC16.reserveDrop` | QP
29 | `RCC16.squeeze` | CQP
48 | `RCC16.energyDown` | CQP
57 | `RCC16.elapsed` | QP
67 | `RCC16.flatCost` | CQP

### [original/Joint-Control/Cuts.lean](original/Joint-Control/Cuts.lean)

Line | Name | Dependencies
---:|---|---
13 | `Challenge.Cuts.pos` | –
14 | `Challenge.Cuts.parts` | QP
21 | `Challenge.Cuts.fit` | P
26 | `Challenge.Cuts.narrow` | CQP
39 | `Challenge.Cuts.spare` | CQP
76 | `Challenge.Cuts.extend` | CQP

### [original/Joint-Control/Deadline.lean](original/Joint-Control/Deadline.lean)

Line | Name | Dependencies
---:|---|---
18 | `RCC14.Deadline.exactBudget` | QP
37 | `RCC14.Deadline.actual` | QP
44 | `RCC14.Deadline.band` | CQP
62 | `RCC14.Deadline.noWaste` | QP
82 | `RCC14.Deadline.positive` | QP
92 | `RCC14.Deadline.potential` | CQP
118 | `RCC14.Deadline.bounded` | CQP
139 | `RCC14.Deadline.block` | CQP
157 | `RCC14.Deadline.obstruction` | CQP
175 | `RCC14.Deadline.anyFixedAdviceFails` | CQP

### [original/Joint-Control/Decode.lean](original/Joint-Control/Decode.lean)

Line | Name | Dependencies
---:|---|---
16 | `Challenge.Decode.enumerate` | QP
37 | `Challenge.Decode.finiteUse` | CQP
48 | `Challenge.Decode.roundTrip` | CQP
67 | `Challenge.Decode.exactReleased` | CQP

### [original/Joint-Control/Design.lean](original/Joint-Control/Design.lean)

Line | Name | Dependencies
---:|---|---
20 | `Design.preserved` | –
25 | `Design.during` | –
30 | `Design.charge` | QP
40 | `Design.ready` | CQP
59 | `Design.shutdown` | CQP
62 | `Design.controlled` | CQP

### [original/Joint-Control/EClasses.lean](original/Joint-Control/EClasses.lean)

Line | Name | Dependencies
---:|---|---
12 | `RCC17.copies` | P
18 | `RCC17.sizeBound` | CQP
24 | `RCC17.packBound` | CQP
30 | `RCC17.coverIff` | CQP
73 | `RCC17.hintIff` | CQP
88 | `RCC17.oneHint` | P
95 | `RCC17.finBound` | QP
109 | `RCC17.lockHint` | CQP

### [original/Joint-Control/ECoherent.lean](original/Joint-Control/ECoherent.lean)

Line | Name | Dependencies
---:|---|---
6 | `RCC17.commonChoice` | CQP
26 | `RCC17.inversePath` | CQP
58 | `RCC17.survive` | CQP
77 | `RCC17.encoder` | CQP

### [original/Joint-Control/EOriginCost.lean](original/Joint-Control/EOriginCost.lean)

Line | Name | Dependencies
---:|---|---
14 | `RCC17.condition` | CQP
62 | `RCC17.finiteLaw` | CQP
85 | `RCC17.infiniteLaw` | CQP
90 | `RCC17.singleCode` | CQP
95 | `RCC17.weightedLaw` | CQP

### [original/Joint-Control/EWire.lean](original/Joint-Control/EWire.lean)

Line | Name | Dependencies
---:|---|---
26 | `RCC17.nextRecord` | QP
41 | `RCC17.distinctRecords` | CQP
113 | `RCC17.wireLower` | CQP

### [original/Joint-Control/Growth.lean](original/Joint-Control/Growth.lean)

Line | Name | Dependencies
---:|---|---
6 | `Team.growth` | CQP
45 | `Team.Game.along` | –
51 | `Team.Game.growthLaw` | CQP
89 | `Team.Game.stall` | –

### [original/Joint-Control/Lease.lean](original/Joint-Control/Lease.lean)

Line | Name | Dependencies
---:|---|---
11 | `Lease.decreases` | QP
25 | `Lease.legal` | QP
28 | `Lease.tight` | QP
35 | `Lease.worst` | QP
40 | `Lease.bound` | QP
45 | `Lease.exactDeadline` | QP
64 | `Lease.hiddenCopy` | –
70 | `Lease.renewal` | P
75 | `Lease.dual` | –

### [original/Joint-Control/Parameters.lean](original/Joint-Control/Parameters.lean)

Line | Name | Dependencies
---:|---|---
22 | `RCC16.entropy` | QP
52 | `RCC16.room` | QP
76 | `RCC16.parameter` | QP

### [original/Joint-Control/Phases.lean](original/Joint-Control/Phases.lean)

Line | Name | Dependencies
---:|---|---
19 | `RCC16.factor` | –
23 | `RCC16.tick` | QP
28 | `RCC16.rangeClk` | CQP
39 | `RCC16.scale` | QP
47 | `RCC16.jumpCap` | QP
52 | `RCC16.jumpOrder` | CQP
64 | `RCC16.areas` | CQP
98 | `RCC16.equalWords` | CQP
114 | `RCC16.catalogue` | CQP

### [original/Joint-Control/Pressure.lean](original/Joint-Control/Pressure.lean)

Line | Name | Dependencies
---:|---|---
24 | `RCC15.Pressure.residue` | QP
42 | `RCC15.Pressure.sameEnd` | QP
78 | `RCC15.Pressure.massAll` | P
88 | `RCC15.Pressure.total` | P
107 | `RCC15.Pressure.subset` | CQP
166 | `RCC15.Pressure.pressure` | CQP

### [original/Joint-Control/ScaleChoice.lean](original/Joint-Control/ScaleChoice.lean)

Line | Name | Dependencies
---:|---|---
28 | `RCC16.lowCharge` | CQP
64 | `RCC16.chunk` | CQP

### [original/Joint-Control/Schedule.lean](original/Joint-Control/Schedule.lean)

Line | Name | Dependencies
---:|---|---
14 | `RCC16.radixPos` | –
15 | `RCC16.least` | CQP
26 | `RCC16.ordinary` | –
36 | `RCC16.live` | QP
48 | `RCC16.bundle` | CQP
60 | `RCC16.stepCost` | CQP
88 | `RCC16.global` | CQP
98 | `RCC16.top` | CQP
108 | `RCC16.maxSize` | CQP

### [original/Joint-Control/Selector.lean](original/Joint-Control/Selector.lean)

Line | Name | Dependencies
---:|---|---
24 | `Challenge.Selector.found` | CQP
41 | `Challenge.Selector.cuts` | CQP
52 | `Challenge.Selector.advance` | CQP
54 | `Challenge.Selector.order` | CQP
64 | `Challenge.Selector.assigned` | CQP
79 | `Challenge.Selector.which` | CQP
91 | `Challenge.Selector.port` | CQP
100 | `Challenge.Selector.fits` | CQP
103 | `Challenge.Selector.bridge` | CQP
106 | `Challenge.Selector.sameA` | QP
110 | `Challenge.Selector.sameBase` | CQP
122 | `Challenge.Selector.digit` | CQP
139 | `Challenge.Selector.localBase` | CQP
148 | `Challenge.Selector.segment` | CQP
166 | `Challenge.Selector.chain` | CQP
178 | `Challenge.Selector.exactK` | CQP
190 | `Challenge.Selector.localPort` | CQP
196 | `Challenge.Selector.modulus` | CQP
206 | `Challenge.Selector.fromReleased` | CQP
211 | `Challenge.Selector.selector` | CQP

### [original/Joint-Control/Stop.lean](original/Joint-Control/Stop.lean)

Line | Name | Dependencies
---:|---|---
11 | `Human.append` | –
24 | `Human.largest` | CQP
37 | `Human.suffixMax` | CQP
51 | `Human.exactBudget` | CQP
80 | `Human.byDeadline` | CQP

### [original/Joint-Control/Team.lean](original/Joint-Control/Team.lean)

Line | Name | Dependencies
---:|---|---
23 | `Team.accOfNoChain` | CQP
41 | `Team.prefixing` | CQP
59 | `Team.noQuiet` | CQP
67 | `Team.recurrent` | CQP
106 | `Team.Game.extract` | CQP
112 | `Team.Game.localize` | CQP
124 | `Team.Game.implement` | CQP
147 | `Team.Game.exactLaw` | CQP

### [original/Joint-Control/Threshold.lean](original/Joint-Control/Threshold.lean)

Line | Name | Dependencies
---:|---|---
13 | `RCC16.purchase` | CQP
38 | `RCC16.advance` | CQP
66 | `RCC16.initial` | CQP
97 | `RCC16.shift` | QP
102 | `RCC16.threshold` | CQP

### [original/Joint-Control/TreeSlots.lean](original/Joint-Control/TreeSlots.lean)

Line | Name | Dependencies
---:|---|---
77 | `RCC15.Tree.spaceIff` | CQP
85 | `RCC15.Tree.monotone` | P
106 | `RCC15.Tree.exactCost` | CQP

### [original/Joint-Control/VClock.lean](original/Joint-Control/VClock.lean)

Line | Name | Dependencies
---:|---|---
13 | `RCC18.Time.regularIff` | QP
37 | `RCC18.Time.compare` | QP
48 | `RCC18.Time.transfer` | CQP
55 | `RCC18.Time.demand` | CQP
62 | `RCC18.Time.prefixDominance` | QP
81 | `RCC18.Time.advanceLetters` | CQP
90 | `RCC18.Time.widthStep` | QP
94 | `RCC18.Time.count` | QP
110 | `RCC18.Time.ceiling` | CQP
120 | `RCC18.Time.irregular` | QP

### [original/Joint-Control/VMargin.lean](original/Joint-Control/VMargin.lean)

Line | Name | Dependencies
---:|---|---
16 | `RCC18.Margin.concatenate` | QP
24 | `RCC18.Margin.cancelOdd` | QP
39 | `RCC18.Margin.odd` | QP
50 | `RCC18.Margin.spread` | CQP
58 | `RCC18.Margin.positive` | QP
62 | `RCC18.Margin.one` | QP
82 | `RCC18.Margin.stepBlock` | QP
102 | `RCC18.Margin.payment` | CQP
122 | `RCC18.Margin.repeated` | CQP
143 | `RCC18.Margin.forcesMargin` | CQP

### [original/Joint-Control/VPulse.lean](original/Joint-Control/VPulse.lean)

Line | Name | Dependencies
---:|---|---
19 | `RCC18.Raw.radixPos` | –
20 | `RCC18.Raw.least` | CQP
34 | `RCC18.Raw.live` | QP
58 | `RCC18.Raw.nextRecord` | QP
73 | `RCC18.Raw.distinctRecords` | CQP
145 | `RCC18.Raw.wireLower` | CQP
156 | `RCC18.Raw.survive` | CQP
175 | `RCC18.Raw.encoder` | CQP
238 | `RCC18.Raw.condition` | CQP
286 | `RCC18.Raw.finiteLaw` | CQP
309 | `RCC18.Raw.infiniteLaw` | CQP
314 | `RCC18.Raw.singleCode` | CQP
319 | `RCC18.Raw.packetCost` | CQP

## prior · 174

### [prior/Causal.lean](prior/Causal.lean)

Line | Name | Dependencies
---:|---|---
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

### [prior/Causality.lean](prior/Causality.lean)

Line | Name | Dependencies
---:|---|---
25 | `Challenge.Clock.current` | CQP
52 | `Challenge.Clock.strict` | QP
62 | `Challenge.Clock.lagTwo` | QP
73 | `Challenge.Clock.mono` | QP
76 | `Challenge.Clock.allFit` | CQP
89 | `Challenge.Clock.placementFails` | CQP
93 | `Challenge.Clock.oldVsNew` | CQP
103 | `Challenge.Clock.scalarSumNotEnough` | CQP
115 | `Challenge.Clock.sameMean` | QP
118 | `Challenge.Clock.fastWorks` | CQP

### [prior/Coalition.lean](prior/Coalition.lean)

Line | Name | Dependencies
---:|---|---
18 | `Team.Coalition.reliable` | P
34 | `Team.Coalition.rotatingOne` | CQP
56 | `Team.Coalition.allCollude` | P

### [prior/Examples.lean](prior/Examples.lean)

Line | Name | Dependencies
---:|---|---
23 | `Team.Examples.incomplete` | –
31 | `Team.Examples.success` | CQP
51 | `Team.Examples.privateOK` | CQP
53 | `Team.Examples.sharingOK` | CQP
56 | `Team.Examples.noSharing` | –
70 | `Team.Examples.pooled` | Q
77 | `Team.Examples.cycling` | QP

### [prior/Fusion.lean](prior/Fusion.lean)

Line | Name | Dependencies
---:|---|---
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

### [prior/Gate.lean](prior/Gate.lean)

Line | Name | Dependencies
---:|---|---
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

### [prior/JointTrust.lean](prior/JointTrust.lean)

Line | Name | Dependencies
---:|---|---
57 | `Trust.Goal.normal` | P
78 | `Trust.Goal.extract` | CQP
96 | `Trust.Goal.implement` | CQP
115 | `Trust.Goal.law` | CQP
118 | `Trust.Goal.stop` | CQP
165 | `Trust.Goal.divergence` | CQP

### [prior/Mixed.lean](prior/Mixed.lean)

Line | Name | Dependencies
---:|---|---
12 | `Mixed.split` | P
16 | `Mixed.cover` | CQP
51 | `Mixed.combined` | CQP
56 | `Mixed.threshold` | CQP

### [prior/Omissions.lean](prior/Omissions.lean)

Line | Name | Dependencies
---:|---|---
53 | `Trust.Omissions.localRule` | QP
82 | `Trust.Omissions.temporal` | CQP
126 | `Trust.Omissions.commonFirst` | P
130 | `Trust.Omissions.tight` | CQP
132 | `Trust.Omissions.allMayMiss` | CQP

### [prior/SeparationCost.lean](prior/SeparationCost.lean)

Line | Name | Dependencies
---:|---|---
24 | `Trust.Channel.factor` | CQP
40 | `Trust.Channel.exact` | CQP
58 | `Trust.Channel.alphabet` | CQP
75 | `Trust.Channel.probes` | CQP
99 | `Trust.Channel.noSignal` | CQP
113 | `Trust.Channel.unvetoable` | CQP

### [prior/Succession.lean](prior/Succession.lean)

Line | Name | Dependencies
---:|---|---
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

### [prior/VBlock.lean](prior/VBlock.lean)

Line | Name | Dependencies
---:|---|---
15 | `RCC18.Block.rangeRank` | QP
25 | `RCC18.Block.rankStep` | P
35 | `RCC18.Block.rankLocal` | QP
52 | `RCC18.Block.push` | CQP
66 | `RCC18.Block.correct` | CQP
90 | `RCC18.Block.nearby` | QP
107 | `RCC18.Block.readState` | CQP
125 | `RCC18.Block.stateIff` | CQP
134 | `RCC18.Block.previewIff` | CQP

### [prior/VBoundary.lean](prior/VBoundary.lean)

Line | Name | Dependencies
---:|---|---
8 | `RCC18.Boundary.start` | P
10 | `RCC18.Boundary.increasing` | QP
18 | `RCC18.Boundary.square` | QP
23 | `RCC18.Boundary.telescope` | QP
45 | `RCC18.Boundary.one` | CQP
64 | `RCC18.Boundary.slow` | QP
86 | `RCC18.Boundary.witness` | CQP
97 | `RCC18.Boundary.completion` | QP
113 | `RCC18.Boundary.costZero` | QP
139 | `RCC18.Boundary.sameRate` | QP
159 | `RCC18.Boundary.exact` | CQP

### [prior/VCausal.lean](prior/VCausal.lean)

Line | Name | Dependencies
---:|---|---
12 | `RCC18.Causal.noPreview` | CQP
33 | `RCC18.Causal.strict` | CQP
57 | `RCC18.Causal.near` | CQP

### [prior/VEnd.lean](prior/VEnd.lean)

Line | Name | Dependencies
---:|---|---
12 | `RCC18.EndToEnd.separate` | CQP
23 | `RCC18.EndToEnd.frontier` | CQP
38 | `RCC18.EndToEnd.uniformGrowth` | QP
46 | `RCC18.EndToEnd.noUniform` | QP
58 | `RCC18.EndToEnd.profileGap` | CQP

### [prior/VInterface.lean](prior/VInterface.lean)

Line | Name | Dependencies
---:|---|---
18 | `RCC18.Interface.minimum` | CQP
29 | `RCC18.Interface.interfaceFlow` | CQP
89 | `RCC18.Interface.memory` | CQP
100 | `RCC18.Interface.tri` | QP
104 | `RCC18.Interface.small` | QP
109 | `RCC18.Interface.past` | QP
123 | `RCC18.Interface.lookahead` | CQP

### [prior/VLatency.lean](prior/VLatency.lean)

Line | Name | Dependencies
---:|---|---
17 | `RCC18.Latency.sameSlot` | QP
29 | `RCC18.Latency.occupancy` | CQP
53 | `RCC18.Latency.prefixBound` | CQP
66 | `RCC18.Latency.laneCut` | CQP
74 | `RCC18.Latency.schedule` | CQP
88 | `RCC18.Latency.joint` | CQP
106 | `RCC18.Latency.provision` | CQP
127 | `RCC18.Latency.startJoint` | CQP
145 | `RCC18.Latency.instant` | CQP
152 | `RCC18.Latency.areaInsufficient` | CQP

### [prior/VResource.lean](prior/VResource.lean)

Line | Name | Dependencies
---:|---|---
11 | `RCC18.Resource.monotoneRate` | –
18 | `RCC18.Resource.boundedDeficit` | QP
27 | `RCC18.Resource.cut` | QP
54 | `RCC18.Resource.divMono` | QP
60 | `RCC18.Resource.beatClock` | QP
66 | `RCC18.Resource.beatRate` | QP
77 | `RCC18.Resource.beatFits` | QP
91 | `RCC18.Resource.target` | QP
100 | `RCC18.Resource.minimum` | CQP
111 | `RCC18.Resource.inverse` | CQP
117 | `RCC18.Resource.maximum` | QP
127 | `RCC18.Resource.noCharge` | QP
141 | `RCC18.Resource.searchSpec` | QP
162 | `RCC18.Resource.allHorizons` | QP
174 | `RCC18.Resource.profile` | QP
189 | `RCC18.Resource.coupled` | CQP

### [prior/VSystem.lean](prior/VSystem.lean)

Line | Name | Dependencies
---:|---|---
15 | `RCC18.System.step` | QP
19 | `RCC18.System.valid` | CQP
34 | `RCC18.System.dominates` | CQP
48 | `RCC18.System.fillRate` | CQP
78 | `RCC18.System.noBurst` | QP
92 | `RCC18.System.attainable` | CQP
110 | `RCC18.System.envelopeRate` | QP
125 | `RCC18.System.optimum` | CQP

### [prior/VWindow.lean](prior/VWindow.lean)

Line | Name | Dependencies
---:|---|---
11 | `RCC18.Window.tree` | QP
17 | `RCC18.Window.count` | CQP
39 | `RCC18.Window.link` | P
41 | `RCC18.Window.index` | CQP
57 | `RCC18.Window.next` | CQP
80 | `RCC18.Window.packetMargin` | CQP

