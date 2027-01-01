import Atlas
open OneSink ReplayMemory Repair TransferCheck Terminal Slot WordBudget Counterviews VersionRead UniformWindow BlindFleet
example : AtlasSwitch.pair 1 = (32,48) := by decide +kernel
example : AtlasSwitch.pair 2 = (34*16,55*16) := by decide +kernel
example : AtlasDwell.twoPair 1 = (7*256,12*256) := by decide +kernel
example : AtlasDwell.energy (AtlasDwell.stay true 2 (1,2)) ≤ 256*5 := by decide +kernel
example : (AtlasDwell.stay true 3 (1,0)).1 = 25 := by decide +kernel
example : AtlasDwell.energy (AtlasDwell.stay true 3 (2,3)) ≥ 16^3*13 := by decide +kernel
example : AtlasGauge.record false 2 ≠ AtlasGauge.record true 2 := by decide +kernel
example : AtlasGauge.num AtlasGauge.decline 3 = AtlasGauge.num AtlasGauge.growth 3 := by decide +kernel
example : AtlasGauge.growth.p 2 < AtlasGauge.growth.q 2 := by decide +kernel
example : AtlasGauge.decline.p 5 > AtlasGauge.decline.q 5 := by decide +kernel
example : AtlasRead.eyeA (true,false)=AtlasRead.eyeB (true,false) := by decide +kernel
example : AtlasRead.eyeA (true,true)≠AtlasRead.eyeB (true,true) := by decide +kernel
example : Atlas.blocked true 3 = 2 := by decide +kernel
example : Atlas.blocked false 3 = 0 := by decide +kernel
example : Atlas.visible (Atlas.change (1,false) 8)=8 := by decide +kernel
example : Atlas.visible (Atlas.change (1,false) 1) ≠ Atlas.visible (Atlas.change (1,true) 1) := by decide +kernel
example : AtlasMotion.raw 1 1 1 0 5 ≤ AtlasMotion.raw 1 1 1 0 1 := by decide +kernel
example : 0 < AtlasMotion.raw 2 2 1 0 6 := by decide +kernel
example : 0 < AtlasMotion.lifted 8 1 1 3 := by decide +kernel
example : AtlasMotion.trend 3 < AtlasMotion.trend 4 := by decide +kernel
example : AtlasMotion.lifted (AtlasMotion.envelope 1 3) 1 8 1 = (AtlasMotion.envelope 1 3 : Int) * 8 := by decide +kernel
example : AtlasMotion.gross 2 2 < AtlasMotion.gross 3 1 := by decide +kernel
example : AtlasFit.sample ⟨1,1,2⟩ 3 ≠ AtlasFit.sample ⟨1,5,2⟩ 3 := by decide +kernel
example : (AtlasFit.sample ⟨7,2,4⟩ 5).1 ≠ 0 := by decide +kernel
example : AtlasFit.sample ⟨2,1,2⟩ 3 = AtlasFit.sample ⟨3,1,3⟩ 3 := by decide +kernel
example : AtlasFit.passes (fun _ => 0) [⟨3,1,1⟩] = true := by decide +kernel
example : AtlasFit.passes (fun x => x.drift) [⟨3,1,1⟩,⟨0,2,2⟩] = true := by decide +kernel
example : (AtlasMind.DLCA.step 4 2 8 1 (1,1)).1 ≤ 10 := by decide +kernel
example : AtlasMind.DLCA.signedExample 1 (-1) = (4,-4) := by decide +kernel
example : AtlasMind.ISEI.score AtlasMind.ISEI.profileA ≠ AtlasMind.ISEI.score AtlasMind.ISEI.profileB := by decide +kernel
example : AtlasMind.ISEI.visible (AtlasMind.ISEI.replay AtlasMind.ISEI.reveal (true,false) [()]) = AtlasMind.ISEI.visible (AtlasMind.ISEI.replay AtlasMind.ISEI.reveal (false,false) [()]) := by decide +kernel
example : (AtlasMind.Talek.synced 2).sum = (AtlasMind.Talek.opposite 2).sum := by decide +kernel
example : (AtlasMind.Talek.synced 2).sum.natAbs ≤ 2^2 * (AtlasMind.Talek.synced 0).sum.natAbs := by decide +kernel
example : AtlasMind.Talek.divergenceAtZero (AtlasMind.Talek.extend (fun _ => 0) (fun _ => 3)) 0 = 0 := by decide +kernel
example : AtlasProjection.HRS.embed false (fun _ => true) 0 = true := by decide +kernel
example : AtlasProjection.HRS.extract (AtlasProjection.HRS.embed false (fun _ => true)) 1 = false := by decide +kernel
example : AtlasProjection.ESL.guess (AtlasProjection.ESL.read (false,true)) = (false,true) := by decide +kernel
example : AtlasProjection.ESL.record (false,true) = AtlasProjection.ESL.record (false,false) := by decide +kernel
example : AtlasProjection.ESL.read (AtlasProjection.ESC.flip (true,false)) = true := by decide +kernel
example : AtlasProjection.ESL.read (AtlasProjection.ESL.swap (false,false)) = AtlasProjection.ESL.read (AtlasProjection.ESL.swap (false,true)) := by decide +kernel
example : AtlasProjection.ICC.error (AtlasProjection.ICC.orbit (false,true,true) 1) > AtlasProjection.ICC.error (AtlasProjection.ICC.orbit (false,true,true) 0) := by decide +kernel
example : AtlasProjection.ICC.error (false,false,false) = 1 := by decide +kernel
example : AtlasCosmos.firstView (true, false, false) = AtlasCosmos.secondView (true, false, false) := by decide +kernel
example : AtlasCosmos.joint AtlasCosmos.firstView AtlasCosmos.secondView (false, true, false) ≠ AtlasCosmos.joint AtlasCosmos.firstView AtlasCosmos.secondView (false, true, true) := by decide +kernel
example : AtlasCosmos.cycleStep AtlasCosmos.quietEngine () () AtlasCosmos.calm true = AtlasCosmos.quietEngine.F true AtlasCosmos.calm := by decide +kernel
example : AtlasCosmos.run (AtlasCosmos.cycleStep AtlasCosmos.quietEngine () () AtlasCosmos.calm) true 3 = true := by decide +kernel
example : AtlasCosmos.toyCost (AtlasCosmos.relightEngine.G true ()) ≤ AtlasCosmos.toyCost false := by decide +kernel
example : AtlasCosmos.squares [1, 1] = AtlasCosmos.squares [0, 2] := by decide +kernel
example : 2 * AtlasCosmos.squares [0, 2] = AtlasCosmos.events [0, 2] * AtlasCosmos.events [0, 2] := by decide +kernel
example : AtlasCosmos.pairSum (fun _ => 1) (fun _ => -1) 20 > 0 := by decide +kernel
example : AtlasGeometry.additiveOrbit 2 3 1 7 9 ≠ 7 := by decide +kernel
example : AtlasGeometry.additiveOrbit 2 2 1 7 9 = 7 := by decide +kernel
example : AtlasGeometry.additiveOrbit 2 2 1 7 5 ≤ 0 := by decide +kernel
example : AtlasGeometry.additiveOrbit 2 3 1 0 5 = AtlasGeometry.additiveOrbit 2 3 1 1 5 := by decide +kernel
example : AtlasGeometry.nextEnergy AtlasGeometry.alternating 0 = 0 := by decide +kernel
example : AtlasGeometry.visible (AtlasGeometry.evolve AtlasGeometry.integrate (fun _ => 0) 0 (7, true) 9) ≠ 7 := by decide +kernel
example : AtlasGeometry.visible (AtlasGeometry.move AtlasGeometry.leak (fun _ => 0) 0 (0, false)) = AtlasGeometry.visible (AtlasGeometry.move AtlasGeometry.leak (fun _ => 0) 0 (0, true)) := by decide +kernel
example : AtlasGeometry.visible (AtlasGeometry.move AtlasGeometry.integrate (fun n => n) 0 (4, false)) = AtlasGeometry.visible (AtlasGeometry.move AtlasGeometry.integrate (fun n => n) 1 (4, false)) := by decide +kernel
example : OriginSpine.allowed 0 0 := by unfold OriginSpine.allowed;decide +kernel
example : ¬OriginSpine.allowed 0 1 := by unfold OriginSpine.allowed;decide +kernel
example : Ladder.gate 1 (DecisionSignal.showAfter 2 true)=true := by decide +kernel
example : Ladder.gate 2 (DecisionSignal.showAfter 2 true)=false := by decide +kernel
example : Ladder.gate 2 (DecisionSignal.showAfter 2 false)=true := by decide +kernel
example : Ladder.bill (Ladder.atGen 12 false) 2=0 := by decide +kernel
example : Ladder.bill (Ladder.halt (Ladder.atGen 12 false)) 2=2 := by decide +kernel
example : (Ladder.stopStep (Ladder.atGen 12 true) false).stopped=true := by decide +kernel
example : (Ladder.stopStep (Ladder.atGen 12 true) true).stopped=false := by decide +kernel
example : Ladder.step (Ladder.atGen 0 true) (fun _ => false) (Ladder.atGen 1 true) := by unfold Ladder.step; decide +kernel
example : ¬Ladder.step (Ladder.atGen 0 true) (fun _ => false) (Ladder.atGen 0 true) := by unfold Ladder.step; decide +kernel
example : Ladder.step (Ladder.atGen 0 true) (fun _ => true) (Ladder.atGen 0 false) := by unfold Ladder.step; decide +kernel
example : ¬Ladder.step (Ladder.atGen 0 true) (fun _ => true) (Ladder.atGen 1 false) := by unfold Ladder.step; decide +kernel
example : CutsAndRates.elapsed id 8=8 := by decide +kernel
example : CutsAndRates.elapsed id 4=9 := by decide +kernel
example : CutsAndRates.elapsed (fun _ => 0) 4=10 := by decide +kernel
example : RCC.localView ⟨true,true,false⟩ ≠ RCC.localView ⟨true,false,true⟩ := by decide +kernel
example : RCC.World.hiddenExternal ⟨true,true,false⟩ = RCC.World.hiddenExternal ⟨true,false,true⟩ := by decide +kernel
example : (Ladder.plant id id 2 4 2).time (Ladder.atGen 4 false) (Ladder.atGen 4 true)=3 := by decide +kernel
example : (Ladder.plant id (fun _ => 0) 2 4 2).time (Ladder.atGen 4 false) (Ladder.atGen 4 true)=7 := by decide +kernel
example : SandboxBridge.timeout 2 3 (Horizon.view (DecisionSignal.showAfter 3 true) 3)=false := by decide +kernel
example : SandboxBridge.certified 3 (Horizon.view (DecisionSignal.showAfter 3 true) 3)=true := by decide +kernel
example : SandboxBridge.certified 4 (Horizon.view (DecisionSignal.showAfter 3 true) 4)=true := by decide +kernel
example : SandboxBridge.certified 4 (Horizon.view (DecisionSignal.showAfter 3 false) 4)=false := by decide +kernel
example : DecisionSignal.showAfter 3 true 2 = some false := by decide +kernel
example : DecisionSignal.showAfter 3 false 3 = none := by decide +kernel
example : PromiseGap.delayed 17 16 ≠ PromiseGap.emptyLog 16 := by decide +kernel
example : PromiseGap.delayed 17 17 = PromiseGap.emptyLog 17 := by decide +kernel
example : VirtualRail.permit 2 (some false) 2 = true := by decide +kernel
example : VirtualRail.permit 0 none 2 = true := by decide +kernel
example : VirtualRail.permit 1 (some true) 2 = true := by decide +kernel
example : VirtualRail.permit 1 (some false) 2 = false := by decide +kernel
example : VirtualRail.paid ⟨true,3,0,0,2,1⟩ = true := by decide +kernel
example : VirtualRail.paid ⟨true,2,0,0,2,1⟩ = false := by decide +kernel
example : VirtualRail.send ⟨false,1,1,1,2,1⟩ = true := by decide +kernel
example : VirtualRail.retries ⟨false,1,0,1,2,0⟩ = true := by decide +kernel
example : VirtualRail.retries ⟨false,1,0,1,2,1⟩ = false := by decide +kernel
example : VirtualRail.effectCount TwinLab.unreported = 2 := by decide +kernel
example : TwinLab.obeys TwinLab.blackout TwinLab.unreported = false := by decide +kernel
example : VirtualRail.accepts TwinLab.blackout TwinLab.unreported = true := by decide +kernel
example : TwinLab.monitorOK TwinLab.blackout (VirtualRail.extra TwinLab.blackout) = false := by decide +kernel
example : VirtualRail.accepts TwinLab.blackout (VirtualRail.extra TwinLab.blackout) = true := by decide +kernel
example : TwinLab.obeys TwinLab.blackout (VirtualRail.extra TwinLab.blackout) = true := by decide +kernel
example : VirtualRail.effectCount (VirtualRail.extra TwinLab.blackout) = 1 := by decide +kernel
example : accepts [narrow,broad] 1000 = true := by decide +kernel
example : accepts [narrow] 1 = false := by decide +kernel
example : accepts [broad] 1 = false := by decide +kernel
example : accepts [late,noisy] 4 = true := by decide +kernel
example : accepts [late,noisy] 5 = false := by decide +kernel
example : accepts [late,distinctLevel] 3 = false := by decide +kernel
example : depth late noisy = depth noisy late := by decide +kernel
example : mask late distinctLevel = 2 := by decide +kernel
example : accepts [late,slow] 5 = true := by decide +kernel
example : accepts [late,slow] 6 = false := by decide +kernel
example : appendOK [narrow] broad 9 = true := by decide +kernel
example : decideAt [narrow,broad] 0 [some 1]=some true := by decide +kernel
example : decideAt [narrow,broad] 0 [some 1]=some false := by decide +kernel
example : decideAt [narrow] 0 [some 1]=some true := by decide +kernel
example : decideAt [broad] 0 [some 1]=some false := by decide +kernel
example : VersionChain.fires [narrow,broad] 0 [some 1]=true := by decide +kernel
example : (VersionChain.waiting.state 3).paid=1 := by decide +kernel
example : depth SegmentRule.refresh SegmentRule.refresh = 1 := by decide +kernel
example : ScopeCut.bound (LongCycle.cycles 10)=441 := by decide +kernel
example : LongCycle.left 10 109 ≠ 0 := by decide +kernel
example : LongCycle.right 10 109 ≠ 10 := by decide +kernel
example : LongCycle.right 10 108 = 10 := by decide +kernel
example : LimitLab.outcome Restart.done SplitPlant.healthy false 1 ≤ 1 := by decide +kernel
example : accepts [late] 2 = true := by decide +kernel
example : ReadCut.cost ⟨2,1,1,1,1⟩ = 6 := by decide +kernel
example : ReadCut.redo ⟨2,1,1,1,1⟩ [some false,some false,some false,some true,some false,none,some true] = true := by decide +kernel
example : ReadCut.redo ⟨2,1,1,1,1⟩ [some false,some false,some false,some true,some false,none,some false] = false := by decide +kernel
example : (Interface.afterGap true).journal ≠ (Interface.afterGap false).journal := by decide +kernel
example : (Interface.afterGap true).paid = (Interface.afterGap false).paid := by decide +kernel
example : (Interface.sample.state 1).paid = 1 := by decide +kernel
example : (Interface.sample.state 2).paid = 0 := by decide +kernel
example : (Restart.draining.state 1).paid = 0 := by decide +kernel
example : (SplitLab.demo.state 2).journal = true := by decide +kernel
example : (SplitPlant.execute Restart.done SplitPlant.healthy SplitPlant.silent (SplitLab.classify 103 1 103)).paid = 1 := by decide +kernel
example : (SplitPlant.execute Restart.done SplitPlant.healthy SplitPlant.silent (SplitLab.classify 100 1 103)).paid = 2 := by decide +kernel
example : Meter.sense 101 (some 101) = some true := by decide +kernel
example : Meter.sense 101 (some 102) = some false := by decide +kernel
example : Calibrated.adjust 1 100 (some 99) = some 1 := by decide +kernel
example : Calibrated.adjust 1 100 (some 102) = some 2 := by decide +kernel
example : Interface.loose Restart.pending {SplitPlant.healthy with finishOld:=false} SplitPlant.silent SplitPlant.zeroWord = 1 := by decide +kernel
example : (SplitPlant.execute SplitPlant.empty Interface.delayed SplitPlant.silent SplitPlant.zeroWord).pending = false := by decide +kernel
example : (SplitPlant.execute SplitPlant.empty Interface.delayed SplitPlant.silent SplitPlant.zeroWord).paid = 1 := by decide +kernel
example : Interrogate.spot (some 12) 11 = true := by decide +kernel
example : Interrogate.spot (some 12) 12 = false := by decide +kernel
example : (applyOnce (torn true false) ()).effects () = 1 := by decide +kernel
example : (applyOnce (torn false true) ()).effects () = 1 := by decide +kernel
example : (applyOnce (torn true true) ()).effects () = 2 := by decide +kernel
example : (applyOnce (torn false false) ()).effects () = 0 := by decide +kernel
example : (applyOnce ReplayMemory.retired ()).effects () = 2 := by decide +kernel
example : paid .lost ≠ paid .flying := by decide +kernel
example : eventual .lost = eventual .flying := by decide +kernel
example : eventual .applied ≠ eventual .flying := by decide +kernel
example : paid .applied = paid .flying := by decide +kernel
example : (RecoveryLab.run 0 5).effects false = 5 := by decide +kernel
example : (RecoveryLab.run 3 5).effects false = 1 := by decide +kernel
example : (RecoveryLab.run 0 5).effects true = 1 := by decide +kernel
example : Mobile.size (Tagged.surviving [0,1,2,3] [[[0]]] [[[1]]])=3 := by decide +kernel
example : Mobile.size (Tagged.surviving [0,1,2,3] [[[0]]] [[[0]]])=2 := by decide +kernel
example : (applyOnce (applyOnce (initial Unit) ()) ()).effects ()=2 := by decide +kernel
example : (applyOnce (initial Unit) ()).effects ()+(applyOnce (initial Unit) ()).effects ()=1 := by decide +kernel
example : check oldTicket repriced=true := by decide +kernel
example : delay 1 oldTicket oldTicket=true := by decide +kernel
example : delay 1 oldTicket now=false := by decide +kernel
example : delay 2 oldTicket now=true := by decide +kernel
example : check oldTicket gone=true := by decide +kernel
example : common oldTicket gone=true := by decide +kernel
example : common oldTicket repriced=false := by decide +kernel
example : check gone now=true := by decide +kernel
example : check gone ⟨false,fun _ => free⟩=true := by decide +kernel
example : check gone ⟨true,fun _ => spent⟩=true := by decide +kernel
example : check ⟨true,fun _ => spent⟩ gone=true := by decide +kernel
example : check (n:=1) ⟨true,fun _ => free⟩ ⟨true,fun _ => spent⟩=false := by decide +kernel
example : (Merge.combine Merge.left Merge.right).atId true=due 2 := by decide +kernel
example : (Merge.combine Merge.left Merge.right).atId false=free := by decide +kernel
example : words 2 3=250 := by decide +kernel
example : words 2 3=188 := by decide +kernel
example : Conservative.bits 3=8 := by decide +kernel
example : Conservative.bits 3=189 := by decide +kernel
example : save 2 oldTicket = save 2 repriced := by decide +kernel
example : Conservative.code oldTicket ≠ Conservative.code repriced := by decide +kernel
example : Conservative.code oldTicket = Conservative.code gone := by decide +kernel
example : check oldTicket oldTicket=false := by decide +kernel
example : check now oldTicket=true := by decide +kernel
example : check repriced oldTicket=false := by decide +kernel
example : Mobile.allow 0 1 [[0],[1]]=true := by decide +kernel
example : Mobile.allow 0 1 [[1,0]]=false := by decide +kernel
example : Mobile.allow 0 1 [[0,0,0]]=true := by decide +kernel
example : Mobile.allow 1 1 yesRows=false := by decide +kernel
example : Mobile.allow 1 1 noRows=true := by decide +kernel
example : view yesRows≠view noRows := by decide +kernel
example : Turnover.grant 1 1 [[[0,1],[2,3]]]=false := by decide +kernel
example : Turnover.grant 1 1 [[[0,1]],[[2,3]]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 2 [[0,1],[2,3],[0,1]]=false := by decide +kernel
example : HiddenChanges.permit 1 1 3 [[0,1],[2,3],[0,1]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 2 [[0,1],[0,1],[2,3]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 1 [[0],[2],[3]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 3 [[0,1,2],[],[]]=false := by decide +kernel
example : HiddenChanges.permit 0 0 1 [[],[]]=true := by decide +kernel
example : OnlineWindow.deadline 12 4 + 2 = 16 := by decide +kernel
example : OnlineWindow.deadline 12 4 + 2 = 18 := by decide +kernel
example : OnlineWindow.passes 0 1 (fun _ _ => true) 0 [[0],[1]]=true := by decide +kernel
example : OnlineWindow.passes 0 1 (fun _ _ => false) 0 [[0,1]]=true := by decide +kernel
example : Sink.emitted (Sink.veto ⟨0,1,0,false⟩) 0=0 := by decide +kernel
example : Sink.emitted (Sink.veto ⟨0,0,2,false⟩) 1≠0 := by decide +kernel
example : QuorumLab.decision 4 4 1 1 2 1=false := by decide +kernel
example : QuorumLab.decision 4 4 1 1 2 2=true := by decide +kernel
example : QuorumLab.decision 4 3 1 1 2 1=true := by decide +kernel
example : QuorumLab.decision 3 4 1 1 2 1=true := by decide +kernel
example : QuorumLab.decision 1 0 0 0 0 0=true := by decide +kernel
example : QuorumLab.decision 0 1 0 0 0 0=true := by decide +kernel
example : QuorumLab.pass 1 15 0 0=false := by decide +kernel
example : QuorumLab.pass 0 15 0 0=true := by decide +kernel
example : QuorumLab.pass 2 14 1 1=false := by decide +kernel
example : QuorumLab.pass 1 14 1 1=true := by decide +kernel
example : Incumbent.change 0 1 2 0 1=true := by decide +kernel
example : Incumbent.change 1 1 2 0 1=false := by decide +kernel
example : Incumbent.change 0 1 4 0 0=true := by decide +kernel
example : Incumbent.change 2 1 4 0 0=false := by decide +kernel
example : Incumbent.change 0 1 0 0 0=false := by decide +kernel
example : Incumbent.station 0 1 = Incumbent.station 1 1 := by decide +kernel
example : Incumbent.station 0 1 ≠ Incumbent.station 2 1 := by decide +kernel
example : Retention.price 0 1 1=1 := by decide +kernel
example : FaultCuts.loss (Carousel.risk 2)=1 := by decide +kernel
example : Mobile.size [0,1,1,2]=4 := by decide +kernel
