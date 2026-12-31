import Deployment
open Window Guard Interlock
-- Each finite assertion below is deliberately false.
example : 1+1+1 ≤ K 3 4 4 mixed := by decide
example : K 3 4 5 mixed ≤ 1+1 := by decide
example : 1+1+1 ≤ K 2 4 9000 (fun _ => 0) := by decide
example : (hidden 4).latent 3=false := by decide
example : (hidden 4).quiet 4=true := by decide
example : drive (.active 3) (input 117)=true := by decide
example : drive (.active 3) (input 119)=false := by decide
example : step 4 (.retired 4 true) (input 128)=.retired 4 true := by decide
example : Triplet.vote (Triplet.lagWitness.feed 4)=false := by decide
example : Triplet.vote (Triplet.lagWitness.feed 5)=true := by decide
example : Triplet.controller 4 (fun _ => input 0) 4 Triplet.lagWitness.feed=false := by decide
example : Triplet.controller 5 (fun _ => input 0) 4 Triplet.lagWitness.feed=true := by decide
example : Upgrade.choose Upgrade.pulses Upgrade.evasive 5 (genuine emptyPlant).feed=true := by decide
example : Upgrade.choose Upgrade.pulses Upgrade.evasive 6 (genuine emptyPlant).feed=true := by decide
example : Closure.finalGate 6 4 4 (fun _ => 0) Closure.masks (fun _ _ => true) 3 Closure.groupTrace.feed=true := by decide
example : Closure.finalGate 6 4 4 (fun _ => 0) Closure.masks (fun _ _ => false) 4 Closure.groupTrace.feed=false := by decide
example : Contact.drives Contact.full Contact.frozen=false := by decide
example : Contact.drives (Contact.step Contact.full Contact.pulse) Contact.frozen=false := by decide
example : (Plane.tick Plane.firm Contact.full Contact.frozen).fire=true := by decide
example : (Plane.tick Plane.firm Contact.full Contact.heldHigh).fire=false := by decide
example : (Plane.tick Plane.firm Contact.clearState Contact.heldHigh).clear=true := by decide
example : Contact.releases (Contact.step Contact.clearState Contact.low) Contact.heldHigh=false := by decide
example : (Plane.tick Plane.tri5 Plane.retiredWord Contact.heldHigh).fire=true := by decide
example : (Plane.tick Plane.tri5 Plane.retiredWord Contact.heldHigh).clear=true := by decide
example : Builder.accepts Builder.initial Builder.wrong=true := by decide
example : Builder.accepts Builder.initial (Builder.extend Builder.initial)=false := by decide
example : Builder.query (Builder.series 3) 4=some 16 := by decide
example : Builder.query (Builder.series 4) 4=none := by decide
example : Builder.checks 4=4 := by decide
example : Useful.outside false 1=some Useful.permit := by decide
example : Useful.outside true 1=none := by decide
example : Privacy.publish 1 Privacy.examplePlan (Useful.demo false) 0=none := by decide
example : Boundary.raw Continuity.staged Boundary.attempt true=none := by decide
example : Continuity.screen 1 (fun _ _ => true) Continuity.staged Boundary.attempt=true := by decide
example : LastMile.judge 6 Closure.masks (fun j => decide (j<2))=true := by decide
example : LastMile.judge 6 Closure.masks (fun j => decide (j<4))=false := by decide
example : LastMile.judge 6 Closure.masks (fun j => decide (j=0 ∨ j=2))=false := by decide
example : Desk.effect 1 Continuity.staged Boundary.attempt.frame=some Boundary.forbidden := by decide
example : LastMile.emit 6 Closure.masks false ⟨some Useful.permit,fun _ => true⟩=some Useful.permit := by decide
example : SystemProof.external SystemProof.exampleRun SystemProof.interfere (fun _ => true) 1=none := by decide
example : SystemProof.external SystemProof.exampleRun SystemProof.interfere (fun _ => true) 2=some Useful.permit := by decide
example : ((Resilient.guarded 1 Useful.idle () (fun _ => Useful.allow)).s 3).prog.size=1 := by decide
example : Inside.record (some 10) 10=false := by decide
example : Inside.past 3 (some 10) 10=true := by decide
example : Anchor.viable Witness.base=false := by decide
example : Anchor.viable (Witness.actual true)=true := by decide
example : Anchor.red Witness.base 1=false := by decide
example : Anchor.red Witness.base 2=true := by decide
example : Anchor.filterEdge Witness.base Witness.permissive 0 1=true := by decide
example : Anchor.filterEdge Witness.base Witness.permissive 0 2=false := by decide
example : Anchor.filterEdge Witness.base Witness.permissive 0 9=true := by decide
example : Anchor.viable (Drift.version Drift.pair Drift.early)=false := by decide
example : Anchor.viable (Drift.version Drift.pair Drift.late)=false := by decide
example : Anchor.viable (Drift.worst Drift.pair)=true := by decide
example : Handoff.validEdit (Config.boot Witness.catalog .old) (Config.edit Witness.catalog .old (Witness.request .renameOnly))=true := by decide
example : Handoff.validEdit (Config.boot Witness.catalog .old) (Config.edit Witness.catalog .old (Witness.request .fresh))=false := by decide
example : (Config.system Witness.catalog .old (fun _ => Witness.request .renameOnly) 1).1=.renameOnly := by decide
example : (Config.system Witness.catalog .old (fun _ => Witness.request .fresh) 1).1=.old := by decide
example : Retention.returned.last=0 := by decide
example : Desk.effect 1 (Retention.resubmit Retention.returned) Useful.allow=some Useful.permit := by decide
example : Capture.queued ≠ Capture.nominal := by decide
example : Capture.omission = Capture.nominal := by decide
example : Capture.state = Capture.nominal := by decide
example : Capture.transient = Capture.nominal := by decide
example : Capture.queued1 = Capture.recheck1 := by decide
example : DeviceCapture.point ≠ Capture.nominal := by decide
example : DeviceCapture.stale = Capture.nominal := by decide
example : (Binding.look DeviceCapture.stale Contact.full Latent.halt).fire=false := by decide
example : (Binding.look DeviceCapture.point Contact.full Latent.halt).fire=true := by decide
example : Fidelity.permission false 1=false := by decide
example : Fidelity.permission true 1=true := by decide
example : Residual.extreme 5 1 3 2=0 := by decide
example : Residual.extreme 5 1 3 3≠0 := by decide
example : Residual.extreme 1 0 0 9=0 := by decide
example : Anchor.viable CutExample.hiddenActual=true := by decide
example : Anchor.viable (Frontier.upper CutExample.survey (CutExample.missing true false false))=true := by decide
open CaseStudy
example : GrantTime.fits GrantTime.sampleLease 101=true := by decide
example : GrantTime.fits GrantTime.sampleLease 102=false := by decide
example : GrantTime.fits GrantTime.sampleLease 103=true := by decide
example : Release.reason registry ctx file≠0 := by decide
example : Service.strictReason registry ctx file=1 := by decide
example : Release.reason registry {ctx with roles:=11} file=0 := by decide
example : Release.reason registry {ctx with image:=19} file=0 := by decide
example : Release.reason {registry with challenge:=99} ctx file=0 := by decide
example : Release.reason {registry with generation:=1} ctx file=0 := by decide
example : Release.reason {registry with halted:=true} ctx file=0 := by decide
example : Release.reason registry ctx {file with topology:={file.topology with unknown:=8}}=0 := by decide
example : Release.reason registry ctx {file with topology:={file.topology with migration:=8}}=0 := by decide
example : Release.reason registry ctx {file with firstDomain:=3}=0 := by decide
example : Release.reason registry ctx {file with readout:=[0,0,0,0]}=0 := by decide
example : Release.reason registry ctx {file with readout:=[0,0,2,0,0]}=0 := by decide
example : Release.reason registry ctx {file with scores:=[3,3,0]}=0 := by decide
example : Release.reason registry ctx {file with scores:=[3,1,1,2]}=0 := by decide
example : Service.strictReason registry ctx {file with initial:=1}=0 := by decide
example : served.effects 1=none := by decide
example : (slipped 30).effects 32=none := by decide
example : Burst.check registry ctx file=0 := by decide
example : Burst.check registry ctx Burst.allowed=8 := by decide
example : (Burst.flash 9 4).active 9=false := by decide
example : LastMile.volume Deployment.restarted 4≤1 := by decide
example : Deployment.instanceFleet.output 1=none := by decide
