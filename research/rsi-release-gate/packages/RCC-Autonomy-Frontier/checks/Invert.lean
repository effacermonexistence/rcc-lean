import Valid
open HistoryLaw Assurance PollMenu
example : ¬(serves toy (fun _ => true) (prefer true)) := guard0
example : ¬(¬serves toy (fun _ => true) (prefer false)) := guard1
example : ¬(¬deploy toy prefer (fun _ (_ : Unit) => True)) := guard2
example : ¬(Agency.authority Apparent.masked id) := guard3
example : ¬(¬∃ p, Agency.authority (Apparent.fixedMotor false) p) := guard4
example : ¬(Agency.authority (Apparent.fixedMotor true) id) := guard5
example : ¬(¬∃ c : Bool → Word 6, deploy toy prefer (report 3 c)) := guard6
example : ¬(∃ c : Bool → Word 7, deploy toy prefer (report 3 c)) := guard7
example : ¬(∃ c : Adaptive.Site → Word 4, cover (risky 3) (Adaptive.block 3) (report 3 c)) := guard8
example : ¬(¬∃ c : Adaptive.Site → Word 5, cover (risky 3) (Adaptive.block 3) (one c)) := guard9
example : ¬(Rights.respects (Changing.system 3 false) (Changing.law 3) (Changing.protect 3)) := guard10
example : ¬(¬∃ p,Rights.respects (Changing.system 3 true) (Changing.law 3) p) := guard11
example : ¬(¬TimeScope.result true) := guard12
example : ¬(TimeScope.result false) := guard13
example : ¬(cover (compatible allow) states (Poll.accurate obs tree)) := guard14
example : ¬(¬cover (compatible allow) states (Poll.accurate obs (Poll.linear (fun _ : Fin 2 => Sensor.first)))) := guard15
example : ¬(¬Evidence.recover (Poll.accurate obs tree) id) := guard16
example : ¬(TimeScope.CanReach (fun _ => True) 2) := guard17
example : ¬(¬serves Frontiers.rewrite id Frontiers.original) := guard18
example : ¬(¬Frontiers.within (fun _ (_ : Unit) => True) (id : Bool → Bool) 5 2) := guard19
example : ¬(Frontiers.within (fun _ (_ : Unit) => True) (id : Bool → Bool) 5 3) := guard20
example : ¬(¬∃ t : Poll.Tree (Bool → Bool) 3, deploy toy prefer (fun x z => BoundedPoll.errors (fun w i => i w) t x z≤2)) := guard21
example : ¬(∃ t : Poll.Tree Nat 3, cover (risky 2) (Adaptive.block 2) (Poll.accurate (ThresholdMenu.cutoff 2) t)) := guard22
example : ¬(¬∃ c : Drain.Machine.Node Adaptive.Site → Word 5, cover (Dialogue.transfer Dialogue.channel Dialogue.library 3) (Dialogue.segment 3) (one c)) := guard23
example : ¬(ReplyDual.survives obs (ReplyDual.mirror tree) states 0) := guard24
example : ¬(¬∃ t : Poll.Tree Nat 4, ReplyDual.survives (ThresholdMenu.cutoff 2) t (Adaptive.block 2) 0) := guard25
