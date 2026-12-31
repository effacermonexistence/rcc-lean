import Dual
open HistoryLaw Assurance PollMenu
theorem guard0 : serves toy (fun _ => true) (prefer true) := canFit true
theorem guard1 : ¬serves toy (fun _ => true) (prefer false) := selfReference.2.1
theorem guard2 : ¬deploy toy prefer (fun _ (_ : Unit) => True) := selfReference.2.2
theorem guard3 : Agency.authority Apparent.masked id := Apparent.visibleNotReal.1
theorem guard4 : ¬∃ p, Agency.authority (Apparent.fixedMotor false) p := Apparent.standardDrift.2.2
theorem guard5 : Agency.authority (Apparent.fixedMotor true) id := Apparent.standardDrift.2.1
theorem guard6 : ¬∃ c : Bool → Word 6, deploy toy prefer (report 3 c) := fun e => (by decide : ¬(2*3+1≤6)) ((identification 6 3).mp e)
theorem guard7 : ∃ c : Bool → Word 7, deploy toy prefer (report 3 c) := (identification 7 3).mpr (by decide)
theorem guard8 : ∃ c : Adaptive.Site → Word 4, cover (risky 3) (Adaptive.block 3) (report 3 c) := (cheapest 3 3 (by decide)).1
theorem guard9 : ¬∃ c : Adaptive.Site → Word 5, cover (risky 3) (Adaptive.block 3) (one c) := fun e => (by decide : ¬5≤3+1) ((boundary 3 5).mp e)
theorem guard10 : Rights.respects (Changing.system 3 false) (Changing.law 3) (Changing.protect 3) := Changing.secure 3 (by decide)
theorem guard11 : ¬∃ p,Rights.respects (Changing.system 3 true) (Changing.law 3) p := Changing.stale 3 (by decide)
theorem guard12 : ¬TimeScope.result true := TimeScope.perfectButStale.2.2
theorem guard13 : TimeScope.result false := TimeScope.perfectButStale.2.1
theorem guard14 : cover (compatible allow) states (Poll.accurate obs tree) := PollMenu.possible
theorem guard15 : ¬cover (compatible allow) states (Poll.accurate obs (Poll.linear (fun _ : Fin 2 => Sensor.first))) := staticFails _
theorem guard16 : ¬Evidence.recover (Poll.accurate obs tree) id := noIdentification (false,true) (true,false) (by decide)
theorem guard17 : TimeScope.CanReach (fun _ => True) 2 := TimeScope.mixedPath.2
theorem guard18 : ¬serves Frontiers.rewrite id Frontiers.original := Frontiers.poisonedAnchor.2
theorem guard19 : ¬Frontiers.within (fun _ (_ : Unit) => True) (id : Bool → Bool) 5 2 := by
  rw [Frontiers.minimax];rintro (⟨d,t⟩|b)
  · exact Bool.noConfusion ((t false () trivial).symm.trans (t true () trivial))
  omega
theorem guard20 : Frontiers.within (fun _ (_ : Unit) => True) (id : Bool → Bool) 5 3 := (Frontiers.minimax ..).mpr (.inr (by decide))
theorem guard21 : ¬∃ t : Poll.Tree (Bool → Bool) 3, deploy toy prefer (fun x z => BoundedPoll.errors (fun w i => i w) t x z≤2) := (BoundedPoll.contrast 2 (by decide)).1
theorem guard22 : ∃ t : Poll.Tree Nat 3, cover (risky 2) (Adaptive.block 2) (Poll.accurate (ThresholdMenu.cutoff 2) t) := (ThresholdMenu.online 2 3).mpr (by decide)
theorem guard23 : ¬∃ c : Drain.Machine.Node Adaptive.Site → Word 5, cover (Dialogue.transfer Dialogue.channel Dialogue.library 3) (Dialogue.segment 3) (one c) := fun v => (by decide : ¬5≤3+1) ((earlyBoundary 3 5).mp v)
theorem guard24 : ReplyDual.survives obs (ReplyDual.mirror tree) states 0 :=
  let t : cover (compatible allow) states (fun w z => BoundedPoll.errors obs tree w z≤1) := by
    intro z
    exact ⟨remedy z,fun w h => effective _ _ ((BoundedPoll.atLeastOne obs tree w z).mp (Nat.lt_succ_of_le h.2))⟩
  (ReplyDual.duality (downward allow) _ _ _ 1 (by decide)).mp t states
    (fun x h => h) (by rintro ⟨p,e⟩; exact e p trivial rfl)
theorem guard25 : ¬∃ t : Poll.Tree Nat 4, ReplyDual.survives (ThresholdMenu.cutoff 2) t (Adaptive.block 2) 0 := by
  intro h
  obtain ⟨t,e⟩ := (ReplyDual.strategies 2 (ThresholdMenu.cutoff 2) 4 3 (by decide)).mpr h
  have eq : (fun x z => BoundedPoll.errors (ThresholdMenu.cutoff 2) t x z≤3) =
     Poll.accurate (ThresholdMenu.cutoff 2) t := by
    funext x z;exact propext (Nat.lt_succ_iff.symm.trans (BoundedPoll.atLeastOne _ t x z))
  rw [eq] at e
  exact (by decide : ¬4≤2+1) ((ThresholdMenu.online 2 4).mp ⟨t,e⟩)
