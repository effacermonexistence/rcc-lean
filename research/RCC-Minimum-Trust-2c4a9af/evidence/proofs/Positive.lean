import BoundaryCases
theorem correct0 : ¬(Trust.Omissions.goal.Holds Trust.Omissions.flow 1 0) := Trust.Omissions.tight 0
theorem correct1 : ¬(∃ G, (Trust.Panel.captured.relay G).possible Trust.Panel.count.goal 2 0) := Trust.Panel.lost 2 0
theorem correct2 : ¬(Challenge.casualty.goal.Holds Trust.Panel.Stream.ideal 1 0) := Challenge.irreversible.2
theorem correct3 : ¬(Challenge.leak.goal.Holds Trust.Panel.Stream.ideal 1 100) := Challenge.noReset 100
theorem correct4 : ¬(Challenge.late.goal.Holds Trust.Panel.Stream.ideal 100 0) := Challenge.notWall 100 0
theorem correct5 : ¬((Trust.Omissions.fabric false).possible Trust.Omissions.goal 8 0) := Trust.Omissions.allMayMiss 8 0
theorem correct6 : ¬(Intent.workable (Intent.signal 3) (Intent.timing 2 4)) := fun x => (by decide : ¬3+2≤4) ((Intent.detect 3 2 4).mp x)
theorem correct7 : ¬(Trust.Regime.device Trust.Panel.count 1 0 1 2 1 2 1 1 Trust.Regime.left Trust.Regime.right) := Trust.Regime.switchingGap.2.1
theorem correct8 : ¬((Challenge.fixed 4 4 0).feasible 3 1 1 12 26 3 3 1) := Challenge.worked.2.1
theorem correct9 : ¬(((∀ a, Asymmetry.read 0 (Asymmetry.r a)=false) ∧ ∀ b,Asymmetry.read 0 (Asymmetry.s b)=true)) := Asymmetry.noDecoder 0 0 (fun a _ => a)
theorem correct10 : ¬((Changing.profile WhileChanging.increase WhileChanging.increase 0 (WhileChanging.fast false)).ok 10 100) := WhileChanging.tandem.2 10 100
theorem correct11 : ¬(∃ d : Bool → Bool, ∀ b r, Trust.Panel.three.can b r → d (r 0)=b) := Trust.Panel.blind 0
