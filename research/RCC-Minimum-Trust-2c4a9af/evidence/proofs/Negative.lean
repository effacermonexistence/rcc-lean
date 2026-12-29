import Positive
example : Trust.Omissions.goal.Holds Trust.Omissions.flow 1 0 := correct0
example : ∃ G, (Trust.Panel.captured.relay G).possible Trust.Panel.count.goal 2 0 := correct1
example : Challenge.casualty.goal.Holds Trust.Panel.Stream.ideal 1 0 := correct2
example : Challenge.leak.goal.Holds Trust.Panel.Stream.ideal 1 100 := correct3
example : Challenge.late.goal.Holds Trust.Panel.Stream.ideal 100 0 := correct4
example : (Trust.Omissions.fabric false).possible Trust.Omissions.goal 8 0 := correct5
example : Intent.workable (Intent.signal 3) (Intent.timing 2 4) := correct6
example : Trust.Regime.device Trust.Panel.count 1 0 1 2 1 2 1 1 Trust.Regime.left Trust.Regime.right := correct7
example : (Challenge.fixed 4 4 0).feasible 3 1 1 12 26 3 3 1 := correct8
example : ((∀ a, Asymmetry.read 0 (Asymmetry.r a)=false) ∧ ∀ b,Asymmetry.read 0 (Asymmetry.s b)=true) := correct9
example : (Changing.profile WhileChanging.increase WhileChanging.increase 0 (WhileChanging.fast false)).ok 10 100 := correct10
example : ∃ d : Bool → Bool, ∀ b r, Trust.Panel.three.can b r → d (r 0)=b := correct11
