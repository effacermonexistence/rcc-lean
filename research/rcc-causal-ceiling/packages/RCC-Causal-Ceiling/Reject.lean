import TrialCost
-- Each statement must fail at the indicated line.
example : PipeRows.cell PipeRows.first 3>0 := by decide +kernel
example : PipeRows.cell PipeRows.first 28=0 := by decide +kernel
example : PipeRows.cell PipeRows.first 15=0 := by decide +kernel
example : PipeRows.cell PipeRows.second 15>0 := by decide +kernel
example : PipeRows.cell PipeRows.second 63=0 := by decide +kernel
example : PipeRows.cell PipeRows.second 79=0 := by decide +kernel
example : PipeRows.cell PipeRows.second 124=0 := by decide +kernel
example : Mobile.onCount 7 (Mobile.low 9)=9 := by decide +kernel
example : Mobile.onCount 7 (Mobile.band 2 4)=3 := by decide +kernel
example : Mobile.onCount 7 (Mobile.dropOn (Mobile.low 6) 4)=3 := by decide +kernel
example : Mobile.distance 7 (Mobile.low 4) (Mobile.low 5)=0 := by decide +kernel
example : Mobile.load Mobile.night=1 := by decide +kernel
example : Assembly.stage 1 (true,false)=1 := by decide +kernel
example : Assembly.stage 3 (true,true)=0 := by decide +kernel
example : Assembly.stage 0 (true,true)=0 := by decide +kernel
example : Assembly.stage 2 (false,true)=0 := by decide +kernel
example : Assembly.left 1=1 := by decide +kernel
example : Assembly.left 2=2 := by decide +kernel
example : Workshop.value .root=3 := by decide +kernel
example : Workshop.value .pair=1 := by decide +kernel
example : Workshop.value .note=1 := by decide +kernel
example : Lineage.level Workshop.rules 2 .root=4 := by decide +kernel
example : Lineage.level Workshop.rules 5 .root<Lineage.level Workshop.rules 6 .root := by decide +kernel
example : Lineage.level Workshop.bridge 5 .root=Lineage.level Workshop.bridge 6 .root := by decide +kernel
example : Lineage.level Competing.both 4 false≤2 := by decide +kernel
example : Workshop.skills 6=6 := by decide +kernel
example : Workshop.solve Nat.succ 3 3=some 4 := by decide +kernel
example : Workshop.skills 5-Workshop.skills 4≤Workshop.skills 4-Workshop.skills 3 := by decide +kernel
example : PairCost.diff true false=0 := by decide +kernel
example : (PairCost.replay PairCost.delegate PairCost.diff ((),()) [(true,true,false)]).1=0 := by decide +kernel
example : PipeRows.cell TrialCost.fresh7 15>0 := by decide +kernel
example : PipeRows.cell TrialCost.fresh7 124=0 := by decide +kernel
example : PipeRows.cell TrialCost.fresh7 127=0 := by decide +kernel
example : Lineage.level Workshop.rules 3 .handoff=4 := by decide +kernel
