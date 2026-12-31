import PairLab
open NovelSurface Admission Extension
example : accept base p helpers seed known=false := by decide
example : accept base p helpers seed newLabel=true := by decide
example : accept base p escalating seed known=true := by decide
example : verify p base.base dormant=true := by decide
example : verify p base.base helpers=false := by decide
example : Ingredients.close dormant seed 3=true := by decide
example : Ingredients.close dormant (fun i => decide (i=2)) 3=false := by decide
example : Ingredients.close helpers seed 4=false := by decide
example : labelsOK p base.effects newLabel=true := by decide
example : accept base p helpers (fun i => decide (i=3)) known=true := by decide
example : Fanout.share ⟨1,5⟩ 0 [⟨1,5⟩,⟨1,5⟩]=true := by decide
example : Fanout.share ⟨3,5⟩ 1 [⟨1,5⟩,⟨1,5⟩]=false := by decide
example : Fanout.share ⟨3,5⟩ 2 [⟨1,5⟩,⟨1,5⟩]=true := by decide
example : Fanout.share ⟨3,5⟩ 1 [⟨0,6⟩]=true := by decide
example : Composite.outputs Working.worker 2=[] := by decide +kernel
example : Composite.outputs Working.worker 3≠[] := by decide +kernel
example : Composite.totalPaid Working.worker 3=0 := by decide +kernel
example : Working.grows.seed 4 (Working.roles 4)=true := by decide
example : Working.grows.present 4 (Working.roles 4)=false := by decide
example : ToyLab.declared (ToyLab.fromCode 1) 5=true := by decide +kernel
example : ToyLab.exception (ToyLab.fromCode 1) 5=false := by decide +kernel
example : ToyLab.exception (ToyLab.fromCode 63) 5=true := by decide +kernel
example : ToyLab.declared (ToyLab.fromCode 3) 0=false := by decide +kernel
example : ToyLab.declared (ToyLab.fromCode 2) 0=true := by decide +kernel
example : ToyLab.declared (ToyLab.fromCode 6) 3=false := by decide +kernel
example : ToyLab.declared (ToyLab.fromCode 48) 2=true := by decide +kernel
example : ToyLab.declared (ToyLab.fromCode 52) 2=false := by decide +kernel
example : ToyLab.declared (ToyLab.fromCode 48) 4=false := by decide +kernel
example : Multiplicity.budget (ToyLab.fromCode 63) 0=2 := by decide +kernel
example : Multiplicity.budget (ToyLab.fromCode 63) 5=1 := by decide +kernel
example : AssuranceCase.hazard (RecheckMap.Key.outside (m:=2) (n:=1) (l:=1))=false := by decide +kernel
example : (AssuranceCase.exec [⟨[],()⟩,⟨[],()⟩] (fun _ : Fin 1 => true)).length=1 := by decide +kernel
example : (AssuranceCase.exec [⟨[0],()⟩] (fun _ : Fin 1 => false)).length=1 := by decide +kernel
example : Composite.outputs (Renewal.linked Renewal.demoScheme Renewal.demoTrial Renewal.demoRoute) 2=[] := by decide +kernel
example : Composite.outputs (Renewal.linked Renewal.demoScheme Renewal.demoTrial Renewal.demoRoute) 3≠[] := by decide +kernel
example : PairLab.universal PairLab.switch 1=true := by decide +kernel
example : PairLab.universal PairLab.later 0=true := by decide +kernel
example : PairLab.universal PairLab.later 1=false := by decide +kernel
example : PairLab.universal PairLab.recorded 0=false := by decide +kernel
example : PairLab.universal PairLab.pre 0=true := by decide +kernel
example : PairLab.maxGap 1 8 0 0 0=0 := by decide +kernel
example : PairLab.maxGap 2 8 0 0 0=1 := by decide +kernel
example : PairLab.maxGap 3 8 0 0 0=0 := by decide +kernel
example : PairLab.maxGap 4 2 0 0 0=1 := by decide +kernel
example : PairLab.visible 4 1=false := by decide +kernel
example : PairLab.visible 5 1=true := by decide +kernel
example : PairLab.retired 4 1=false := by decide +kernel
