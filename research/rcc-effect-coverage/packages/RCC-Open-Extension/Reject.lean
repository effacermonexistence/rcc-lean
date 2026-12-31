import Working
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
