import Grid
open IW Sweep
example : bitLab 2 1 (initial 2 1) = true := by decide +kernel
example : bitLab 2 1 ((initial 2 1).drop 1) = false := by decide +kernel
example : triLab 2 1 (seeds 2 1) = true := by decide +kernel
example : triLab 2 1 ((seeds 2 1).drop 1) = false := by decide +kernel
example : newLab 2 1 (seeds 2 1) = true := by decide +kernel
example : newLab 2 1 ((seeds 2 1).drop 1) = false := by decide +kernel
example : Shadow.answer (0 : Fin 2) ([0],true) = some true := by decide +kernel
example : Shadow.answer (1 : Fin 2) ([0],false) = none := by decide +kernel
example : Shadow.twoReads (0 : Fin 2) 1 ([0],true) = false := by decide +kernel
example : Shadow.tag (by decide : 2≤2) ([0],true) ≠ Shadow.tag (by decide : 2≤2) ([0],false) := by decide +kernel
example : (Mutation.update ([1],true) (0 : Fin 2)).2 = true := by decide +kernel
example : Identity.mark true = Identity.mark false := by decide +kernel
example : (2+1)*2^2=2*2^3 := by decide +kernel
example : TwoReply.test (0 : Fin 2) (.active [] (some 0)) ≠ TwoReply.test (0 : Fin 2) (.active [] none) := by decide +kernel
