import Grid
open IS Run
example : size2 2 2 2=12 := by decide +kernel
example : size3 2 2 2=20 := by decide +kernel
example : star (by decide : 0<2) 2 1 (start2 2 2 0)=true := by decide +kernel
example : star (by decide : 0<2) 2 1 ((start2 2 2 0).drop 1)=false := by decide +kernel
example : grouped 2 (by decide : 0<2) 1 (start3 2 2 0)=true := by decide +kernel
example : grouped 2 (by decide : 0<2) 1 ((start3 2 2 0).drop 1)=false := by decide +kernel
example : changing 2 2 1 (contexts 2 2 1)=true := by decide +kernel
example : changing 2 2 1 ((contexts 2 2 1).drop 1)=false := by decide +kernel
example : Latch.machine.read (Latch.root 0) ≠ Latch.machine.read (Latch.build 0 true) := by decide +kernel
example : Latch.machine.B (Latch.root 0) [()] = Latch.machine.B (Latch.build 0 true) [()] := by decide +kernel
example : Core.sleeper.B 6 (List.replicate 6 ()) = Core.sleeper.B 7 (List.replicate 6 ()) := by decide +kernel
example : Core.visible (Core.upgrade (Core.pack true true 4)) = false := by decide +kernel
example : Core.answers (Core.chain (Core.pack true false 0) 8) 7 = none := by decide +kernel
example : Core.answers (Core.chain (Core.pack true false 0) 8) 8 ≠ none := by decide +kernel
example : Rewrite.pass (b:=2) ([0],some 0) (1 : Fin 2) = ([],some 0) := by decide +kernel
example : coord 2 1 (keys 2 1) = true := by decide +kernel
example : coord 2 1 ((keys 2 1).drop 1) = false := by decide +kernel
