import All
open SplitBound UCB
example : fixed (examplePlan 1) 1 := by
 exact ((sharp 1 2).2.mpr (by decide))
example : flexible (examplePlan 2) 1 := by
 exact ((sharp 2 2).1.mpr (by decide))
example : cert EndToEnd.idle := by
 exact EndToEnd.stall.2
example : ∃ f, ∀ w, Reality.Safe (Boundary.guard false) f w ∧ Reality.Live (Boundary.guard false) f w := by
 exact Boundary.informed
example : Reality.Safe (Rotation.gate true) Rotation.idle (fun _ => false) := by
 exact Rotation.protection _
example : ∀ n : Nat, ∃ j, n ≤ j ∧ (0:Nat) < 0 := by
 exact EndToEnd.stopConflict (fun _ => 0) 0 (by simp)
