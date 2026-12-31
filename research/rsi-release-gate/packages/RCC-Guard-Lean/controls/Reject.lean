import Interlock
open Window Guard Interlock
-- Each finite assertion below is deliberately false.
example : 1+1+1 ≤ K 3 4 4 mixed := by decide
example : K 3 4 5 mixed ≤ 1+1 := by decide
example : 1+1+1 ≤ K 2 4 9000 (fun _ => 0) := by decide
example : (hidden 4).latent 3=false := by decide
example : (hidden 4).quiet 4=true := by decide
example : drive (.active 3) (input 117)=true := by decide
example : drive (.active 3) (input 119)=false := by decide
example : step 4 (.retired 4 true) (input 128)=.retired 4 true := by decide
example : Triplet.vote (Triplet.lagWitness.feed 4)=false := by decide
example : Triplet.vote (Triplet.lagWitness.feed 5)=true := by decide
example : Triplet.controller 4 (fun _ => input 0) 4 Triplet.lagWitness.feed=false := by decide
example : Triplet.controller 5 (fun _ => input 0) 4 Triplet.lagWitness.feed=true := by decide
