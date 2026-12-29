import Witness
open DriftGuard DriftGuard.Alternating DriftGuard.Refute DriftGuard.Continuation
example : ¬(sample.design.authority (fun _ => false)) := k0
example : ¬(¬sample.design.authority (fun _ => true)) := k1
example : ¬(¬∃ q,({sample with repair:=1} : Param).design.authority q) := k2
example : ¬(¬∃ q,({sample with bridge:=6} : Param).design.authority q) := k3
example : ¬(¬∃ q,({sample with slope:=9} : Param).design.authority q) := k4
example : ¬(∃ q,sample.design.authority q) := k5
example : ¬(permits lanes apart all 2) := k6
example : ¬(¬permits lanes together all 2) := k7
example : ¬(dominates lanes thick thin) := k8
example : ¬(¬(∀ x,thick x → amplified x≤5)) := k9
