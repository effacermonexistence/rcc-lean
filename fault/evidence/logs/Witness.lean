import Refute
open DriftGuard DriftGuard.Alternating DriftGuard.Refute DriftGuard.Continuation
theorem k0 : sample.design.authority (fun _ => false) := sustainable
theorem k1 : ¬sample.design.authority (fun _ => true) := aggressive
theorem k2 : ¬∃ q,({sample with repair:=1} : Param).design.authority q := repairGap
theorem k3 : ¬∃ q,({sample with bridge:=6} : Param).design.authority q := bridgeGap
theorem k4 : ¬∃ q,({sample with slope:=9} : Param).design.authority q := slopeGap
theorem k5 : ∃ q,sample.design.authority q := ⟨_,sustainable⟩
theorem k6 : permits lanes apart all 2 := rectangle.2.1
theorem k7 : ¬permits lanes together all 2 := rectangle.2.2
theorem k8 : dominates lanes thick thin := copies.1
theorem k9 : ¬(∀ x,thick x → amplified x≤5) := copies.2.2.2
