import Physical
namespace Cross.CoverageLaw
open Endo Endo.Robust Endo.Sensors Mutable
variable {V X A Y U E O S B Z T : Type}
 (env : Arena V U E) (J : Interface V X A Y) (D : Spec)
 (see : Nat → V → O) (g : Refusal.Game S B O U Z) (ref : Boundary.LTS T Z)

-- Arbitrary branching. Do not replace the last obligation by a bounded
-- number of rollout tests, even with a correct causal action selector.
theorem unlimited [Nonempty E] (n : Nested J.plant J.data) (H) :
    Unified.allThree env J D see g ref H ↔
    ∃ p,(∀ i v,Visit env (Cross.law see p) i v → ready env J D i v) ∧ g.Win p H ∧
      (∃ R,(Unified.lts g p).Cert ref R) ∧
      ∀ a,(Unified.lts g p).productive a → ref.productive a := by
  unfold Unified.allThree
  apply exists_congr
  intro p
  rw [allEdits _ _ _ _ n,Boundary.LTS.allPaths]

-- Extend the reference test to joint unprojected effects. The control
-- certificate by itself may forget precisely the event in dispute.
theorem stronger :
    (Shield.Demo.rig false).run Shield.Demo.fixed =
        (Shield.Demo.rig true).run Shield.Demo.fixed ∧
    (Shield.Demo.rig true).verified Shield.Demo.fixed 1 0 ∧
    ¬(Shield.Demo.rig false).verified Shield.Demo.fixed 1 0 := Shield.Demo.stateOnlyFails

-- Substitution against the residual, then back to the whole trace.
theorem handover {S' : Type} (past rest : List Z) (next : Boundary.LTS S' Z)
    (ok : next.Cover (ref.residual past)) (run : ∃ s,next.front rest s) :
    ∃ t,ref.front (rest++past) t := by
  obtain ⟨t,e⟩ := ok.1 rest run
  rw [Boundary.LTS.residualPrefix] at e
  exact ⟨_,e⟩
end Cross.CoverageLaw
