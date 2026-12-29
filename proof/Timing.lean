import Hidden
namespace Cross.Timing
open Endo Drift Endo.Robust Endo.Change Endo.Sensors Endo.Deploy
-- New lower bound derived without calling Design.sharp or Robust.lower.
-- The fixed all-one shock stream works for every online planner.
def shocks : Robust.Stream Bool := fun _ => true
theorem forces (π : Online Design.family 3) (h : List Bool) :
    2*h.count true≤(π.u shocks).atLog h := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons b h ih =>
    cases b
    · rw [(π.u shocks).fail];simpa using ih
    obtain ⟨a,k⟩ := π.offer h shocks
    rw [k shocks (fun _ _ => rfl)]
    change 2*(true::h).count true≤(π.u shocks).atLog h+1+1+a.toNat
    rw [show (true::h).count true=h.count true+1 by simp];omega

def timed (g t : Nat) :=
  ∃ π : Online Design.family 3,∀ x w,
    valid Design.family.G (π.u x) (π.p x) w → g+1≤wins (π.p x) w t

theorem exact (g t) : timed g t ↔ 7*g+4≤t := by
  constructor
  · rintro ⟨π,ok⟩
    let p := π.p shocks
    let u := π.u shocks
    let G := Design.family.G
    let w := hostile G u p
    have b : g+1≤wins p w t := ok _ _ (admissible G u p (by decide))
    have step (k : g<wins p w t) :
        ∃ j,j<t ∧ wins p w j=g ∧ p (log p w j)=w j := by
      clear b ok
      induction t with
      | zero => exact False.elim (Nat.not_lt_zero g k)
      | succ t ih =>
        by_cases r : g<wins p w t
        · obtain ⟨j,a,d⟩ := ih r
          exact ⟨j,by omega,d⟩
        have z := outcome p w t
        refine ⟨t,Nat.lt_succ_self _,by omega,?_⟩
        by_cases c : p (log p w t)=w t
        · exact c
        have same : wins p w (t+1)=wins p w t := by simp [wins,log,c]
        omega
    obtain ⟨i,l,s,a⟩ := step b
    have hit : ∃ k,blocked G 3 (u.atLog (log p w i)) k ∧ 3*(k+1)≤misses p w i :=
      paidBefore G u p (by decide) i a
    obtain ⟨k,y,z⟩ := hit
    have j := (Example.bound _ k).mp y
    have n : 2*wins p w i≤k := Nat.le_trans (forces π _) j
    have := total p w i
    omega
  intro h
  refine ⟨Explicit.policy,?_⟩
  intro x w v
  have a : g+1≤wins (Explicit.policy.p x) w (Design.finish g) := (Explicit.execute x).2 w v g
  exact Nat.le_trans a (up _ _ _ _ h)

theorem sixtySeven : timed 9 67 ∧ ¬timed 9 66 :=
  ⟨(exact 9 67).mpr (by decide),fun w => (by decide : ¬7*9+4≤66) ((exact 9 66).mp w)⟩

-- Thin out productive trials. No clock credit is granted for waiting.
def byTime (count : Nat → Nat) (g t : Nat) := timed g (count t)
theorem translated (count : Nat → Nat) (g t) :
    byTime count g t ↔ 7*g+4≤count t := exact g _
theorem refusal (g) : ¬∃ t,byTime (fun _ => 0) g t := by
  rintro ⟨t,k⟩
  have a : 7*g+4≤0 := (exact _ _).mp k;omega
theorem halfSpeed : byTime (fun t => t/2) 9 134 ∧ ¬byTime (fun t => t/2) 9 133 :=
  ⟨sixtySeven.1,sixtySeven.2⟩
end Cross.Timing
