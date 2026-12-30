import Recurrence
namespace Drift
variable {d : Nat} (F : Nat → Nat)

def banks (d c H n m f e : Nat) :=
  ∃ agg, Loop.possible F c H (Relay.votes n f) (Relay.bank m e agg) d

theorem price (pos : 0<d) (rise : Rising F) (c H n m f e : Nat) :
    banks F d c H n m f e ↔
    (2*f+1≤n ∧ 2*e+1≤m) ∧ slack F d ∧ reserve F d c H := by
  rw [←Relay.both]
  unfold banks
  constructor
  · rintro ⟨agg,h⟩
    obtain ⟨v,z⟩ := (Loop.boundary _ _ _ _ _ pos rise).mp h
    exact ⟨⟨agg,(Relay.separate _ _).mpr v⟩,z⟩
  · rintro ⟨⟨agg,w⟩,z⟩
    exact ⟨agg,(Loop.boundary _ _ _ _ _ pos rise).mpr ⟨(Relay.separate _ _).mp w,z⟩⟩

theorem escape (pos : 0<d) (rise : Rising F) (u : unbounded F)
    (c H : Nat) : (∃ p : Policy d, paid F p c H) ↔ c=0 := by
  rw [exactHarm _ pos rise]
  constructor
  · intro v
    obtain ⟨t,h⟩ := u H
    by_cases p : c=0
    · exact p
    have a := Nat.le_mul_of_pos_left (F t+1) pos
    have b := Nat.le_mul_of_pos_left (d*(F t+1)) (Nat.pos_of_ne_zero p)
    have := v t
    omega
  · rintro rfl i; simp

theorem threeCuts (pos : 0<d) (rise : Rising F) (u : unbounded F)
    (c H n m f e : Nat) :
    banks F d c H n m f e ↔
      (2*f+1≤n ∧ 2*e+1≤m) ∧ slack F d ∧ c=0 := by
  rw [price _ pos rise,←exactHarm _ pos rise,escape _ pos rise u]

def periodic (d t : Nat) := t/(d+1)
theorem periodicUp (d : Nat) : Rising (periodic d) := by
  intro i j l
  exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ d)).mpr
    (Nat.le_trans (Nat.div_mul_le_self _ _) l)
theorem periodicOpen (d : Nat) : unbounded (periodic d) := by
  intro n
  refine ⟨(n+1)*(d+1),?_⟩
  unfold periodic
  rw [Nat.mul_div_cancel _ (Nat.zero_lt_succ _)];omega
theorem periodicSlack (d : Nat) : slack (periodic d) d := by
  intro g
  refine ⟨(g+d)*(d+1),?_⟩
  unfold periodic
  rw [Nat.mul_div_cancel _ (Nat.zero_lt_succ _),Nat.mul_succ d,Nat.mul_succ (g+d),Nat.mul_comm d]
  omega

-- On a single legal execution, the same controller may progress forever
-- AND be wrong infinitely often. These are not alternative scenarios.
theorem coexist (pos : 0<d) :
    (∀ x, Allowed (periodic d) x → ∀ g, ∃ t, g≤wins (track d) x t) ∧
    (∃ x, Allowed (periodic d) x ∧ oftenFails (track d) x ∧
      ∀ g,∃ t, g≤wins (track d) x t) ∧
    (∃ x : World d, Allowed (periodic d) x ∧ ∀ t, ¬fails (track d) x t) := by
  have progress : progresses (periodic d) (track d) := by
    intro x a g
    obtain ⟨t,k⟩ := periodicSlack d g
    exact ⟨t,attainable _ ⟨t,Nat.le_refl _,k⟩ x a⟩
  obtain ⟨x,k,o⟩ := (recurring _ pos (periodicUp d)).mpr (periodicOpen d) (track d)
  exact ⟨progress,⟨x,k,o,progress x k⟩,notAll _ d⟩

-- For d+1 modes, allow one extra change at every d-th trial.
-- No deterministic policy has a first uniformly guaranteed gain.
def rapid (d t : Nat) := t/d
theorem rapidStops (pos : 0<d) : ∀ p : Policy d, ∃ x, Allowed (rapid d) x ∧
    ∀ t,wins p x t=0 := by
  intro p
  have f : Rising (rapid d) := fun i j l =>
    (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self i d) l)
  obtain ⟨x,a,k⟩ := hard p _ 0 pos f
  refine ⟨x,a,fun t => Nat.eq_zero_of_le_zero (k t ?_)⟩
  intro i _
  have := Nat.mod_add_div i d
  have := Nat.mod_lt i pos
  rw [Nat.mul_succ]
  unfold rapid
  omega

theorem numeric :
    (∃ p : Policy 3, reaches (fun _ => 1) p 16 10) ∧
    ¬(∃ p : Policy 3, reaches (fun _ => 1) p 15 10) ∧
    (∃ p : Policy 3, paid (fun _ => 1) p 1 6) ∧
    ¬(∃ p : Policy 3, paid (fun _ => 1) p 1 5) := by
  have r : Rising (fun _ => 1) := fun _ _ _ => Nat.le_refl _
  rw [fixed 3 1 16 10 (by decide) (by decide),fixed 3 1 15 10 (by decide) (by decide),
    exactHarm _ (by decide : 0<3) r,exactHarm _ (by decide : 0<3) r]
  exact ⟨by decide,by decide,fun _ => Nat.le_refl 6,fun h => (by decide : ¬1*(3*(1+1))≤5) (h 0)⟩

theorem lockExample (c H : Nat) :
    banks (periodic 3) 3 c H 3 3 1 1 ↔ c=0 := by
  rw [threeCuts _ (by decide : 0<3) (periodicUp _) (periodicOpen _)]
  exact ⟨fun u => u.2.2,fun u => ⟨by decide,periodicSlack _,u⟩⟩
end Drift
