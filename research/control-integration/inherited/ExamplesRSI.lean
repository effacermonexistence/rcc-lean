import Integrity
namespace Drift
variable {d : Nat}
-- A sustained limit on regime changes. No asymptotic averaging.
theorem periodicTime (pos : 0<d) (g T : Nat) (pg : 0<g) :
    (∃ p : Policy d, reaches (periodic d) p T g) ↔ (d+1)*g+d≤T := by
  rw [exactDeadline _ pos (periodicUp d) T g pg]
  constructor
  · rintro ⟨n,k,b⟩
    unfold periodic at b
    rw [Nat.mul_succ] at b
    have v := Nat.mod_add_div n (d+1)
    rw [Nat.succ_mul] at v
    have := Nat.mod_lt n (show 0<d+1 by omega)
    have q : g≤n/(d+1) := by omega
    have := Nat.mul_le_mul_left d q
    rw [Nat.succ_mul]
    omega
  · intro t
    refine ⟨_,t,?_⟩
    have v : ((d+1)*g+d)/(d+1)=g := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm g];omega
      · rw [Nat.succ_mul g,Nat.mul_comm g];omega
    rw [periodic,v,Nat.mul_succ d,Nat.succ_mul]
    omega

def slow (t : Nat) := t-t.log2
theorem slowRises : Rising slow := by
  intro i j l
  induction l with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    have u : (n+1).log2 < n.log2+1+1 := by
      rw [Nat.log2_lt (by omega),Nat.pow_succ]
      have := Nat.lt_log2_self (n:=n)
      omega
    apply Nat.le_trans ih
    change slow n≤slow (n+1)
    unfold slow
    omega
theorem slowTime (g T : Nat) (pg : 0<g) :
    (∃ p : Policy 1, reaches slow p T g) ↔ 2^(g+1)≤T := by
  rw [exactDeadline _ (by decide : 0<1) slowRises _ _ pg]
  constructor
  · rintro ⟨t,l,a⟩
    rw [Nat.one_mul,slow] at a
    have p := Nat.log2_le_self t
    exact Nat.le_trans ((Nat.le_log2 (by omega : t≠0)).mp (show g+1≤t.log2 by omega)) l
  · intro k
    refine ⟨_,k,?_⟩
    rw [Nat.one_mul,slow,Nat.log2_two_pow]
    have := Nat.lt_two_pow_self (n:=g+1)
    omega
theorem slowGrowth : ∃ p : Policy 1, progresses slow p := by
  rw [exactGrowth _ (by decide : 0<1) slowRises]
  intro g
  refine ⟨2^(g+1),?_⟩
  rw [Nat.one_mul,slow,Nat.log2_two_pow]
  have := Nat.lt_two_pow_self (n:=g+1)
  omega

-- A bounded gap to the stalling envelope does not guarantee progress.
def capped (B t : Nat) := t-B
theorem cappedStall (B : Nat) (p : Policy 1) :
    ∃ x, Allowed (capped B) x ∧ ∀ t, wins p x t ≤ B := by
  have r : Rising (capped B) := fun i j z => Nat.sub_le_sub_right z _
  obtain ⟨x,a,h⟩ := hard p _ B (by decide : 0<1) r
  refine ⟨x,a,fun t => h t ?_⟩
  intro j _
  rw [Nat.one_mul,capped]
  omega

theorem fourMode :
    (∃ p : Policy 3,reaches (periodic 3) p 43 10) ∧
    ¬(∃ p : Policy 3,reaches (periodic 3) p 42 10) ∧
    (∀ p : Policy 3,∃ x,Allowed (rapid 3) x ∧ ∀ t,wins p x t=0) :=
  ⟨(periodicTime (by decide : 0<3) _ _ (by decide : 0<10)).mpr (by decide),
    fun h => (by decide : ¬(3+1)*10+3≤42) ((periodicTime (by decide : 0<3) _ _
     (by decide : 0<10)).mp h),rapidStops (by decide : 0<3)⟩
end Drift
