import Schedule
import ScaleChoice

namespace RCC16
open RCC14.Deadline RCC15.Clock

def reserve (G j : Nat) := 2^(G-j)*((if j%2=0 then 4 else 6)*2^(j/2))
theorem dropOne (G j) (le : j<G) :
    reserve G (j+1) + 2^(G-j)*2^(j/2) ≤ reserve G j := by
  unfold reserve
  rw [show G-j=G-(j+1)+1 by omega,Nat.pow_succ]
  by_cases even : j%2=0
  · rw [if_pos even,if_neg (by omega),show (j+1)/2=j/2 by omega]
    rw [Nat.mul_assoc _ 2,Nat.mul_assoc _ 2,←Nat.mul_add];exact Nat.mul_le_mul_left _ (by omega)
  · rw [if_neg even,if_pos (by omega),show (j+1)/2=j/2+1 by omega,Nat.pow_succ]
    rw [Nat.mul_assoc _ 2,Nat.mul_assoc _ 2,←Nat.mul_add];exact Nat.mul_le_mul_left _ (by omega)

theorem reserveDrop (G j k) (lt : j<k) (le : k≤G) :
    reserve G k + 2^(G-j)*2^(j/2) ≤ reserve G j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases d : j=k
    · subst j;exact dropOne G k le
    have := ih (by omega) (by omega)
    have := dropOne G k le
    omega

theorem squeeze (j k n : Nat) (hk : 0<k) (le : n*n≤3*k*2^j) :
    n ≤ 3*k*2^(j/2) := by
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show j≤j/2+j/2+1 by omega)
  rw [Nat.pow_succ,Nat.pow_add] at c
  have m : 2^j ≤ 3*k*(2^(j/2)*2^(j/2)) :=
    Nat.le_trans c (by rw [Nat.mul_comm _ 2];exact Nat.mul_le_mul_right _ (by omega))
  have b := Nat.le_trans le (Nat.mul_le_mul_left (3*k) m)
  apply Classical.byContradiction
  intro bad
  have t := Nat.lt_of_not_le bad
  have d := Nat.mul_lt_mul_of_pos_right t (show 0<n by omega)
  have e := Nat.mul_le_mul_left (3*k*2^(j/2)) (Nat.le_of_lt t)
  have x := Nat.lt_of_le_of_lt e d
  rw [Nat.mul_assoc (3*k),Nat.mul_left_comm (2^(j/2)) (3*k)] at x
  omega

def loss (g : Stream) (H t : Nat) := 2*w g H t - oddFan t*w g H (t+1)
variable (g : Stream) (H : Nat)

theorem energyDown (mo : Mono g) (i j : Nat) (le : i≤j) (up : j≤H) :
    value g H j ≤ value g H i := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];exact Nat.le_refl _
    · exact Nat.le_trans (stepCost _ _ mo j up).1 (ih (by omega) (by omega))

theorem elapsed (mo : Mono g) (i n) :
    weight g H (i+n) ≤ weight g H i + n*q g H i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d : q g H (i+n) ≤ q g H i :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (mo i (i+n) (by omega)) _)
    rw [←Nat.add_assoc,weight,Nat.succ_mul]
    omega

theorem flatCost (mo : Mono g) (A : Nat) (sep : Gap A) (i : Nat) :
    ∃ n, 0<n ∧ (n=tiny A ∨ n*n≤w g H i) ∧
    (i+n≤H → g (i+n)=g i →
      2^H*(n*q g H i)+(6*factorC A)*value g H (i+n) ≤ (6*factorC A)*value g H i) := by
  obtain ⟨n,positive,alt,costs⟩ := chunk A sep (w g H i) (live g H _)
  refine ⟨n,positive,alt,?_⟩
  intro le same
  let u := fun j => w g H (i+j)
  let e := fun j => loss g H (i+j)
  have f : Flat i n u e := by
    intro j hj
    have up := bundle g H (i+j) (by omega)
    have x := mo i (i+j) (by omega)
    have y := mo (i+j+1) (i+n) (by omega)
    have r : radix g (i+j)=2 := by unfold radix;rw [show g (i+j+1)-g (i+j)=0 by
      have := mo (i+j) (i+j+1) (by omega);omega]
    rw [r] at up
    dsimp [u,e,loss]
    rw [←Nat.add_assoc];omega
  have d := costs i H u e le f rfl (live g H _)
  have z := (drift (flatRun f le) 0 n (by omega)).2
  simp only [Nat.zero_add,Nat.add_zero,u] at z
  have k := Nat.mul_le_mul_left (factorC A) z
  have y := Nat.mul_le_mul_left (2^H) d
  have r : 2^H*n + (6*factorC A)*(clk H (i+n)*w g H (i+n)) ≤
      (6*factorC A)*(clk H i*w g H i) := by
    rw [Nat.mul_add,Nat.mul_left_comm _ 6,Nat.mul_left_comm _ (2^H),Nat.mul_left_comm _ 6] at k
    rw [Nat.mul_assoc 6,Nat.mul_assoc 6]
    omega
  have eq : q g H (i+n)=q g H i := by simp [q,same]
  unfold value
  rw [eq]
  simpa only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    (Nat.mul_le_mul_left (q g H i) r)
end RCC16

#print axioms RCC16.dropOne
#print axioms RCC16.reserveDrop
#print axioms RCC16.squeeze
#print axioms RCC16.energyDown
#print axioms RCC16.elapsed
#print axioms RCC16.flatCost
