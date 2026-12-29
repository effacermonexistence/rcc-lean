import Deadline
/- Finite transforms in the arithmetic waterfall recurrence.
A pair (s,c) means split into s and distribute among c slots. -/
namespace RCC15.Round
open RCC14.Deadline

abbrev Letter := Nat × Nat
def bump (x : Nat) (a : Letter) := (a.1*x+(a.2-1))/a.2
def forward (as : List Letter) (k : Nat) := as.foldl bump k
def pass : List Letter → Nat → Nat → Prop
  | [],k,v => v ≤ k
  | (s,c)::xs,k,v => ∃ y, s*y ≤ c*k ∧ pass xs y v

theorem bumpIff (a : Letter) (p : 0 < a.2) (x y : Nat) :
    bump x a ≤ y ↔ a.1*x ≤ a.2*y := by
  unfold bump
  rw [Nat.div_le_iff_le_mul p,Nat.mul_comm y]
  omega

theorem reverseIff (as : List Letter) (hr : ∀ a ∈ as, 0 < a.2) (k v : Nat) :
    pass as k v ↔ forward as.reverse v ≤ k := by
  induction as generalizing k with
  | nil => exact Iff.rfl
  | cons a xs ih =>
    rcases a with ⟨s,c⟩
    rw [pass]
    have eq : forward ((s,c)::xs).reverse v = bump (forward xs.reverse v) (s,c) :=
      by simp [forward]
    rw [eq,bumpIff _ (hr _ (by simp))]
    have h := ih (fun a ha => hr a (by simp [ha]))
    constructor
    · rintro ⟨y,e,g⟩
      exact Nat.le_trans (Nat.mul_le_mul_left s ((h _).mp g)) e
    · intro e;exact ⟨_,e,(h _).mpr (Nat.le_refl _)⟩

def schedule (b : Nat → Nat) (t : Nat) : Nat → List Letter
  | 0 => []
  | h+1 => (b t,2)::schedule b (t+1) h

theorem reversed (b : Nat → Nat) (t h : Nat) :
    cost b t h = forward (schedule b t h).reverse 1 := by
  induction h generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [cost,ih,schedule]
    simp [forward,bump]

theorem fitsPass (b : Nat → Nat) (t h K : Nat) :
    Fits b t h K ↔ pass (schedule b t h) K 1 := by
  induction h generalizing t K with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Fits,schedule,pass]
    exact exists_congr fun y => and_congr Iff.rfl (ih _ _)

theorem orderMatters :
    forward [(1,2),(3,2)] 1 = 2 ∧ forward [(3,2),(1,2)] 1 = 1 := by decide

/-- Cost in each suffix is the corresponding intermediate forward state.
This finite inequality charges exact runs of odd factors to a potential. -/
def charge (b : Nat → Nat) (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => charge b u t + (2*u t - b t*u (t+1))

theorem conserve (b u : Nat → Nat) (T : Nat)
    (ineq : ∀ i, i<T → b i*u (i+1) ≤ 2*u i)
    (band : ∀ i, i<T → 2^i ≤ 3*population b i) (t : Nat) (le : t ≤ T) :
    6 * (population b t*u t) + 2^t*charge b u t ≤ 2^t*(6*u 0) := by
  induction t with
  | zero => simp [population,charge]
  | succ t ih =>
    have a := ih (by omega)
    have e := ineq t (by omega)
    have lift := Nat.mul_le_mul_right (2*u t - b t*u (t+1)) (band t (by omega))
    rw [Nat.mul_assoc 3,Nat.mul_sub (population b t),Nat.mul_left_comm (population b t) 2] at lift
    have sm := Nat.mul_le_mul_left (population b t) e
    rw [Nat.mul_left_comm (population b t) 2] at sm
    rw [charge,Nat.pow_succ,population,Nat.mul_assoc (population b t),
        Nat.mul_add,Nat.mul_right_comm (2^t) 2,Nat.mul_right_comm (2^t) 2,Nat.mul_right_comm (2^t) 2]
    omega

private theorem mono (b u : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    charge b u i ≤ charge b u j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases z : i=j+1
    · exact Nat.le_of_eq (congrArg _ z)
    · rw [charge];have := ih (by omega);omega

/-- General odd-block lemma for fanouts 1 or 3, not necessarily the Beatty word. -/
theorem blockExpense (b u : Nat → Nat) (T L K : Nat)
    (x : u 0 ≤ K) (hp : ∀ i, i≤T → 0<u i)
    (ineq : ∀ i, i<T → b i*u (i+1) ≤ 2*u i)
    (odd : ∀ i, i<T → b i = 1 ∨ b i = 3)
    (band : ∀ i, i≤T → 2^i ≤ 3*population b i)
    (wide : 3*K < 2^L) : T < 6*K*L := by
  have c (i : Nat) (le : i ≤ T) : 2*u i + charge b u i ≤ 6*K := by
    have e := conserve b u T ineq (fun t h => band t (by omega)) i le
    have d := Nat.mul_le_mul_right (u i) (band i le)
    rw [Nat.mul_assoc 3] at d
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) (by decide : 0<2))
    rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 6]
    have l := Nat.mul_le_mul_left (2^i) x
    rw [Nat.mul_left_comm _ 6 (u 0)] at e
    omega
  have rise (i : Nat) (endp : i+L ≤ T) : charge b u i < charge b u (i+L) := by
    apply Classical.byContradiction
    intro bad
    have div (l : Nat) (le : l ≤ L) : 2^l ∣ u (i+l) := by
      induction l with
      | zero => simp
      | succ l ih =>
        have lower := mono b u i (i+l) (by omega)
        have upper := mono b u (i+l+1) (i+L) (by omega)
        rw [charge] at upper
        have d := ineq (i+l) (by omega)
        have e : 2*u (i+l) = b (i+l)*u (i+l+1) := by omega
        have key := Nat.mul_dvd_mul_right (ih (by omega)) 2
        rw [←Nat.pow_succ,Nat.mul_comm _ 2,e] at key
        rcases odd (i+l) (by omega) with v|v
        · rw [v,Nat.one_mul] at key;exact key
        · rw [v] at key
          have strip (a m : Nat) (d : 2^m ∣ 3*a) : 2^m ∣ a := by
            induction m generalizing a with
            | zero => simp
            | succ n rec =>
              obtain ⟨y,p⟩ := d
              rw [Nat.pow_succ,Nat.mul_right_comm] at p
              obtain ⟨z,r⟩ := rec (a/2) ⟨y,by omega⟩
              exact ⟨z,by rw [Nat.pow_succ,Nat.mul_right_comm,←r];omega⟩
          exact strip _ _ key
    have h := Nat.le_of_dvd (hp _ endp) (div L (Nat.le_refl _))
    have g := c _ endp
    omega
  have many (j : Nat) (le : j*L ≤ T) : j ≤ charge b u (j*L) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Nat.succ_mul] at *
      have r := rise _ le; have := ih (by omega);omega
  apply Classical.byContradiction
  intro bad
  have le : 6*K*L ≤ T := by omega
  have q := many _ le
  have h := c _ le
  have := hp _ le
  omega

theorem deadline (h K L : Nat) (big : 3*K < 2^L) (ok : Fits oddFan 0 h K) :
    h < 6*K*L := by
  have need (t n k : Nat) (fits : Fits oddFan t n k) : cost oddFan t n ≤ k := by
    induction n generalizing t k with
    | zero => exact fits
    | succ n ih =>
      rw [Fits] at fits
      obtain ⟨j,e,f⟩ := fits
      rw [cost];have := Nat.mul_le_mul_left (oddFan t) (ih _ _ f);omega
  have actual' (t : Nat) : population oddFan t = width t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [population,ih,width,oddFan]; split <;> omega
  have bound (t : Nat) : 2^t ≤ 3*width t := by
    induction t with
    | zero => decide
    | succ t ih => rw [width,Nat.pow_succ];split <;> omega
  apply blockExpense oddFan (budget h) h L K (need _ _ _ ok)
  · intro i le; clear le
    unfold budget
    generalize h-i = l
    induction l generalizing i with
    | zero => exact Nat.zero_lt_one
    | succ m ih =>
      have z := ih (i+1)
      rw [cost,oddFan]
      split <;> omega
  · intro i le
    unfold budget
    conv => rhs; rw [show h-i = h-(i+1)+1 by omega,cost]
    omega
  · intro i _;unfold oddFan;split <;> simp
  · intro i _;rw [actual'];exact bound _
  · exact big
end RCC15.Round

#print axioms RCC15.Round.bumpIff
#print axioms RCC15.Round.reverseIff
#print axioms RCC15.Round.reversed
#print axioms RCC15.Round.fitsPass
#print axioms RCC15.Round.orderMatters
#print axioms RCC15.Round.conserve
#print axioms RCC15.Round.blockExpense
#print axioms RCC15.Round.deadline
