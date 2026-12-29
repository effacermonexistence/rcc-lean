module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RCC18.Risk
open Real Finset

/- h i is conditional on no earlier failure, not the marginal on step i. -/
noncomputable def alive (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => alive h n * (1-h n)

def Budget (h : ℕ → ℝ) (δ : ℝ) := ∀ n, 1-δ ≤ alive h n
def Hazard (h : ℕ → ℝ) := ∀ i, 0 ≤ h i ∧ h i ≤ 1

theorem survival (h : ℕ → ℝ) (n : ℕ) :
    alive h n = ∏ i ∈ range n, (1-h i) := by
  induction n with
  | zero => simp [alive]
  | succ n ih => rw [alive,prod_range_succ,ih]

theorem exactBudget (h : ℕ → ℝ) (δ : ℝ) :
    Budget h δ ↔ ∀ n, 1 - (∏ i ∈ range n, (1-h i)) ≤ δ := by
  unfold Budget
  simp only [survival]
  exact forall_congr' (fun i => by constructor <;> intro a <;> linarith)

variable {h : ℕ → ℝ} {δ : ℝ}

theorem unit (good : Hazard h) (n : ℕ) : 0 ≤ alive h n ∧ alive h n ≤ 1 := by
  induction n with
  | zero => simp [alive]
  | succ n ih =>
    rw [alive]
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr (good n).2),
      (mul_le_of_le_one_right ih.1 (sub_le_self _ (good n).1)).trans ih.2⟩

theorem spending (good : Hazard h) (n : ℕ) :
    1-alive h n ≤ ∑ i ∈ range n, h i := by
  induction n with
  | zero => simp [alive]
  | succ n ih =>
    rw [alive,sum_range_succ]
    linarith [mul_le_of_le_one_left (good n).1 (unit good n).2]

theorem sufficient (good : Hazard h) (pay : ∀ n, ∑ i ∈ range n, h i ≤ δ) :
    Budget h δ := fun n => by linarith [(spending good n).trans (pay n)]

theorem necessary (good : Hazard h) (ok : Budget h δ) (n : ℕ) :
    (1-δ) * (∑ i ∈ range n, h i) ≤ δ := by
  have b (k) : (1-δ) * (∑ i ∈ range k, h i) ≤ 1-alive h k := by
    induction k with
    | zero => simp [alive]
    | succ j ih =>
      rw [alive,sum_range_succ]
      linarith [mul_le_mul_of_nonneg_right (ok j) (good j).1]
  linarith [ok n,b n]

theorem lowerWork (good : Hazard h) (ok : Budget h δ) (hd : δ<1)
    (w : ℕ → ℝ) (a k : ℝ) (ha : 0<a) (n : ℕ) (hn : 0<n)
    (floorRisk : ∀ i, a*exp (-k*w i) ≤ h i) :
    (1-δ) * (n*a*exp (-k*((∑ i ∈ range n, w i) / n))) ≤ δ := by
  let μ := (∑ i ∈ range n, w i) / (n:ℝ)
  let c := a*exp (-k*μ)
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have mean : (n:ℝ)*μ = ∑ i ∈ range n, w i := by unfold μ;field_simp
  have line (i) : c*(1 + k*μ - k*w i) ≤ h i := by
    apply le_trans _ (floorRisk i)
    rw [show -k*w i = -k*μ + (k*μ - k*w i) by ring,exp_add,←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (show 0≤c by unfold c;positivity)
    linarith [add_one_le_exp (k*μ-k*w i)]
  have s := Finset.sum_le_sum (s:=range n) (fun i _ => line i)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,←Finset.mul_sum,←mean] at s
  have e : c*((n:ℝ)*(1+k*μ)-k*((n:ℝ)*μ)) = n*a*exp (-k*μ) := by unfold c;ring
  rw [e] at s
  exact (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr hd.le)).trans (necessary good ok n)

theorem summableBudget (good : Hazard h) (ok : Budget h δ) (hd : δ<1) :
    Summable h := by
  apply summable_of_sum_range_le (c:=δ/(1-δ)) (fun n => (good n).1)
  intro n
  rw [le_div_iff₀ (by linarith : 0<1-δ),mul_comm]
  exact necessary good ok n

theorem correlated (p : ℝ) (hp : 0 ≤ p) :
    Budget (fun i => if i=0 then p else 0) p := by
  intro n
  induction n with
  | zero => simp [alive,hp]
  | succ n ih =>
    cases n with
    | zero => simp [alive]
    | succ i => simpa [alive] using ih
theorem meanEscapes (good : Hazard h) (ok : Budget h δ) (hd : δ<1)
    (w : ℕ → ℝ) (a k : ℝ) (ha : 0<a) (hk : 0<k)
    (floorRisk : ∀ i, a*exp (-k*w i) ≤ h i) (M : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M < (∑ i ∈ range n, w i) / n := by
  have pos : 0 < (1-δ)*a*exp (-k*M) := mul_pos (mul_pos (sub_pos.mpr hd) ha) (exp_pos _)
  obtain ⟨N,u⟩ := exists_nat_gt (δ/((1-δ)*a*exp (-k*M)))
  refine ⟨N+1,fun n hn => ?_⟩
  have t : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have strict := (div_lt_iff₀ pos).mp (lt_of_lt_of_le u t)
  have up := lowerWork good ok hd w a k ha n (by omega) floorRisk
  by_contra! bad
  have lo := exp_le_exp.mpr (mul_le_mul_of_nonpos_left bad (neg_nonpos.mpr hk.le))
  have x := mul_le_mul_of_nonneg_left lo
    (show 0 ≤ (1-δ)*((n:ℝ)*a) from mul_nonneg (sub_nonneg.mpr hd.le) (by positivity))
  linarith

end RCC18.Risk
#print axioms RCC18.Risk.survival
#print axioms RCC18.Risk.exactBudget
#print axioms RCC18.Risk.unit
#print axioms RCC18.Risk.spending
#print axioms RCC18.Risk.sufficient
#print axioms RCC18.Risk.necessary
#print axioms RCC18.Risk.lowerWork
#print axioms RCC18.Risk.summableBudget
#print axioms RCC18.Risk.correlated
#print axioms RCC18.Risk.meanEscapes
