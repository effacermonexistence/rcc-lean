module
public import Joint
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RCC18.Phase
open Real RCC16
noncomputable def plain (c : ℝ) (n : ℕ) : ℕ := ⌈c * logb 2 (n : ℝ)⌉₊
noncomputable def iter (a : ℝ) (n : ℕ) : ℕ :=
  ⌈logb 2 (n : ℝ) + a * logb 2 (logb 2 (n : ℝ))⌉₊
noncomputable def cost (g : Stream) (n : ℕ) : ℝ := 1 / (2:ℝ)^g n

theorem indexShift (g : Stream) : Summable (term g) ↔ Summable (cost g) :=
  summable_nat_add_iff (f:=cost g) 1

theorem bounds (z : ℝ) (hz : 0≤z) :
    1/(2:ℝ)^⌈z⌉₊ ≤ 1/(2:ℝ)^z ∧ 1/(2:ℝ)^z ≤ 2*(1/(2:ℝ)^⌈z⌉₊) := by
  have a := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.le_ceil z)
  have b := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (Nat.ceil_lt_add_one hz).le
  rw [rpow_natCast] at a
  rw [rpow_natCast,rpow_add (by norm_num : (0:ℝ)<2),rpow_one] at b
  constructor
  · exact one_div_le_one_div_of_le (by positivity) a
  · field_simp;linarith

theorem squeeze (f h : ℕ → ℝ) (lo : ∀ n, 0 ≤ f n) (hi : ∀ n, 0 ≤ h n)
    (e : ∀ n, 0<n → f n ≤ h n ∧ h n ≤ 2*f n) :
    Summable f ↔ Summable h := by
  rw [←summable_nat_add_iff (f:=f) 1,←summable_nat_add_iff (f:=h) 1]
  exact ⟨fun s => Summable.of_nonneg_of_le (fun _ => hi _)
    (fun i => (e (i+1) (Nat.succ_pos _)).2) (s.mul_left 2),
    fun s => Summable.of_nonneg_of_le (fun _ => lo _)
    (fun i => (e (i+1) (Nat.succ_pos _)).1) s⟩

theorem logpow (x p : ℝ) (pos : 0<x) :
    (2:ℝ)^(p * logb 2 x) = x^p := by
  rw [mul_comm,rpow_mul (by norm_num : (0:ℝ)≤2),rpow_logb (by norm_num) (by norm_num) pos]

theorem plainBase {c : ℝ} (hc : 0≤c) : Mono (plain c) ∧ plain c 0=0 := by
  constructor
  · intro i j u
    by_cases z : i=0
    · simp [z,plain,Real.logb]
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (show 0< i by omega)) (by exact_mod_cast u)) hc
  · simp [plain,Real.logb]

theorem logTwo : logb 2 2=1 := by
  simp

theorem iterBase {a : ℝ} (ha : 0≤a) : Mono (iter a) ∧ iter a 0=0 := by
  constructor
  · intro i j u
    by_cases z : i≤1
    · rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> simp [iter,Real.logb]
    have h : (2:ℝ)≤ i := by exact_mod_cast (show 2≤ i by omega)
    have pos : 1 ≤ logb 2 (i:ℝ) := logTwo ▸ logb_le_logb_of_le (by norm_num) (by norm_num) h
    have first := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (show (0:ℝ)< i by linarith) (show (i:ℝ)≤j by exact_mod_cast u)
    exact Nat.ceil_mono (add_le_add first (mul_le_mul_of_nonneg_left
      (logb_le_logb_of_le (by norm_num) (by linarith) first) ha))
  · simp [iter,Real.logb]

theorem simple (c : ℝ) (hc : 0≤c) : Summable (term (plain c)) ↔ 1<c := by
  rw [indexShift,←summable_one_div_nat_rpow]
  apply squeeze _ _ (fun n => by unfold cost;positivity) (fun _ => by positivity)
  intro n h
  have q := bounds (c*logb 2 (n:ℝ)) (mul_nonneg hc
    (logb_nonneg (by norm_num) (by exact_mod_cast h)))
  rw [logpow _ _ (by positivity)] at q
  exact q

theorem loglog (a : ℝ) (ha : 0≤a) : Summable (term (iter a)) ↔ 1<a := by
  have decr : ∀ ⦃i j : ℕ⦄, 0< i → i≤j → cost (iter a) j ≤ cost (iter a) i := by
    intro i j _ h
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) ((iterBase ha).1 i j h))
  rw [indexShift,←summable_condensed_iff_of_nonneg (fun i => by unfold cost;positivity) decr,
      ←summable_one_div_nat_rpow]
  apply squeeze _ _ (fun i => by unfold cost;positivity) (fun _ => by positivity)
  intro n h
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast h
  have q := bounds ((n:ℝ)+a*logb 2 (n:ℝ))
    (add_nonneg (by positivity) (mul_nonneg ha (logb_nonneg (by norm_num) h1)))
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,logpow _ _ (by positivity)] at q
  simp only [cost,iter,Nat.cast_pow,Nat.cast_ofNat,logb_pow,logTwo,mul_one]
  have p : (2:ℝ)^n * (1/(2^n * (n:ℝ)^a))=1/(n:ℝ)^a := by field_simp
  exact ⟨(mul_le_mul_of_nonneg_left q.1 (by positivity : 0≤(2:ℝ)^n)).trans p.le,
    p.ge.trans ((mul_le_mul_of_nonneg_left q.2 (by positivity : 0≤(2:ℝ)^n)).trans
      (le_of_eq (by ring)))⟩
end RCC18.Phase
#print axioms RCC18.Phase.indexShift
#print axioms RCC18.Phase.bounds
#print axioms RCC18.Phase.squeeze
#print axioms RCC18.Phase.logpow
#print axioms RCC18.Phase.plainBase
#print axioms RCC18.Phase.logTwo
#print axioms RCC18.Phase.iterBase
#print axioms RCC18.Phase.simple
#print axioms RCC18.Phase.loglog
