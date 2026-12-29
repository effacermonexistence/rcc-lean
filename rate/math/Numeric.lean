module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/- Isolate the one analytic input. The final build supplies this input as
   a proved declaration, not a project axiom or an admitted estimate. -/
@[expose] public section
namespace RCC16.Math
open Real
theorem dyadic
    (source : ∀ (a b : ℤ), (2 : ℚ) ^ a * 3 ^ b ≠ 1 →
    -(1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ) * (1 + log (max |a| |b| : ℤ)) * (log 2 * log 3))
      < log |(2 : ℝ) ^ a * 3 ^ b - 1|) :
    ∃ A : ℕ, ∀ s n a : ℕ, 0<s → 0<n → n≤2^(5*s) → a≤n → 3^a<2^n →
      2^n ≤ 2^(A*s)*(2^n-3^a) := by
  let d : ℝ := 1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ)
  let c := d * (log 2 * log 3)
  have h2 : 1 ≤ 2*log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : 0 < log 2 := by linarith
  have h3 : 0 < log 3 := Real.log_pos (by norm_num)
  have cp : 0 < c := by unfold c d;positivity
  obtain ⟨A,large⟩ := exists_nat_gt (7*c)
  refine ⟨A,?_⟩
  intro s n a hs hn len an pow
  have rat : (3:ℚ)^a < 2^n := by exact_mod_cast pow
  have ner : (2:ℚ)^(-(n:ℤ)) * 3^(a:ℤ) ≠ 1 := by
    rw [zpow_neg,zpow_natCast,zpow_natCast,mul_comm,←div_eq_mul_inv]
    exact ne_of_lt ((div_lt_one (by positivity)).mpr rat)
  have b := source (-(n:ℤ)) (a:ℤ) ner
  have le : (a:ℤ) ≤ (n:ℤ) := by exact_mod_cast an
  rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg n),abs_of_nonneg (Int.natCast_nonneg a),
    max_eq_left le,Int.cast_natCast,zpow_neg,zpow_natCast,zpow_natCast] at b
  have x : (3:ℝ)^a < 2^n := by exact_mod_cast pow
  have sign : (2:ℝ)^n - 3^a > 0 := sub_pos.mpr x
  have eq : |((2:ℝ)^n)⁻¹ * 3^a - 1| = (2^n-3^a)/2^n := by
    rw [mul_comm,←div_eq_mul_inv,abs_of_neg (sub_neg.mpr ((div_lt_one (by positivity)).mpr x))]
    field_simp
    <;> ring
  have hlog : log (n:ℝ) ≤ ((5:ℝ)*s)*log 2 := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have bound : (n:ℝ) ≤ 2^(5*s) := by exact_mod_cast len
    simpa only [log_pow,Nat.cast_mul,Nat.cast_ofNat] using log_le_log hn' bound
  have spos : (1:ℝ) ≤ s := by exact_mod_cast hs
  have interval : 1+log (n:ℝ) ≤ 7*((s:ℝ)*log 2) := by
    nlinarith [mul_le_mul_of_nonneg_right spos hpos.le]
  have comp : d*(1+log (n:ℝ))*(log 2 * log 3) ≤ log ((2:ℝ)^(A*s)) := by
    rw [Real.log_pow,Nat.cast_mul]
    have e := mul_le_mul_of_nonneg_left interval cp.le
    have t := mul_le_mul_of_nonneg_right large.le (show (0:ℝ) ≤ (s:ℝ)*log 2 by positivity)
    unfold c at e t
    nlinarith only [e,t]
  change -(d*(1+log (n:ℝ))*(log 2*log 3)) < _ at b
  rw [eq,log_div sign.ne' (by positivity)] at b
  have goal : (2:ℝ)^n < 2^(A*s)*(2^n-3^a) := by
    apply (Real.log_lt_log_iff (by positivity) (mul_pos (by positivity) sign)).mp
    rw [Real.log_mul (by positivity) sign.ne']
    linarith
  exact_mod_cast (show (2:ℝ)^n ≤ 2^(A*s)*((↑(2^n-3^a : ℕ):ℝ)) by
    rw [Nat.cast_sub pow.le,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    exact goal.le)
end RCC16.Math

#print axioms RCC16.Math.dyadic
