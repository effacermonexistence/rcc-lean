import Transfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Oxford
open Real
theorem convertBound
    (H : ∀ (a b : ℤ), (2 : ℚ)^a * 3^b ≠ 1 →
    -(1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ) * (1 + log (max |a| |b| : ℤ)) * (log 2 * log 3))
      < log |(2 : ℝ) ^ a * 3 ^ b - 1|) : PowerGap := by
  let C : ℝ := 1.4 * 30^5 * 2^(4.5 : ℝ) * (log 2 * log 3)
  obtain ⟨D,hD⟩ := exists_nat_gt (2*C)
  refine ⟨D,?_⟩
  intro d a hd ha g
  have hn : 3^a ≠ 2^d := by
    cases d with
    | zero => omega
    | succ d =>
      cases a with
      | zero => rw [Nat.pow_zero,Nat.pow_succ];omega
      | succ a => exact noTie d a
  have ns : 3^a < 2^d := Nat.lt_of_le_of_ne g hn
  have hQ : (3:ℚ)^a < 2^d := by exact_mod_cast ns
  have hr : (3:ℝ)^a < 2^d := by exact_mod_cast ns
  have nz : (2:ℚ)^(-(d:ℤ)) * 3^(a:ℤ) ≠ 1 := by
    rw [zpow_neg,zpow_natCast,zpow_natCast,←div_eq_inv_mul]
    exact ne_of_lt ((div_lt_one (by positivity)).mpr hQ)
  have key := H (-(d:ℤ)) (a:ℤ) nz
  have mm : max |-(d:ℤ)| |(a:ℤ)| = (d:ℤ) := by rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)];exact max_eq_left (by exact_mod_cast ha)
  rw [mm,Int.cast_natCast,zpow_neg,zpow_natCast,zpow_natCast,←div_eq_inv_mul,
    abs_of_neg (sub_neg.mpr ((div_lt_one (by positivity)).mpr hr))] at key
  let y := ((2:ℝ)^d-3^a)/2^d
  have hy : 0 < y := div_pos (sub_pos.mpr hr) (by positivity)
  have ll : -(C*(1+log d)) < log y := by
    rw [show y = -((3:ℝ)^a/2^d-1) by unfold y;field_simp;ring]
    convert key using 1
    unfold C;ring
  have h2 : (1:ℝ) ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have dl : 0 ≤ log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hl : 1+log d ≤ 2*log (2*(d:ℝ)) := by
    rw [Real.log_mul (by norm_num) (by positivity)];linarith
  have cp : 0 ≤ C := by unfold C; positivity
  have step : C*(1+log d) ≤ D*log (2*(d:ℝ)) := by
    calc
      _ ≤ C*(2*log (2*(d:ℝ))) := mul_le_mul_of_nonneg_left hl cp
      _ = 2*C*log (2*(d:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD.le (by linarith)
  have good : 1 ≤ (2*(d:ℝ))^D*y := by
    apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
    rw [Real.log_one,Real.log_mul (by positivity) hy.ne',Real.log_pow]
    linarith
  unfold y at good
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at good
  have g' : ((2^d:Nat):ℝ) ≤ (↑((2*d)^D : Nat):ℝ) * (↑(2^d-3^a : Nat):ℝ) := by
    rw [Nat.cast_sub g];push_cast;exact good
  exact_mod_cast g'
end Oxford
#print axioms Oxford.convertBound
