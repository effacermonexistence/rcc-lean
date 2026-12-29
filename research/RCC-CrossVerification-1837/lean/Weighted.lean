module
public import VerifiedRate
public import RunBound
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Cross.Run
open Finset Real
open RCC18.Time (smooth inc)
noncomputable def rootFee (g : ℕ → ℕ) (H i : ℕ) : ℝ :=
    (exit g H i : ℝ)/√((2:ℝ)^g i)
noncomputable def B (g : ℕ → ℕ) (H : ℕ) : ℝ :=
    ∑ i ∈ range (H+1), rootFee g H i

variable {g : ℕ → ℕ} {H i : ℕ}
theorem priceReal (mo : RCC16.Mono (smooth g)) (l : i≤H) :
    (price g H i : ℝ) = (2:ℝ)^smooth g H / 2^g i := by
  have hh : g i≤smooth g H := Nat.le_trans (Nat.le_add_left _ _) (mo i H l)
  rw [price,Nat.cast_pow,Nat.cast_ofNat,eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel hh]
theorem weightReal (mo : RCC16.Mono (smooth g)) (l : i≤H) :
    (weight g H i : ℝ) = (2:ℝ)^smooth g H * ∑ t ∈ range i, RCC16.term g t := by
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    rw [weight,Nat.cast_add,ih (by omega),priceReal mo l,sum_range_succ,mul_add,RCC16.term]
    ring
theorem halfCost (j : ℕ) : (2:ℝ)^(j/2) / 2^j ≤ 1/√((2:ℝ)^j) := by
  have r : (2:ℝ)^(j/2) ≤ √((2:ℝ)^j) := by
    rw [Real.le_sqrt (by positivity) (by positivity),←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg _)).trans
    (le_of_eq (Real.mul_self_sqrt (by positivity)))
theorem feePrefix (mo : RCC16.Mono (smooth g)) (l : i≤H) :
    (bill g H i : ℝ) ≤ (2:ℝ)^smooth g H * ∑ t ∈ range i, rootFee g H (t+1) := by
  induction i with
  | zero => simp [bill]
  | succ i ih =>
    rw [bill,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,priceReal mo l,
        sum_range_succ,mul_add]
    apply add_le_add (ih (by omega))
    have t := mul_le_mul_of_nonneg_left (halfCost (g (i+1)))
      (show 0 ≤ (exit g H (i+1) : ℝ)*2^smooth g H by positivity)
    unfold rootFee
    convert t using 1 <;> ring
theorem feeReal (mo : RCC16.Mono (smooth g)) (H : ℕ) :
    (bill g H H : ℝ) ≤ (2:ℝ)^smooth g H * B g H := by
  apply (feePrefix mo (Nat.le_refl _)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold B
  rw [sum_range_succ']
  exact le_add_of_nonneg_right (by unfold rootFee;positivity)

theorem rounded (K : ℕ) (k : 0<K) :
    K ≤ ⌈√(K:ℝ)⌉₊*⌈√(K:ℝ)⌉₊ ∧ (⌈√(K:ℝ)⌉₊:ℝ) ≤ 2*√(K:ℝ) := by
  have hk : (1:ℝ)≤K := by exact_mod_cast k
  have t : 1≤√(K:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)];simpa using hk
  have q := Nat.le_ceil (√(K:ℝ))
  have l := mul_self_le_mul_self (Real.sqrt_nonneg _) q
  rw [Real.mul_self_sqrt (by positivity)] at l
  exact ⟨by exact_mod_cast l,by linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (K:ℝ))]⟩

theorem uniform :
    ∃ C : ℝ, 0<C ∧ ∀ (g : ℕ → ℕ), RCC16.Mono (smooth g) → g 0=0 → ∀ H : ℕ,
      let K := RCC18.Raw.messages (inc (smooth g)) H
      (∑ i ∈ range H, RCC16.term g i) ≤ C*((K:ℝ)+√(K:ℝ)*B g H) := by
  obtain ⟨A,sep⟩ := RCC16.powerSpacing
  let c := (6*RCC16.factorC A : ℕ)
  let e := RCC16.tiny A+3
  refine ⟨(c:ℝ)+2*e,by unfold e;positivity,?_⟩
  intro g mo z H
  let K := U g H 0
  change _ ≤ _ * ((K:ℝ)+√(K:ℝ)*B g H)
  let R := ⌈√(K:ℝ)⌉₊
  have k : 0<K := RCC18.Raw.live ..
  obtain ⟨r,l⟩ := rounded K k
  have raw := discrete mo z A sep H R r
  have q : (weight g H H : ℝ) ≤ (c:ℝ)*(2^smooth g H*(K:ℝ)) + (e:ℝ)*R*(bill g H H : ℝ) := by
    unfold c e K;exact_mod_cast raw
  rw [weightReal mo (Nat.le_refl _)] at q
  have p := feeReal mo H
  have qp : 0≤B g H := by unfold B rootFee;exact sum_nonneg (fun _ _ => by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^smooth g H)
  apply q.trans
  have u : (R:ℝ)≤2*√(K:ℝ) := l
  have v := mul_le_mul (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) e)) p
    (Nat.cast_nonneg _) (by positivity)
  apply (add_le_add (le_refl _) v).trans
  have n : 0≤ (2:ℝ)^smooth g H * ((c:ℝ)*√(K:ℝ)*B g H+2*e*(K:ℝ)) := by positivity
  linarith only [n]
end Cross.Run
#print axioms Cross.Run.uniform
