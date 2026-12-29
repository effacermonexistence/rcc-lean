module
public import RateCore
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RCC16
open Finset
noncomputable def term (g : Stream) (i : Nat) : ℝ := 1 / (2:ℝ)^g (i+1)

theorem clear (g : Stream) (m : Mono g) (H n : Nat) (le : n ≤ H) :
    (mass g H n : ℝ) = (2:ℝ)^g H * ∑ i ∈ range n, term g i := by
  induction n with
  | zero => simp [mass]
  | succ i ih =>
    have t : (2:ℝ)^(g H-g (i+1)) * 2^g (i+1) = 2^g H := by
      rw [←pow_add,Nat.sub_add_cancel (m _ _ le)]
    rw [mass,Nat.cast_add,ih (by omega),Finset.sum_range_succ,mul_add]
    congr 1
    simp only [q,Nat.cast_pow,Nat.cast_ofNat,term,mul_one_div]
    exact (eq_div_iff (by positivity)).mpr t

theorem sumIff (g : Stream) (m : Mono g) :
    (∃ B : Nat, ∀ H : Nat, mass g H H ≤ B*2^g H) ↔ Summable (term g) := by
  have pos (i : Nat) : 0 ≤ term g i := by unfold term;positivity
  constructor
  · rintro ⟨B,h⟩
    apply summable_of_sum_range_le (c:=(B : ℝ)) pos
    intro n
    have t : (mass g n n : ℝ) ≤ (B : ℝ)*2^g n := by exact_mod_cast h n
    rw [clear g m _ _ (le_refl _), mul_comm (B:ℝ)] at t
    exact le_of_mul_le_mul_left t (by positivity)
  · intro h
    obtain ⟨B,p⟩ := exists_nat_gt (∑' i, term g i)
    refine ⟨B, fun n => ?_⟩
    have s := (h.sum_le_tsum (range n) (fun i _ => pos i)).trans p.le
    have v := mul_le_mul_of_nonneg_left s (show 0 ≤ (2:ℝ)^g n by positivity)
    rw [←clear g m n n (le_refl _),mul_comm _ (B:ℝ)] at v
    exact_mod_cast v

theorem sandwich (valid : Rate) :
    ∃ c : ℕ, 0<c ∧ ∀ g : Stream, Mono g → g 0=0 → ∀ H : Nat,
    (messages g H : ℝ) ≤ 1 + ∑ i ∈ range H, term g i ∧
    1 + ∑ i ∈ range H, term g i ≤ c * (messages g H : ℝ) := by
  obtain ⟨c,pos,h⟩ := valid
  refine ⟨c,pos,?_⟩
  intro g m z H
  have e : ((bill g H):ℝ) = 2^g H * (1 + ∑ i ∈ range H, term g i) := by
    simp [bill,clear g m H H (le_refl _),mul_add]
  have s : (2:ℝ)^g H * (messages g H : ℝ) ≤ bill g H := by exact_mod_cast (h g m z H).1
  have t : (bill g H : ℝ) ≤ (c:ℝ)*(2^g H * (messages g H : ℝ)) := by exact_mod_cast (h g m z H).2
  rw [e] at s
  rw [e,mul_left_comm (c:ℝ)] at t
  exact ⟨le_of_mul_le_mul_left s (by positivity),le_of_mul_le_mul_left t (by positivity)⟩
end RCC16
#print axioms RCC16.sandwich
#print axioms RCC16.sumIff
