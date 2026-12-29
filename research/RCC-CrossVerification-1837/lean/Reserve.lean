module
public import Bridge
public import Series
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Cross.Analytic
open Cross.Stream
open Finset
open RCC14.Deadline (width)

noncomputable def price (d : ℕ → ℕ) (i : ℕ) := (width (i+1) : ℝ) / 2^d (i+1)
variable (d : ℕ → ℕ) (md : RCC16.Mono d) (z : d 0=0)
variable (N K : ℕ) (np : 0<N) (kp : 0<K)
include z
theorem radix (i : ℕ) : (machine d md N K np kp).D i=2^(d i) := by
  change 2^(d i-d 0)=_
  rw [z,Nat.sub_zero]
omit z in
theorem clear (i : ℕ) :
    ((machine d md N K np kp).F i : ℝ) =
      (N : ℝ) * (2:ℝ)^(d i) * ∑ j ∈ range i, price d j := by
  induction i with
  | zero => simp [Wire.System.F]
  | succ i ih =>
    let s := machine d md N K np kp
    have e : s.P (i+1)=N*width (i+1) := congrArg (N*·) (tree (i+1))
    have t : s.r.n i (i+1)=2^(d (i+1)-d i) := rfl
    have split : (2:ℝ)^d i * 2^(d (i+1)-d i) = 2^(d (i+1)) := by
      rw [←pow_add,Nat.add_sub_cancel' (md _ _ (Nat.le_succ _))]
    change (s.F (i+1) : ℝ) = _
    rw [Wire.System.F,Nat.cast_add,Nat.cast_mul,show (s.F i : ℝ)=_ from ih,t,e,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_range_succ,price,mul_add]
    congr 1
    · rw [←split];ring
    · field_simp

theorem exactReserve :
    (machine d md N K np kp).reserve ↔
    ∀ n, (N:ℝ)*(∑ i ∈ range n, price d i) + 1 ≤ (N:ℝ)*K := by
  let s := machine d md N K np kp
  rw [Wire.System.reserveIff]
  apply forall_congr'
  intro n
  have me : s.mass n n=s.F n := by
    rw [s.massEq n n (by omega),s.r.one,Nat.mul_one]
  change s.mass n n+s.D n ≤ N*K*s.D n ↔ _
  rw [me,show s.D n=2^d n from radix d md z N K np kp n]
  have pos : (0:ℝ)<2^d n := by positivity
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (s.F n : ℝ) = _ from clear d md N K np kp n]
  conv_rhs => rw [←mul_le_mul_iff_left₀ pos]
  ring_nf

omit z in
theorem positiveN {η : ℝ} (ep : 0<η) : 0<⌈1/η⌉₊ := by
  have h := Nat.le_ceil (1/η)
  exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<1/η) h)
theorem budget {η S : ℝ} (ep : 0<η) (sum : HasSum (price d) S)
    (cut : S+η≤(K:ℝ)) :
    (machine d md ⌈1/η⌉₊ K (positiveN ep) kp).reserve := by
  apply (exactReserve d md z _ _ _ _).mpr
  intro n
  have cost := sum.summable.sum_le_tsum (range n) (fun i _ => by unfold price;positivity)
  rw [sum.tsum_eq] at cost
  have ceil := (div_le_iff₀ ep).mp (Nat.le_ceil (1/η))
  have room := mul_le_mul_of_nonneg_left (add_le_add_left cost η) (Nat.cast_nonneg (α:=ℝ) ⌈1/η⌉₊)
  have paid := mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α:=ℝ) ⌈1/η⌉₊)
  linarith

theorem original {η S : ℝ} (ep : 0<η) (sum : HasSum (price d) S) (cut : S+η<(K:ℝ)) :
    let m := machine d md ⌈1/η⌉₊ K (positiveN ep) kp
    ∃ cap : m.reserve,
     (∀ h, RCC18.Raw.Timely id (fun x : RCC17.Path => header m cap (liftPath x))
             (fun x : RCC17.Path => send m cap (liftPath x)) h) ∧
     (∀ x : Digits m.t, receive m cap (header m cap x).val (send m cap x) = x) ∧
     (∀ n x y, (∀ i, i<m.cut cap (owner m cap n+2) → x i=y i) →
       send m cap x n = send m cap y n) := by
  let m := machine d md ⌈1/η⌉₊ K (positiveN ep) kp
  have c : m.reserve := budget d md z _ kp ep sum cut.le
  exact ⟨c,toRCC d md _ _ _ _ c,roundtrip m c,fun n x y => query m c x y n⟩
end Cross.Analytic
#print axioms Cross.Analytic.exactReserve
#print axioms Cross.Analytic.budget
#print axioms Cross.Analytic.original
