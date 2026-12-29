import Waterfall
import Lattice
/- The initial-value question in Nairne, Geom. Dedicata, §3, p. 8.
We allow arbitrary streams of positive ratios. -/
namespace RCC15.Seed
open RCC15.Round RCC15.Grid RCC14.Deadline RCC14.Band

def iterate (p q : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => bump (iterate p q x n) (p n,q n)

def Bounded (s : Nat → Nat) := ∃ M, ∀ n, s n ≤ M

theorem one (p q : Nat → Nat) (n : Nat) : iterate p q 1 n = Greedy p q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih];rfl

theorem compare (p q : Nat → Nat) (hq : Positive q) (x y k : Nat) (a : x ≤ k*y)
    (n : Nat) : iterate p q x n ≤ k*iterate p q y n := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [iterate,iterate]
    generalize iterate p q x n = u at *
    generalize iterate p q y n = v at *
    have le := Nat.mul_le_mul_left (p n) ih
    have done := (bumpIff (p n,q n) (hq n) v _).mp (Nat.le_refl _)
    apply (bumpIff _ (hq n) _ _).mpr
    change p n*u ≤ q n*(k*bump v (p n,q n))
    rw [Nat.mul_left_comm (p n) k] at le
    rw [Nat.mul_left_comm (q n) k]
    exact Nat.le_trans le (Nat.mul_le_mul_left _ done)

theorem sandwich (p q : Nat → Nat) (hq : Positive q) (x : Nat) (hx : 0 < x)
    (n : Nat) : iterate p q 1 n ≤ iterate p q x n ∧
    iterate p q x n ≤ x*iterate p q 1 n := by
  have a := compare p q hq 1 x 1 (by simpa) n
  exact ⟨by simpa using a,compare p q hq x 1 x (by simp) n⟩

theorem initialValue (p q : Nat → Nat) (hq : Positive q) (x : Nat) (hx : 0 < x) :
    Bounded (iterate p q x) ↔ Bounded (iterate p q 1) := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,fun i => Nat.le_trans (sandwich p q hq x hx i).1 (h i)⟩
  · rintro ⟨m,h⟩
    exact ⟨x*m,fun i => Nat.le_trans (sandwich p q hq x hx i).2 (Nat.mul_le_mul_left _ (h i))⟩

theorem zeroException : Bounded (iterate (fun _ => 2) (fun _ => 1) 0) ∧
    ¬ Bounded (iterate (fun _ => 2) (fun _ => 1) 1) := by
  have e (x n : Nat) : iterate (fun _ => 2) (fun _ => 1) x n = 2^n*x := by
    induction n with
    | zero => simp [iterate]
    | succ n ih => rw [iterate,ih,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc];simp [bump,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  constructor
  · exact ⟨0,fun n => by simp [e]⟩
  · rintro ⟨m,h⟩
    have t := h m
    rw [e, Nat.mul_one] at t
    exact Nat.not_lt_of_le t Nat.lt_two_pow_self

theorem bandWaterfall (b r : Nat → Nat) (hb : Positive b) (hr : Positive r)
    (D M : Nat) (band : ∀ n, population r (n+1) ≤ D * population b n)
    (upper : ∀ n, population b n ≤ M * population r n)
    (x : Nat) (hx : 0 < x) :
    Bounded (iterate r b x) ↔ Common b r := by
  rw [initialValue _ _ hb _ hx,←floorCriterion _ _ D hb hr band,forwardIff _ _ D hb hr band]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨M*k,fun n => ?_⟩
    have p := Nat.mul_le_mul (upper n) (h n)
    rw [one, Nat.mul_right_comm M] at p
    exact p
  · rintro ⟨k,h⟩
    refine ⟨D*k,fun n => ?_⟩
    rw [one]
    have c := band n
    rw [population] at c
    have u := Nat.mul_le_mul_left (population r n) (hr n)
    have l : population r n ≤ D*population b n := by omega
    have z := Nat.mul_le_mul_right (Greedy r b n) l
    rw [Nat.mul_assoc D] at z
    have v := Nat.le_trans z (Nat.mul_le_mul_left D (h n))
    rw [←Nat.mul_assoc D, Nat.mul_comm (D*k)] at v
    have pos (i : Nat) : 0 < population r i := by
      induction i with
      | zero => exact Nat.zero_lt_one
      | succ t ih => exact Nat.mul_pos ih (hr t)
    exact Nat.le_of_mul_le_mul_left v (pos n)
end RCC15.Seed

#print axioms RCC15.Seed.one
#print axioms RCC15.Seed.compare
#print axioms RCC15.Seed.sandwich
#print axioms RCC15.Seed.initialValue
#print axioms RCC15.Seed.zeroException
#print axioms RCC15.Seed.bandWaterfall
