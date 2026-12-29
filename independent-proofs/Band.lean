import Deadline
/- Variable radix, homogeneous per depth. Multiplicities count distinguishable
message prefixes. Avoid rational arithmetic by clearing denominators. -/
namespace RCC14.Band
open RCC14.Deadline

variable (b r : Nat → Nat)
def Positive (a : Nat → Nat) := ∀ i, 0 < a i
def Path (b r u : Nat → Nat) :=
  Positive u ∧ ∀ t, b t * u (t+1) ≤ r t * u t
def Common (b r : Nat → Nat) :=
  ∃ K, 0 < K ∧ ∀ t, population b t ∣ K * population r t

theorem prodPos (h : Positive b) (t : Nat) : 0 < population b t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih => exact Nat.mul_pos ih (h t)

theorem divisible (hb : Positive b) (hr : Positive r) (h : Common b r) :
    ∃ u, Path b r u := by
  obtain ⟨K,k,all⟩ := h
  let u t := Classical.choose (all t)
  have e (t) : K * population r t = population b t * u t := Classical.choose_spec (all t)
  refine ⟨u,?_,?_⟩
  · intro t
    have p := Nat.mul_pos k (prodPos _ hr t)
    rw [e] at p
    exact Nat.pos_of_mul_pos_left p
  · intro t
    have a := e (t+1)
    rw [population,population,←Nat.mul_assoc,e, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_comm (u t)] at a
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_eq a.symm) (prodPos _ hb _)

def gaps (b r u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => gaps b r u t + if b t * u (t+1) = r t * u t then 0 else 1

variable (u : Nat → Nat) (D : Nat)

theorem potential (flow : Path b r u)
    (bound : ∀ t, population r (t+1) ≤ D * population b t) (t : Nat) :
    D * population b t * u t + population r t * gaps b r u t ≤
      population r t * (D * u 0) := by
  induction t with
  | zero => simp [population,gaps]
  | succ t ih =>
    have a := Nat.mul_le_mul_left (r t) ih
    rw [Nat.mul_add, Nat.mul_left_comm (r t) (D * population b t),
        Nat.mul_left_comm (r t) (population r t),Nat.mul_left_comm (r t) (population r t) (D * u 0),
        ←Nat.mul_assoc (population r t),←Nat.mul_assoc (population r t)] at a
    have cap := bound t
    rw [population] at cap
    rw [population,population,←Nat.mul_assoc,Nat.mul_assoc (D*population b t),gaps,Nat.mul_add]
    split
    · rename_i eq; rw [eq,Nat.mul_zero,Nat.add_zero]; assumption
    · rename_i ne
      have e := flow.2 t
      have p := Nat.mul_le_mul_left (D * population b t)
        (show b t * u (t+1)+1 ≤ r t*u t by omega)
      rw [Nat.mul_add,Nat.mul_one] at p
      rw [Nat.mul_one]
      omega

private theorem peak (f : Nat → Nat) (x : Nat) (h : ∀ n, f n ≤ x) :
    ∃ t, ∀ n, f n ≤ f t := by
  classical
  induction x with
  | zero => exact ⟨0,fun n => Nat.le_trans (h n) (Nat.zero_le _)⟩
  | succ x ih =>
    by_cases e : ∃ n, f n = x+1
    · obtain ⟨t,eq⟩ := e
      exact ⟨t,fun n => by rw [eq];exact h n⟩
    · apply ih; intro n
      have ne : f n ≠ x+1 := fun p => e ⟨n,p⟩
      have := h n
      omega

theorem eventuallyExact (hr : Positive r) (flow : Path b r u)
    (bound : ∀ t, population r (t+1) ≤ D * population b t) :
    ∃ T, ∀ t, T ≤ t → b t * u (t+1) = r t * u t := by
  obtain ⟨T,h⟩ := peak (gaps b r u) (D*u 0) (by
    intro n
    have p := potential b r u D flow bound n
    exact Nat.le_of_mul_le_mul_left (by omega) (prodPos _ hr n))
  have plateau (m : Nat) : gaps b r u (T+m) = gaps b r u T := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have := h (T+m+1)
      change gaps b r u (T+m+1) = _
      rw [gaps] at this ⊢
      omega
  refine ⟨T,?_⟩
  intro t le
  have i := plateau (t-T)
  have j := plateau (t-T+1)
  rw [Nat.add_sub_of_le le] at i
  rw [←Nat.add_assoc,Nat.add_sub_of_le le,gaps] at j
  split at j <;> first | assumption | omega

theorem bandCriterion (hb : Positive b) (hr : Positive r)
    (bound : ∀ t, population r (t+1) ≤ D * population b t) :
    (∃ u, Path b r u) ↔ Common b r := by
  refine ⟨?_,divisible b r hb hr⟩
  rintro ⟨w,flow⟩
  obtain ⟨T,h⟩ := eventuallyExact b r w D hr flow bound
  let K := population b T * w T
  have tail (m : Nat) :
      K * population r (T+m) = population b (T+m) * (w (T+m) * population r T) := by
    induction m with
    | zero => simp [K,Nat.mul_assoc]
    | succ m ih =>
      change K * population r (T+m+1) = population b (T+m+1) * (w (T+m+1) * _)
      rw [population,population,←Nat.mul_assoc K,ih,Nat.mul_assoc,
        Nat.mul_assoc (population b (T+m)),←Nat.mul_assoc (b (T+m)),h _ (by omega)]
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  refine ⟨K,Nat.mul_pos (prodPos _ hb _) (flow.1 _),?_⟩
  intro t
  by_cases le : T ≤ t
  · have p := tail (t-T)
    rw [Nat.add_sub_of_le le] at p
    exact ⟨_,p⟩
  · have pre (m : Nat) : population b t ∣ population b (t+m) := by
      induction m with
      | zero => exact Nat.dvd_refl _
      | succ m ih => exact Nat.dvd_mul_right_of_dvd ih _
    have a := pre (T-t)
    rw [Nat.add_sub_of_le (show t ≤ T by omega)] at a
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd a _) _
end RCC14.Band

#print axioms RCC14.Band.prodPos
#print axioms RCC14.Band.divisible
#print axioms RCC14.Band.potential
#print axioms RCC14.Band.eventuallyExact
#print axioms RCC14.Band.bandCriterion
