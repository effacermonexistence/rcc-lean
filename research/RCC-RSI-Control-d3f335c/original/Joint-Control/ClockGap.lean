import Pressure

/- Integer version of a local rotation gap argument. p(t) are
normalized integer weights with a common denominator q (variable den in prose).
No analytic estimates or asymptotic assumptions are hidden in this module. -/
namespace RCC15.Clock
open RCC15.Pressure

def Run (p u f e : Nat → Nat) (den H : Nat) :=
  ∀ i, i < H → p i ≤ den ∧ den ≤ 3*p i ∧
    f i * p i = 2*p (i+1) ∧ f i*u (i+1)+e i = 2*u i ∧ e i ≤ 1

def count (e : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count e i n + e (i+n)

variable {p u f e : Nat → Nat} {den H : Nat}

theorem step (h : Run p u f e den H) (i : Nat) (l : i < H) :
    2*(p i*u i) = 2*(p (i+1)*u (i+1)) + p i * e i := by
  obtain ⟨_,_,b,d,_⟩ := h i l
  rw [Nat.mul_left_comm 2,←d,Nat.mul_add,←Nat.mul_assoc (p i),Nat.mul_comm (p i) (f i),b,
    Nat.mul_assoc]

theorem drift (h : Run p u f e den H) (i n : Nat) (le : i+n ≤ H) :
    2*(p i*u i) ≤ 2*(p (i+n)*u (i+n)) + den*n ∧
    6*(p (i+n)*u (i+n)) + den*count e i n ≤ 6*(p i*u i) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have a := step h (i+n) (by omega)
    have prev := ih (by omega)
    obtain ⟨q,r,_,_,d⟩ := h (i+n) (by omega)
    have l := Nat.mul_le_mul_right (e (i+n)) r
    rw [Nat.mul_assoc 3] at l
    have z := Nat.mul_le_mul q d
    rw [Nat.mul_one] at z
    rw [count,Nat.mul_succ,Nat.mul_add,show i+n.succ = i+n+1 by omega]
    omega

/-- When normalized weights are separated, equal large endpoints
would force more drift than the recurrence permits. -/
theorem distinct (h : Run p u f e den H) (pos : 0 < den) (i n A M : Nat)
    (le : i+n ≤ H) (gap : den ≤ A * (p i - p (i+n)) ∨ p i < p (i+n))
    (minval : M ≤ u i) (large : A*n < M) : u i ≠ u (i+n) := by
  intro eq
  have d := drift h i n le
  rw [←eq] at d
  rcases gap with g|g
  · have s := Nat.mul_le_mul_right (u i) g
    rw [Nat.mul_assoc,Nat.sub_mul] at s
    have t := Nat.mul_le_mul_left A (show p i*u i-p (i+n)*u i ≤ den*n by omega)
    rw [Nat.mul_left_comm] at t
    have m := Nat.mul_lt_mul_of_pos_left (show A*n < u i by omega) pos
    omega
  · have a := Nat.mul_lt_mul_of_pos_right g (show 0 < u i by omega)
    omega

theorem largeBlock (h : Run p u f e den H) (pos : 0 < den)
    (sample : Nat → Block) (times : List Nat) (fans : List (List Bool))
    (A M W L s w : Nat) (hw : 0 < w)
    (extract : ∀ i ∈ times, (sample i).finish = u i ∧ i ≤ H)
    (len : ∀ i ∈ times, (sample i).key.2.length = L)
    (allowed : ∀ i ∈ times, (sample i).key.1 ∈ fans)
    (lo : ∀ i ∈ times, M ≤ (sample i).finish)
    (hi : ∀ i ∈ times, (sample i).finish < 2^L)
    (ord : times.Pairwise (fun x y => x < y ∧ y ≤ x + W))
    (sep : ∀ i n, i+n ≤ H → 0 < n → n ≤ W → den ≤ A * (p i - p (i+n)) ∨ p i < p (i+n))
    (wide : A*W < M)
    (cap : 2*(fans.length*(w+1)^L) ≤ times.length*w^(L-s)) :
    times.length*s ≤ 2*sum paid ((times.map sample).map Block.key) := by
  rw [←List.length_map (f:=sample)] at cap ⊢
  apply pressure w L s hw fans (times.map sample) _ _ _ _ cap
  · exact fun x hx => by obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx; exact len _ m
  · exact fun x hx => by obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx; exact hi _ m
  · exact fun x hx => by obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx; exact allowed _ m
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ord
  intro a b ha hb rel
  have e := extract a ha
  have g := extract b hb
  rw [e.1,g.1]
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt rel.1)
  have big := lo _ ha
  rw [e.1] at big
  rw [eq]
  exact distinct h pos _ n A M (by omega) (sep _ _ (by omega) (by omega) (by omega)) big
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) wide)
end RCC15.Clock

#print axioms RCC15.Clock.step
#print axioms RCC15.Clock.drift
#print axioms RCC15.Clock.distinct
#print axioms RCC15.Clock.largeBlock
