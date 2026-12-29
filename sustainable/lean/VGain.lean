import EClasses
import VResource
namespace RCC18.Gain
open RCC18.Resource

/- n indexes actual verified completions, t indexes physical ticks.
   Hypotheses need hold only up to the achieved prefix N t. -/
def Progressive (N U e : Nat → Nat) :=
  ∀ t i, i < N t → U i + e i ≤ U (i+1)

def bill (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bill e n + e n

theorem account {N U e : Nat → Nat} (h : Progressive N U e) (t n : Nat)
    (u : n ≤ N t) : U 0 + bill e n ≤ U n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [bill,←Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) _) (h t i u)

theorem fixed (N U : Nat → Nat) (d : Nat) (h : Progressive N U (fun _ => d)) :
    ∀ t, U 0 + d*N t ≤ U (N t) := by
  have f (n : Nat) : bill (fun _ => d) n = d*n := by
    induction n with
    | zero => simp [bill]
    | succ n ih => rw [bill,ih,Nat.mul_succ]
  intro t
  rw [←f]
  exact account h t _ (Nat.le_refl _)

theorem bounded (N U : Nat → Nat) (d K : Nat) (pos : 0<d)
    (h : Progressive N U (fun _ => d)) (cap : ∀ t, U (N t) ≤ K) :
    (∀ t, N t ≤ (K-U 0)/d) ∧
    (∀ p q, Sustains N p q → p=0) := by
  have b (t : Nat) : d*N t ≤ K-U 0 := by
    have := fixed N U d h t
    have := cap t
    omega
  constructor
  · intro t
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm];exact b t
  · intro p q r
    have z := cut (K-U 0) 0 d r (by simpa using b)
    have le := Nat.mul_le_mul_right p (show 1 ≤ d from pos)
    simp only [Nat.mul_zero,Nat.one_mul] at *
    omega

/- The unit of computation is one unit of surplus utility. This is
   an explicit toy economy of improvements, not a universal price. -/
def Economy (N U : Nat → Nat) (d b : Nat) :=
  Clock N ∧ Progressive N U (fun _ => d) ∧ ∀ t, U (N t) ≤ U 0 + b*t

theorem costOfThreshold (d b p q : Nat) (pos : 0<q) :
    (∃ N U, Economy N U d b ∧ Sustains N p q) ↔ d*p ≤ q*b := by
  constructor
  · rintro ⟨N,U,⟨_,steps,cap⟩,r⟩
    apply cut 0 _ _ r
    intro t
    have := fixed N U d steps t
    have := cap t
    omega
  · intro h
    have ok := beatFits (fun _ : Unit => 0) (fun _ => b) (fun _ => d)
      0 p q pos (fun _ => h)
    refine ⟨_,fun n => d*n,⟨ok.1,?_,?_⟩,beatRate p q 0 pos⟩
    · intro t i _
      simp [Nat.mul_succ]
    · intro t
      simpa using ok.2 () t

/- Minimum multiplicative step x a/b, b positive and a>b in application.
   Cross multiplication avoids any rounding of a relative utility bound. -/
theorem compound (N U : Nat → Nat) (a b : Nat)
    (h : ∀ t i, i < N t → a*U i ≤ b*U (i+1))
    (t n : Nat) (u : n ≤ N t) : a^n*U 0 ≤ b^n*U n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      a^i*a*U 0 = a*(a^i*U 0) := by ac_rfl
      _ ≤ a*(b^i*U i) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = b^i*(a*U i) := by ac_rfl
      _ ≤ b^i*(b*U (i+1)) := Nat.mul_le_mul_left _ (h t i u)
      _ = b^i*b*U (i+1) := (Nat.mul_assoc _ _ _).symm

/- Two-coordinate Pareto progress, lifting boundedness from coordinates. -/
theorem pareto (N X Y : Nat → Nat) (B C : Nat)
    (gain : ∀ t i, i < N t → X i ≤ X (i+1) ∧ Y i ≤ Y (i+1) ∧
      (X i < X (i+1) ∨ Y i < Y (i+1)))
    (x : ∀ t, X (N t) ≤ B) (y : ∀ t, Y (N t) ≤ C) :
    (∀ t, N t ≤ (B+C)-(X 0+Y 0)) ∧ ∀ p q, Sustains N p q → p=0 := by
  have h : Progressive N (fun i => X i + Y i) (fun _ => 1) := by
    intro t i ht
    have := gain t i ht; dsimp only; omega
  simpa using bounded N _ 1 (B+C) (by decide) h (fun t => Nat.add_le_add (x t) (y t))

/- Strict but arbitrarily small steps. Represent utility n/(n+1)
   by numerator and denominator. No claim that each step costs zero. -/
theorem shrinking (n : Nat) :
    n < n+1 ∧ n*(n+2)+1 = (n+1)*(n+1) ∧ n+1 ≤ (n+1)*(n+2) := by
  refine ⟨Nat.lt_succ_self _,?_,Nat.le_mul_of_pos_right _ (by omega)⟩
  rw [Nat.succ_mul,Nat.mul_succ n (n+1)]
  omega

theorem tinyStep (k n : Nat) (h : k ≤ n) :
    k*((n+1)*(n+1) - n*(n+2)) < (n+1)*(n+2) := by
  have s := shrinking n
  rw [show (n+1)*(n+1) - n*(n+2) = 1 by omega,Nat.mul_one]
  omega

theorem flatGain (N : Nat → Nat) (k t : Nat) (h : k ≤ t) :
    k*N t ≤ t*(N t+1) := by
  rw [Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)

/- A fixed-length complete-state alphabet. The encoder need only work
   on the realized chain; it need not make transitions computable. -/
def Recorded {S : Type} (s : Nat → S) (n M : Nat) : Prop :=
  ∃ e : Fin (n+1) → Fin (2^M), ∀ i j, e i = e j → s i.val = s j.val

theorem distinct {S : Type} (s : Nat → S) (r : S → S → Prop)
    (irrefl : ∀ x, ¬ r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (n : Nat) (step : ∀ i, i<n → r (s i) (s (i+1))) :
    ∀ i j, i ≤ n → j ≤ n → s i = s j → i=j := by
  have grows (i j : Nat) (lt : i<j) (endAt : j ≤ n) : r (s i) (s j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i=j
      · subst i;exact step _ endAt
      · exact trans _ _ _ (ih (by omega) (by omega)) (step _ endAt)
  intro i j a b e
  rcases Nat.lt_trichotomy i j with h | h | h
  · have v := grows i j h b
    rw [e] at v
    exact False.elim (irrefl _ v)
  · exact h
  · have v := grows j i h a
    rw [e] at v
    exact False.elim (irrefl _ v)

theorem bitFloor {S : Type} (s : Nat → S) (n M : Nat)
    (one : ∀ i j, i ≤ n → j ≤ n → s i = s j → i=j) :
    Recorded s n M ↔ n+1 ≤ 2^M := by
  constructor
  · rintro ⟨e,h⟩
    exact RCC17.sizeBound e (fun i j eq => Fin.ext
      (one _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) (h i j eq)))
  · intro h
    exact ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩,
      fun _ _ eq => congrArg s (congrArg (fun j : Fin (2^M) => j.val) eq)⟩

theorem finiteState {S : Type} (s : Nat → S) (r : S → S → Prop)
    (irrefl : ∀ x, ¬ r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (N : Nat → Nat) (M : Nat) (step : ∀ t i, i<N t → r (s i) (s (i+1)))
    (fits : ∀ t, Recorded s (N t) M) (p q : Nat) (rate : Sustains N p q) : p=0 := by
  have bound (t : Nat) : N t+1 ≤ 2^M :=
    (bitFloor s (N t) M (distinct s r irrefl trans _ (step t))).mp (fits t)
  have h := cut (2^M) 0 1 rate (fun t => by have := bound t;omega)
  simpa using h

end RCC18.Gain

#print axioms RCC18.Gain.account
#print axioms RCC18.Gain.fixed
#print axioms RCC18.Gain.bounded
#print axioms RCC18.Gain.costOfThreshold
#print axioms RCC18.Gain.compound
#print axioms RCC18.Gain.pareto
#print axioms RCC18.Gain.shrinking
#print axioms RCC18.Gain.tinyStep
#print axioms RCC18.Gain.flatGain
#print axioms RCC18.Gain.distinct
#print axioms RCC18.Gain.bitFloor
#print axioms RCC18.Gain.finiteState
