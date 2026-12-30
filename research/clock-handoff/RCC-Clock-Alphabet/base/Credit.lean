import ExamplesRSI

/- The possible worlds now depend on the actions actually taken.
   The next regime may change only using credit already earned. -/
namespace Endo
open Drift
structure Rule where
  cap : Nat → Nat → Nat
  mono : ∀ {g h m n}, g≤h → m≤n → cap g m ≤ cap h n

variable {d : Nat} (L : Rule) (p : Policy d) (x : World d)
def budget (t : Nat) := L.cap (wins p x t) (misses p x t)
def possiblePrefix (T : Nat) := ∀ t, t<T → switches x (t+1) ≤ budget L p x t
def legal := ∀ t, switches x (t+1) ≤ budget L p x t
def grows := ∀ x, legal L p x → ∀ g,∃ t,g ≤ wins p x t
def achieves (T g : Nat) := ∀ x,legal L p x → g≤wins p x T
def invariant (P : Nat → Nat → Prop) :=
  ∀ x,legal L p x → ∀ t,P (wins p x t) (misses p x t)
def down (P : Nat → Nat → Prop) := ∀ g m n, m≤n → P g n → P g m
-- k is a candidate maximum number of switches at score g.
def barrier (d g k : Nat) := L.cap g (d*(k+1)) ≤ k
def stops (d : Nat) := ∀ g,∃ k, barrier L d g k

theorem moreMiss (i j : Nat) (h : i≤j) : misses p x i≤misses p x j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n l ih => change _ ≤ misses p x (n+1); have := outcome p x n;omega
theorem moreCredit (i j : Nat) (h : i≤j) : budget L p x i ≤ budget L p x j :=
  L.mono (up p x i j h) (moreMiss p x i j h)

theorem constantOK (j : Mode d) : legal L p (fun _ => j) := by
  intro n
  exact Nat.le_trans (constant (fun _ => 0) j (n+1)) (Nat.zero_le _)

theorem sameSwitch {y : World d} (t : Nat) (u : ∀ i,i<t → x i=y i) :
    switches x t=switches y t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [switches,switches,ih (fun i z => u i (by omega)),u (n-1) (by omega),u n (by omega)]

-- Usable for T≥1 or T=0. Feasible finite records can always continue.
def freeze (T i : Nat) := x (min i (T-1))
theorem completion (T : Nat) (h : possiblePrefix L p x T) :
    legal L p (freeze x T) ∧ ∀ i, i<T → freeze x T i=x i := by
  let y := freeze x T
  have eq (i) (v : i<T) : y i=x i := by
    unfold y freeze; rw [Nat.min_eq_left (by omega)]
  refine ⟨?_,eq⟩
  intro n
  change switches y (n+1)≤budget L p y n
  induction n with
  | zero => simp [switches]
  | succ n ih =>
    by_cases b : n+1<T
    · rw [sameSwitch y (y:=x) _ (fun i k => eq i (by omega))]
      unfold budget wins misses
      rw [prefixOnly p (y:=x) _ (fun i k => eq i (by omega))]
      exact h _ b
    · have z : y n=y (n+1) := by
        unfold y freeze
        rw [Nat.min_eq_right (by omega : T-1≤n),Nat.min_eq_right (by omega : T-1≤n+1)]
      rw [switches,Nat.add_sub_cancel,if_pos z,Nat.add_zero]
      exact Nat.le_trans ih (moreCredit L p y n (n+1) (Nat.le_succ _))

theorem limited {g k : Nat} (stop : barrier L d g k)
    (ok : legal L (track d) x) (t) (a : wins (track d) x t ≤ g) :
    switches x t ≤ k ∧ misses (track d) x t ≤ d*(k+1) := by
  have bound : switches x t ≤ k := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have b := Nat.le_trans (up (track d) x _ _ (Nat.le_succ i)) a
      have l := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (potential x i))
          (Nat.mul_le_mul_left d (Nat.add_le_add_right (ih b) 1))
      exact Nat.le_trans (ok i) (Nat.le_trans (L.mono b l) stop)
  exact ⟨bound,Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (potential x t))
      (Nat.mul_le_mul_left d (Nat.add_le_add_right bound 1))⟩

theorem reach {s k T : Nat} (z : barrier L d s k)
    (h : s+1+d*(k+1)≤T) : achieves L (track d) T (s+1) := by
  intro y w
  apply Nat.le_of_not_lt
  intro no
  have := (limited L y z w T (Nat.le_of_lt_succ no)).2
  have := total (track d) y T
  omega
theorem unbounded (u : stops L d) : grows L (track d) := by
  intro y w g
  obtain ⟨k,b⟩ := u g
  exact ⟨_,Nat.le_of_succ_le (reach L b (Nat.le_refl _) _ w)⟩
end Endo
