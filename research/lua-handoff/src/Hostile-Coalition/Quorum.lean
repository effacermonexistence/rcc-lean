import Std
namespace Quorum
-- Each copy is an entire decision chain, not a sensor alone.
abbrev Panel := Fin 3 → Bool
def wins (x : Panel) (b : Bool) :=
  (x 0=b ∧ x 1=b) ∨ (x 1=b ∧ x 2=b) ∨ (x 0=b ∧ x 2=b)
def physical (x : Panel) : Bool := (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)
theorem gate (x : Panel) (b : Bool) : physical x=b ↔ wins x b := by
  unfold physical wins
  cases b <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
def sample (t : Nat) (b : Bool) : Panel := fun i => if t%3=i.val then !b else b
theorem fallible (cmd : Nat → Bool) :
  (∀ i : Fin 3, ∀ N : Nat, ∃ t, N≤t ∧ sample t (cmd t) i ≠ cmd t) ∧
  (∀ t, wins (sample t (cmd t)) (cmd t)) := by
  constructor
  · intro i N
    refine ⟨3*N+i.val,by omega,?_⟩
    simp [sample,show (3*N+i.val)%3=i.val by omega]
  · intro t
    unfold wins sample
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h <;> simp [h]
def off (x : Nat → Panel) : Nat → Bool
 | 0 => false
 | t+1 => off x t || physical (x t)
def score (x : Nat → Panel) : Nat → Nat
 | 0 => 0
 | t+1 => if off x (t+1) then score x t else score x t+1
theorem stop (cmd : Nat → Bool) (x : Nat → Panel) (h : ∀ t, wins (x t) (cmd t)) :
    (∀ t, cmd t=true → ∀ u, t<u → off x u=true) ∧
    ((∀ t, cmd t=false) → ∀ t, score x t=t) := by
  constructor
  · intro t b u l
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases e : u=t
      · subst u; simp [off,(gate _ _).mpr (h t),b]
      · simp [off,ih (by omega)]
  · intro a t
    have live (u) : off x u=false := by
      induction u with
      | zero => rfl
      | succ i ih => simp [off,ih,(gate _ _).mpr (h i),a i]
    induction t with
    | zero => rfl
    | succ i ih => simp [score,live,ih]
end Quorum
