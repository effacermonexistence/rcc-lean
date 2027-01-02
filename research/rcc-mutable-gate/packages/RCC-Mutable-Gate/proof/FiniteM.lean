import TransportM

namespace Mutable
open Blueprint Inverse
variable {S W I R A J : Type} (D : Plant S W I R A J) (P : Pool I)
variable (states : List S)

theorem cardinal (X : S → Prop) : count states X ≤ states.length := by
  induction states with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    rw [Inverse.cut (List.Perm.refl _) X,List.length_cons]
    have := atMost X i
    omega

theorem dropOne (X Y : S → Prop) (inc : ∀ x, Y x → X x)
    (k : ∃ x ∈ states, X x ∧ ¬Y x) : count states Y < count states X := by
  classical
  induction states with
  | nil => simp at k
  | cons i t ih =>
    rw [Inverse.cut (List.Perm.refl _) Y,Inverse.cut (List.Perm.refl _) X]
    obtain ⟨x,u,a,b⟩ := k
    rcases List.mem_cons.mp u with rfl|v
    · have eq : ∀ j ∈ t, Y j → X j := fun j _ => inc j
      have s := Depth.monoCount eq
      rw [hit a,fail b];omega
    have e := ih ⟨x,v,a,b⟩
    by_cases y : Y i
    · rw [hit y,hit (inc i y)];omega
    rw [fail y];omega

theorem finiteKernel (all : ∀ x, x ∈ states) (s : S) :
    kernel D P s ↔ horizon D P states.length s := by
  classical
  have dich (n : Nat) : (∃ j, j ≤ n ∧ ∀ x, horizon D P j x → horizon D P (j+1) x) ∨
      count states (horizon D P (n+1)) + (n+1) ≤ states.length := by
    induction n with
    | zero =>
      by_cases h : ∀ x, horizon D P 0 x → horizon D P 1 x
      · exact .inl ⟨0,Nat.le_refl _,h⟩
      have miss : ∃ x ∈ states, horizon D P 0 x ∧ ¬ horizon D P 1 x := by
        apply Classical.byContradiction
        intro k
        exact h fun x e => Classical.byContradiction fun b => k ⟨x,all x,e,b⟩
      have := dropOne states _ _ (downward D P 0) miss
      have := Nat.le_trans this (cardinal states (horizon D P 0))
      exact .inr this
    | succ n ih =>
      rcases ih with ⟨j,u,e⟩|v
      · exact .inl ⟨j,by omega,e⟩
      by_cases h : ∀ x, horizon D P (n+1) x → horizon D P (n+2) x
      · exact .inl ⟨n+1,Nat.le_refl _,h⟩
      have miss : ∃ x ∈ states, horizon D P (n+1) x ∧ ¬ horizon D P (n+2) x := by
        apply Classical.byContradiction
        intro k
        exact h fun x e => Classical.byContradiction fun b => k ⟨x,all x,e,b⟩
      have := dropOne states _ _ (downward D P (n+1)) miss
      right;omega
  have earlier (m k : Nat) (e : k≤m) : horizon D P m s → horizon D P k s := by
    induction m generalizing k with
    | zero => have : k=0 := by omega
              subst k;exact id
    | succ m ih =>
      by_cases q : k=m+1
      · subst k;exact id
      exact fun v => ih k (by omega) (downward D P m s v)
  refine ⟨boundedTest D P _ s,?_⟩
  intro v
  rcases dich states.length with ⟨j,u,e⟩|bad
  · exact (stable D P j e s).mpr (earlier _ _ u v)
  omega

-- A failed finite test has a counter-strategy in the bounded observation game.
theorem finiteLoss [Inhabited A] (all : ∀ x, x ∈ states) (s : S) :
    (¬kernel D P s) ↔
      deny (game D (horizon D P states.length) P) (D.budget s) (root D s) P := by
  rw [dual,←semantics]
  change (¬kernel D P s) ↔ ¬horizon D P (states.length+1) s
  exact not_congr ⟨boundedTest D P _ s,fun e =>
    (finiteKernel D P states all s).mpr (downward D P _ s e)⟩
end Mutable
