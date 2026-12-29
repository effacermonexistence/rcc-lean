import Delay
namespace Human.Plant
variable {S I V A O B : Type} (d : Plant S I V A O B)
-- Fix every physical transition and every exposure budget, vary the
-- uniform time deadline only. This changes the test, not the plant dynamics.
def timed (D : Nat) := {d with deadline := fun _ => D}

theorem relax {D E : Nat} (le : D ≤ E) (h : (d.timed D).control) :
    (d.timed E).control := by
  obtain ⟨p,q,g,a,r⟩ := h
  exact ⟨p,q,g,a,r.1,fun s x t k z => Nat.le_trans (r.2.1 s x t k z) le,r.2.2⟩

def peak (D : Nat) :=
  ∃ W u q v w, d.normal.Cert W u ∧
    (∀ s t, W s → d.normal.edge u s t → d.score s ≤ d.score t ∧ d.allowed s t) ∧
    (∀ s, Team.Reach W (d.react q) s → d.rules q s) ∧
    Rank W (d.react q) d.time (fun _ => D) v ∧
    Rank W (d.react q) d.exposure d.margin w

theorem optimum [Nonempty A] :
    (∀ D, ¬(d.timed D).control) ∨
    ∃ k, d.peak k ∧ (∀ j, j < k → ¬d.peak j) ∧
      ∀ D, (d.timed D).control ↔ k ≤ D := by
  classical
  by_cases h : ∀ D, ¬(d.timed D).control
  · exact Or.inl h
  right
  have takeMin : ∀ n, (d.timed n).control →
      ∃ k, (d.timed k).control ∧ ∀ j, j < k → ¬(d.timed j).control := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ok
      by_cases a : ∃ j, j < n ∧ (d.timed j).control
      · obtain ⟨j,l,g⟩ := a
        exact ih j l g
      · exact ⟨n,ok,fun j l g => a ⟨j,l,g⟩⟩
  obtain ⟨n,g⟩ := Classical.not_forall.mp h
  obtain ⟨k,a,b⟩ := takeMin n (Classical.byContradiction g)
  refine ⟨k,((d.timed k).law).mp a,?_,?_⟩
  · exact fun j l z => b j l (((d.timed j).law).mpr z)
  · intro D
    exact ⟨fun ok => Nat.le_of_not_lt fun l => b D l ok, fun l => d.relax l a⟩
end Human.Plant
