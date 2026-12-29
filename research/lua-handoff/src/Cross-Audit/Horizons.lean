import Trade
namespace Horizons
-- Finite candidate library. Each candidate has a fixed meaning for all horizons.
theorem uniform {C : Type} (l : List C) (ok : C → Nat → Prop) :
    (∀ n, ∃ c ∈ l, ∀ i, i<n → ok c i) ↔ ∃ c ∈ l, ∀ i, ok c i := by
  classical
  constructor
  · induction l with
    | nil => intro h; obtain ⟨_,e,_⟩ := h 0; cases e
    | cons c l ih =>
      intro h
      by_cases all : ∀ i, ok c i
      · exact ⟨c,by simp,all⟩
      obtain ⟨k,bad⟩ := Classical.not_forall.mp all
      have tail : ∀ n, ∃ d ∈ l, ∀ i, i<n → ok d i := by
        intro n
        obtain ⟨d,j,t⟩ := h (n+k+1)
        rcases List.mem_cons.mp j with rfl|v
        · exact False.elim (bad (t k (by omega)))
        exact ⟨d,v,fun i m => t i (by omega)⟩
      obtain ⟨d,a,b⟩ := ih tail
      exact ⟨d,List.mem_cons_of_mem _ a,b⟩
  · rintro ⟨c,a,b⟩ n;exact ⟨c,a,fun i _ => b i⟩

theorem staticLibrary {C : Type} (d : Mutable.Layout C) (catalog : List (List C)) :
    (∀ n, ∃ l ∈ catalog, ∀ i, i<n →
       (∃ j ∈ l,d.sees j i) ∧ (d.leak i → ∃ j ∈ l,d.blocks j i)) ↔
    ∃ l ∈ catalog, (Mutable.pub d l).possible Mutable.target 1 0 := by
  rw [uniform catalog (fun l i =>
      (∃ j ∈ l,d.sees j i) ∧ (d.leak i → ∃ j ∈ l,d.blocks j i))]
  simp only [Mutable.exact,Mutable.covered]

-- For arbitrary allowed correlations split the access obligations by fault history.
variable {I C F : Type}
def allFaults (need : I → F → Prop) (hit : C → I → F → Prop) (l : List C) :=
  ∀ i f, need i f → ∃ c ∈ l, hit c i f
theorem escape (need : I → F → Prop) (hit : C → I → F → Prop) (l : List C) :
    ¬allFaults need hit l ↔ ∃ i f, need i f ∧ ∀ c ∈ l, ¬hit c i f := by
  classical
  simp [allFaults]
-- No permanent individual, and even a simultaneous loss on every odd step.
def alive (i : Fin 2) (t : Nat) := t%4 = 2*i.val
theorem rotate :
    (∀ i : Fin 2, ∃ t, ¬alive i t) ∧
    (∀ t, ∃ u, t ≤ u ∧ u < t+2 ∧ ∃ i, alive i u) ∧
    (∀ t, t%2=1 → ∀ i, ¬alive i t) := by
  unfold alive
  refine ⟨fun i => ⟨1,by omega⟩,?_,fun t h i => by omega⟩
  intro t
  let u := t+t%2
  refine ⟨u,by unfold u;omega,by unfold u;omega,⟨u%4/2,by omega⟩,?_⟩
  change u%4=2*(u%4/2)
  unfold u;omega
end Horizons
