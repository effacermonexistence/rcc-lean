import Transport
namespace Replace.Swap
-- Hypothetical deployment policy: code=true is an unapproved successor format.
def approvedOnly (d : Plant UnitState (Nat × Fin 3)) :=
  ∀ s t, d.initial s → d.move s .idle t → t.code=false
theorem controlWithoutApproval : model.Control 1 0 ∧ ¬ approvedOnly model := by
  refine ⟨rotating,?_⟩
  intro h
  obtain ⟨t,e,k⟩ := enabled zero .idle true
  exact Bool.noConfusion ((h zero t rfl e).symm.trans k)
end Replace.Swap
#print axioms Replace.Swap.controlWithoutApproval
