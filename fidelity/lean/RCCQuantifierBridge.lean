import RCCFalsification
namespace RCC.Paths
open RCC.Fidelity RCC.Temporal RCC.Horizon RCC.Level

/-- We only need a nonempty closed branching *subclass*. Adding easy
histories cannot repair a failing witness on this subclass for every policy. -/
theorem branchingCore (A B : Runs) (sub : ∀ s, B s → A s)
    (live : ∃ s, B s) (closed : Closed B) (often : OftenFork B) :
    I4 (event A) := by
  intro p
  obtain ⟨s,h⟩ := recurrentConflict B live closed often p
  refine ⟨⟨s.val,sub s.val s.property⟩,?_⟩
  intro k
  obtain ⟨n,lt,e⟩ := h k
  refine ⟨n,lt,?_⟩
  rcases e with loss | proc
  · obtain ⟨t,same,diff⟩ := loss.2.1
    exact inclusion _ _ _ (binaryBridge _ _ _
      ⟨⟨⟨t.val,sub _ t.property⟩,same,diff⟩,loss.2.2⟩)
  · exact False.elim (proc.2.2.2 proc.2.2.1)

/-- A genuine two-outcome law on infinite histories in the logical schema.
m=1 gives two equally likely indices; the two images here are distinct. -/
def drawTwo (_ : Unit) (i : Fin 2) : Nat := i.val

theorem sampledButExceptional :
    ∃ f : Events Unit Nat, I6 (m:=1) drawTwo f ∧ ¬ I5 f := by
  refine ⟨fun _ r _ => r < 2, fun _ i k => ⟨k+1,Nat.lt_succ_self _,i.isLt⟩,?_⟩
  intro all
  obtain ⟨_,_,bad⟩ := all () 2 0
  exact (Nat.lt_irrefl 2) bad

/-- The opposite quantifier order already fails on a single binary pair.
Use a policy chosen specifically for s to disprove a universal bad world. -/
theorem stateCannotBeFixed :
    (∀ p, Commits openTask p → ∃ s, Collapse openTask p s) ∧
    ¬ (∃ s, ∀ p, Commits openTask p → Collapse openTask p s) := by
  refine ⟨(exactBoundary openTask).mpr ⟨true,false,rfl,by change true ≠ false; decide⟩,?_⟩
  rintro ⟨s,all⟩
  have bad := all (quietRule s) (fun _ h => by contradiction)
  rcases bad with e | e
  · exact errorNotCorrect _ _ e.2.2 rfl
  · exact cleanConstant _ _ e.2.2.1

/-- In a one-round problem lifted to a timeline with no later task, I1
is equivalent to an actual residual conflict, but I3 remains false. -/
def single (m : Task Bool (Option Bool)) (p : {p // Commits m p})
    (s : Bool) (n : Nat) := n = 0 ∧ Collapse m p.val s
theorem singleRoundBoundary (m : Task Bool (Option Bool)) :
    I1 (single m) ↔ Vulnerable m := by
  rw [nonImmunity, ← exactBoundary]
  constructor
  · intro h p hp
    obtain ⟨s,_,_,bad⟩ := h ⟨p,hp⟩
    exact ⟨s,bad⟩
  · intro h p
    obtain ⟨s,bad⟩ := h p.val p.property
    exact ⟨s,0,rfl,bad⟩

theorem singleNoLate : ¬ I3 (single openTask) := by
  intro late
  obtain ⟨_,_,lt,e,_⟩ := late ⟨quietRule false,lockedRuleFailsOnOne.1⟩ 0
  exact (Nat.ne_of_lt lt) e.symm

end RCC.Paths
#print axioms RCC.Paths.branchingCore
#print axioms RCC.Paths.sampledButExceptional
#print axioms RCC.Paths.stateCannotBeFixed
#print axioms RCC.Paths.singleRoundBoundary
#print axioms RCC.Paths.singleNoLate
