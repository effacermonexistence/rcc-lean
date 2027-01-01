/-!
# RCC boundary proposition: a bounded Lean formalization

`observe` represents all information a predictor can lawfully use for one task,
including any available history or tool results. `answer` is the task's required
answer in a world. A predictor of type `View → Answer` is deterministic and must
answer for each view; it cannot inspect the world behind that view.

These theorems do not assert empirical failure frequency, or that every formal
or informal interpretation of RCC's four conditions supplies a conflicting pair.
-/

namespace RCC

universe u v w

def UniformlyCorrect {World : Type u} {View : Type v} {Answer : Type w}
    (observe : World → View) (answer : World → Answer) (predict : View → Answer) : Prop :=
  ∀ s, predict (observe s) = answer s

/-- Equal observations with different required answers rule out uniform correctness. -/
theorem noUniformGuarantee {World : Type u} {View : Type v} {Answer : Type w}
    (observe : World → View) (answer : World → Answer) (a b : World)
    (sameView : observe a = observe b) (differentAnswer : answer a ≠ answer b) :
    ¬ (∃ predict : View → Answer, UniformlyCorrect observe answer predict) := by
  intro h
  cases h with
  | intro predict correct =>
    apply differentAnswer
    calc
      answer a = predict (observe a) := (correct a).symm
      _ = predict (observe b) := congrArg predict sameView
      _ = answer b := correct b

/-- For a non-injective view, some Boolean task is unsolvable from the view alone.
This quantifies over possible target functions, not over tasks reachable in a
particular deployment. -/
theorem someTaskCannotBeGuaranteed {World : Type u} {View : Type v}
    (observe : World → View) (a b : World)
    (sameView : observe a = observe b) (distinct : a ≠ b) :
    ∃ answer : World → Bool,
      ¬ (∃ predict : View → Bool, UniformlyCorrect observe answer predict) := by
  classical
  let target : World → Bool := fun s => if s = a then true else false
  have reversed : b ≠ a := fun h => distinct h.symm
  refine ⟨target, noUniformGuarantee observe target a b sameView ?_⟩
  simp [target, reversed]

/-- An unrestricted correct function exists exactly when the answer is constant
on each set of worlds with the same view. A nonempty answer type lets the function
return a default on unreachable views. The converse is classical existence, not
a computable decoder or an efficiency claim. -/
theorem exactCriterion {World : Type u} {View : Type v} {Answer : Type w}
    [Nonempty Answer] (observe : World → View) (answer : World → Answer) :
    (∃ predict : View → Answer, UniformlyCorrect observe answer predict) ↔
      (∀ a b, observe a = observe b → answer a = answer b) := by
  constructor
  · intro h a b sameView
    cases h with
    | intro predict correct =>
      calc
        answer a = predict (observe a) := (correct a).symm
        _ = predict (observe b) := congrArg predict sameView
        _ = answer b := correct b
  · intro compatible
    classical
    let predict : View → Answer := fun o =>
      if h : ∃ s, observe s = o then answer (Classical.choose h)
      else Classical.choice (inferInstance : Nonempty Answer)
    refine ⟨predict, ?_⟩
    intro s
    have seen : ∃ t, observe t = observe s := ⟨s, rfl⟩
    change (if h : ∃ t, observe t = observe s then answer (Classical.choose h)
      else Classical.choice (inferInstance : Nonempty Answer)) = answer s
    rw [dif_pos seen]
    exact compatible _ _ (Classical.choose_spec seen)

section Model

structure World where
  publicBit : Bool
  hiddenInternal : Bool
  hiddenExternal : Bool

def localView (s : World) : Bool := s.publicBit

/-- Explicit toy-model definitions, not axiomatizations of all RCC terminology. -/
def HidesInternal : Prop :=
  ∃ a b : World, localView a = localView b ∧
    a.hiddenExternal = b.hiddenExternal ∧ a.hiddenInternal ≠ b.hiddenInternal

def HidesExternal : Prop :=
  ∃ a b : World, localView a = localView b ∧
    a.hiddenInternal = b.hiddenInternal ∧ a.hiddenExternal ≠ b.hiddenExternal

/-- Both hidden-state conditions hold, the predictor has one local view and must
answer, yet this task is solved exactly. Hidden information need not affect the answer. -/
theorem partialAccessCanStillBeExact :
    HidesInternal ∧ HidesExternal ∧
      (∃ predict : Bool → Bool, UniformlyCorrect localView World.publicBit predict) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨false, false, false⟩, ⟨false, true, false⟩, rfl, rfl, by decide⟩
  · exact ⟨⟨false, false, false⟩, ⟨false, false, true⟩, rfl, rfl, by decide⟩
  · exact ⟨fun x => x, fun _ => rfl⟩

/-- Keep the same world and view, but now ask for a bit the view does not reveal. -/
theorem hiddenTargetCannotBeGuaranteed :
    ¬ (∃ predict : Bool → Bool, UniformlyCorrect localView World.hiddenExternal predict) := by
  exact noUniformGuarantee localView World.hiddenExternal
    ⟨false, false, false⟩ ⟨false, false, true⟩ rfl (by decide)

end Model

end RCC

#print axioms RCC.noUniformGuarantee
#print axioms RCC.someTaskCannotBeGuaranteed
#print axioms RCC.exactCriterion
#print axioms RCC.partialAccessCanStillBeExact
#print axioms RCC.hiddenTargetCannotBeGuaranteed
