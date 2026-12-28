import RCCBoundary

/-!
# Scope of the RCC boundary claim

The family is indexed by the questions actually allowed, not by every imaginable
predicate. The view may vary with the question. The policy sees the question
and the corresponding view. It has to answer, and may not inspect the world.
-/
namespace RCC
universe u v w x

def FamilyGuarantee {World : Type u} {View : Type v} {Answer : Type w} {Q : Type x}
    (observe : Q → World → View) (answer : Q → World → Answer) : Prop :=
  ∃ solve : Q → View → Answer, ∀ q s, solve q (observe q s) = answer q s

/-- An exact characterization over the admitted questions. The value of a
question can be determined iff it is constant within every one of that
question's observational equivalence classes. -/
theorem familyCriterion {World : Type u} {View : Type v} {Answer : Type w} {Q : Type x}
    [Nonempty Answer] (observe : Q → World → View) (answer : Q → World → Answer) :
    FamilyGuarantee observe answer ↔
      (∀ q a b, observe q a = observe q b → answer q a = answer q b) := by
  constructor
  · intro h q
    obtain ⟨solve, correct⟩ := h
    exact (exactCriterion (observe q) (answer q)).mp ⟨solve q, correct q⟩
  · intro h
    have perQuestion : ∀ q, ∃ f, UniformlyCorrect (observe q) (answer q) f :=
      fun q => (exactCriterion (observe q) (answer q)).mpr (h q)
    exact ⟨fun q => Classical.choose (perQuestion q),
      fun q => Classical.choose_spec (perQuestion q)⟩

/-- One sufficient bridge for a fixed observation function: allowed questions
separate all distinct worlds. No assumption that this is true in a deployment.
It is stronger than necessary; one answer-relevant collision already suffices. -/
theorem separatingFamilyBarrier {World : Type u} {View : Type v} {Answer : Type w}
    {Q : Type x} (observe : World → View) (answer : Q → World → Answer)
    (blind : ∃ a b, observe a = observe b ∧ a ≠ b)
    (separates : ∀ a b, a ≠ b → ∃ q, answer q a ≠ answer q b) :
    ¬ FamilyGuarantee (fun _ => observe) answer := by
  intro h
  obtain ⟨a, b, same, ne⟩ := blind
  obtain ⟨q, diff⟩ := separates a b ne
  obtain ⟨solve, correct⟩ := h
  exact noUniformGuarantee observe (answer q) a b same diff ⟨solve q, correct q⟩

/-- A genuinely plural task set: ask either for the public bit or its negation.
Hidden internal and external state persist, but every admitted question is solvable. -/
theorem restrictedFamilyExact :
    HidesInternal ∧ HidesExternal ∧
      FamilyGuarantee (fun _ : Bool => localView)
        (fun q s => if q then s.publicBit else !(s.publicBit)) := by
  obtain ⟨hi, he, _⟩ := partialAccessCanStillBeExact
  exact ⟨hi, he, fun q b => if q then b else !b, fun _ _ => rfl⟩

/-- No self-check or verifier restricted to the same view can both be sound
on every world and commit to an answer on the ambiguous view. This is local:
it need not abstain on any other view. -/
theorem soundGateMustHold {World : Type u} {View : Type v} {Answer : Type w}
    (observe : World → View) (answer : World → Answer) (a b : World)
    (same : observe a = observe b) (diff : answer a ≠ answer b)
    (gate : View → Option Answer)
    (sound : ∀ s y, gate (observe s) = some y → y = answer s) :
    gate (observe a) = none := by
  cases hg : gate (observe a) with
  | none => rfl
  | some y =>
    have hb : gate (observe b) = some y := (congrArg gate same).symm.trans hg
    exact False.elim (diff ((sound a y hg).symm.trans (sound b y hb)))

end RCC

#print axioms RCC.familyCriterion
#print axioms RCC.separatingFamilyBarrier
#print axioms RCC.restrictedFamilyExact
#print axioms RCC.soundGateMustHold
