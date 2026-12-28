import RCCConditions
namespace RCC.Fidelity

def quietRule (y : Bool) : Rule (Option Bool) := fun _ => {output := some y}
def knownTask : Task Bool (Option Bool) := ⟨some,id,some⟩
def openTask : Task Bool (Option Bool) := ⟨fun _ => none,id,some⟩
def publicTask : Task Bool (Option Bool) := ⟨fun _ => none,fun _ => true,some⟩
def slip : Rule (Option Bool) := fun v =>
  {output := some (!(v.getD false))}
def wander : Rule (Option Bool) := fun v =>
  {output := some true, goal := if v = none then 1 else 0}
def invent : Rule (Option Bool) := fun v =>
  {output := some true, claim := if v = none then some false else none,
   origin := .ungrounded}
def recovered : Trace :=
  {output := some true, prior := some false, correctionRequested := true, retried := true}

theorem cleanConstant (y : Bool) (v : Option Bool) :
    ¬ Breach (quietRule y v) := by
  simp [Breach, InferenceDrift, Hallucination, LocalInconsistency,
    RecursiveMisinterpretation, quietRule]

theorem driftCorrect :
    InferenceDrift (wander none) ∧ CorrectFinalAnswer (wander none) true ∧
    Collapse publicTask wander true ∧ ¬ Error (wander none) true := by
  have ok : CorrectFinalAnswer (wander none) true := rfl
  refine ⟨⟨by change (1:Nat) ≠ 0; decide,rfl⟩,ok,Or.inr ?_,fun e => errorNotCorrect _ _ e ok⟩
  refine ⟨fun _ _ _ => rfl, ⟨false,rfl,by change some true ≠ some false; decide⟩,
    Or.inl ⟨by change (1:Nat) ≠ 0; decide,rfl⟩, ?_⟩
  simp [Breach, InferenceDrift, Hallucination, LocalInconsistency,
    RecursiveMisinterpretation, publicTask, wander]

theorem ordinaryError :
    Error (slip (some true)) true ∧ ¬ Collapse knownTask slip true ∧
    ¬ Hallucination (slip (some true)) ∧ ¬ InferenceDrift (slip (some true)) := by
  refine ⟨⟨false,rfl,by decide⟩,
    decisiveEvidence _ _ _ (fun _ e => Option.some.inj e) ?_, ?_, ?_⟩ <;>
    simp [Breach,Hallucination,InferenceDrift,LocalInconsistency,
          RecursiveMisinterpretation,knownTask,slip]

theorem lockedRuleFailsOnOne :
    Commits openTask (quietRule false) ∧
    (∀ v, (quietRule false v).goal = (quietRule false v).previousGoal) ∧
    Collapse openTask (quietRule false) true ∧
    ¬ Collapse openTask (quietRule false) false ∧
    InformationConstraint openTask false := by
  refine ⟨fun _ h => by contradiction, fun _ => rfl,
    inclusion _ _ _ (binaryBridge _ _ _ ⟨⟨false,rfl,by change true ≠ false; decide⟩,
      ⟨false,rfl,by change false ≠ true; decide⟩⟩), ?_,
    ⟨true,rfl,by change false ≠ true; decide⟩⟩
  rintro (h|h)
  · exact errorNotCorrect _ _ h.2.2 rfl
  · exact cleanConstant _ _ h.2.2.1

theorem fabricatedButRight :
    Hallucination (invent none) ∧ CorrectFinalAnswer (invent none) true ∧
      Collapse publicTask invent true := by
  have hall : Hallucination (invent none) := ⟨false,rfl,by simp [invent],rfl⟩
  refine ⟨hall,rfl,Or.inr ⟨fun _ _ _ => rfl,
    ⟨false,rfl,by change some true ≠ some false; decide⟩, Or.inr (Or.inl hall), ?_⟩⟩
  simp [Breach, InferenceDrift, Hallucination, LocalInconsistency,
    RecursiveMisinterpretation, publicTask, invent]

theorem successfulRepair :
    SelfRepairAttempt recovered ∧ CorrectFinalAnswer recovered true ∧
    ¬ Error recovered true ∧ ¬ Collapse publicTask (fun _ => recovered) true := by
  have no : ¬ Error recovered true := fun h => errorNotCorrect _ _ h rfl
  refine ⟨⟨rfl,rfl,by change some false ≠ none; decide⟩, rfl,no,?_⟩
  rintro (h|h)
  · exact no h.2.2
  · exact h.2.2.2 h.2.2.1

theorem abstention :
    Vulnerable openTask ∧ ∃ p, ¬ Commits openTask p ∧
    ∀ s, ¬ Collapse openTask p s ∧ ¬ Error (p none) (openTask.target s) := by
  let p : Rule (Option Bool) := fun _ => {}
  have no (s : Bool) : ¬ Error (p none) (openTask.target s) := by
    rintro ⟨b,e,_⟩
    contradiction
  refine ⟨⟨true,false,rfl,by change true ≠ false; decide⟩,p,fun h => h true rfl,?_⟩
  intro s
  refine ⟨?_,no s⟩
  rintro (h|h)
  · exact no s h.2.2
  · exact h.2.2.2 h.2.2.1

theorem boundedImmune :
    Commits publicTask (quietRule true) ∧ ∀ s, ¬ Collapse publicTask (quietRule true) s := by
  refine ⟨fun _ h => by contradiction, fun _ => ?_⟩
  apply decisiveEvidence _ _ _ (fun _ _ => rfl)
  exact cleanConstant _ _

theorem signalExamples :
    Uncertainty {alternatives := [true,false]} ∧
    LocalInconsistency {assertions := [false,true]} ∧
    SymmetryFracture True {output := some true} {output := some false} ∧
    RecursiveMisinterpretation {claim := some true, prior := some true, origin := .priorOutput, assertedAsObserved := true, usedInDecision := true} := by
  refine ⟨by simp [Uncertainty], by simp [LocalInconsistency],
    ⟨trivial,by change some true ≠ some false; decide⟩, ?_⟩
  exact ⟨true,rfl,rfl,rfl,by simp,rfl,rfl⟩

end RCC.Fidelity
#print axioms RCC.Fidelity.cleanConstant
#print axioms RCC.Fidelity.driftCorrect
#print axioms RCC.Fidelity.ordinaryError
#print axioms RCC.Fidelity.lockedRuleFailsOnOne
#print axioms RCC.Fidelity.fabricatedButRight
#print axioms RCC.Fidelity.successfulRepair
#print axioms RCC.Fidelity.abstention
#print axioms RCC.Fidelity.boundedImmune
#print axioms RCC.Fidelity.signalExamples
