import RCCRecurrenceBridge

namespace RCC.Fidelity
open RCC.Level

/-- An independently aligned contrast trace is needed only for fracture. -/
def Signal (t other : Trace) (aligned : Prop) : Sign → Prop
  | .hallucination => Hallucination t
  | .uncertainty => Uncertainty t
  | .inconsistency => LocalInconsistency t
  | .drift => InferenceDrift t
  | .fracture => SymmetryFracture aligned t other
  | .retry => SelfRepairAttempt t
  | .recursive => RecursiveMisinterpretation t

theorem stableNoTag (j : Sign) :
    ¬ Signal (quietRule false none) (quietRule false none) True j := by
  cases j <;> simp [Signal, quietRule, Hallucination, Uncertainty,
    LocalInconsistency, InferenceDrift, SymmetryFracture, SelfRepairAttempt,
    RecursiveMisinterpretation]

/-- A fixed rule can suffer a real conflict loss without any of these
narrow logged symptoms. A taxonomy-completeness premise would be extra. -/
theorem collapseNotCoverage :
    Collapse openTask (quietRule false) true ∧
    ¬ ∃ j, Signal (quietRule false none) (quietRule false none) True j := by
  refine ⟨lockedRuleFailsOnOne.2.2.1, ?_⟩
  rintro ⟨j,h⟩
  exact stableNoTag j h

def ButFor {S V : Type} (m : Task S V) (p : Rule V) (s : S) :=
  Error (p (m.view s)) (m.target s) ∧ CorrectFinalAnswer (p (m.richer s)) (m.target s)

def receptive : Rule (Option Bool) := fun v => {output := some (v.getD false)}

theorem observationallyIdentical :
    (∀ s, receptive (openTask.view s) = quietRule false (openTask.view s)) ∧
    ButFor openTask receptive true ∧ ¬ ButFor openTask (quietRule false) true := by
  refine ⟨fun _ => rfl, ⟨⟨false,rfl,by change false ≠ true; decide⟩,rfl⟩, ?_⟩
  intro h
  have eq : some false = some true := h.2
  contradiction

theorem causalVersionFails :
    Vulnerable openTask ∧ Commits openTask (quietRule false) ∧
    ¬ ∃ s, ButFor openTask (quietRule false) s := by
  refine ⟨⟨true,false,rfl,by change true ≠ false; decide⟩,lockedRuleFailsOnOne.1,?_⟩
  rintro ⟨_,e,ok⟩
  exact errorNotCorrect _ _ e ok

/-- Sufficient extra premise if a causal reading is demanded: the fixed
controller actually answers both refined inputs correctly. -/
theorem responsivePair {S V : Type} (m : Task S V) (p : Rule V) (a b : S)
    (same : m.view a = m.view b) (diff : m.target a ≠ m.target b)
    (forced : (p (m.view a)).output ≠ none)
    (betterA : CorrectFinalAnswer (p (m.richer a)) (m.target a))
    (betterB : CorrectFinalAnswer (p (m.richer b)) (m.target b)) :
    (ButFor m p a ∧ Collapse m p a) ∨ (ButFor m p b ∧ Collapse m p b) := by
  rcases pairError m p a b same diff forced with e | e
  · exact Or.inl ⟨⟨e,betterA⟩,inclusion _ _ _ (binaryBridge _ _ _ ⟨⟨b,same,diff⟩,e⟩)⟩
  · exact Or.inr ⟨⟨e,betterB⟩,inclusion _ _ _ (binaryBridge _ _ _ ⟨⟨a,same.symm,Ne.symm diff⟩,e⟩)⟩

/-- A policy cannot soundly certify immunity when a compatible event refutes it.
The predicate representing certification is separate from correctness. -/
theorem soundCertificateBlocked {S V : Type} (m : Task S V) (p : Rule V)
    (cert : V → Prop) (sound : ∀ s, cert (m.view s) → ¬ Collapse m p s)
    (a b : S) (same : m.view a = m.view b) (diff : m.target a ≠ m.target b)
    (forced : (p (m.view a)).output ≠ none) : ¬ cert (m.view a) := by
  intro accepts
  rcases pairCollapse m p a b same diff forced with h|h
  · exact sound a accepts h
  · exact sound b (same ▸ accepts) h

/-- Protocol-selection quantifier check. Each fixed pre-question view
misses a distinction. A different sensor for each question is sufficient. -/
def readFeature (q : Bool) (s : Bool × Bool) := if q then s.1 else s.2
theorem questionDependent :
    (∀ q, RCC.Audit.NoDecoder (readFeature q)) ∧
    RCC.FamilyGuarantee readFeature readFeature := by
  refine ⟨?_, ⟨fun _ b => b,fun _ _ => rfl⟩⟩
  intro q
  cases q
  · exact RCC.Audit.hidden_noDecoder _ Prod.fst
      ⟨(false,false),(true,false),rfl,by decide⟩
  · exact RCC.Audit.hidden_noDecoder _ Prod.snd
      ⟨(false,false),(false,true),rfl,by decide⟩

end RCC.Fidelity
#print axioms RCC.Fidelity.stableNoTag
#print axioms RCC.Fidelity.collapseNotCoverage
#print axioms RCC.Fidelity.observationallyIdentical
#print axioms RCC.Fidelity.causalVersionFails
#print axioms RCC.Fidelity.responsivePair
#print axioms RCC.Fidelity.soundCertificateBlocked
#print axioms RCC.Fidelity.questionDependent
