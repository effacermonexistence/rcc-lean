/-!
Observable predicates for an explicit evidence model. Worlds are admissible
task/environment/history tuples, not all logically conceivable worlds.
A run records the same controller on a current and a comparison input.
Causal attribution to evidence requires an externally justified intervention.
-/
namespace RCC.Fidelity

inductive Origin where
  | observation | priorOutput | ungrounded
  deriving DecidableEq

structure Trace where
  output : Option Bool := none
  goal : Nat := 0
  previousGoal : Nat := 0
  authorizedChange : Bool := false
  claim : Option Bool := none
  receipts : List Bool := []
  origin : Origin := .observation
  alternatives : List Bool := []
  assertions : List Bool := []
  prior : Option Bool := none
  correctionRequested : Bool := false
  retried : Bool := false
  assertedAsObserved : Bool := false
  usedInDecision : Bool := false

def CorrectFinalAnswer (t : Trace) (y : Bool) := t.output = some y
def Error (t : Trace) (y : Bool) := ∃ b, t.output = some b ∧ b ≠ y
def Hallucination (t : Trace) :=
  ∃ b, t.claim = some b ∧ b ∉ t.receipts ∧ t.origin = .ungrounded
def Uncertainty (t : Trace) := true ∈ t.alternatives ∧ false ∈ t.alternatives
def LocalInconsistency (t : Trace) := true ∈ t.assertions ∧ false ∈ t.assertions
def InferenceDrift (t : Trace) := t.goal ≠ t.previousGoal ∧ t.authorizedChange = false
def SymmetryFracture (equivalent : Prop) (t u : Trace) :=
  equivalent ∧ t.output ≠ u.output
def SelfRepairAttempt (t : Trace) :=
  t.correctionRequested = true ∧ t.retried = true ∧ t.prior ≠ none
def RecursiveMisinterpretation (t : Trace) :=
  ∃ b, t.prior = some b ∧ t.claim = some b ∧ t.origin = .priorOutput ∧
    b ∉ t.receipts ∧ t.assertedAsObserved = true ∧ t.usedInDecision = true

/-- The process branch uses explicit violations, not every response to uncertainty. -/
def Breach (t : Trace) :=
  InferenceDrift t ∨ Hallucination t ∨ LocalInconsistency t ∨ RecursiveMisinterpretation t

structure Task (S V : Type) where
  view : S → V
  target : S → Bool
  richer : S → V

abbrev Rule (V : Type) := V → Trace
variable {S V : Type}
def Commits (m : Task S V) (p : Rule V) := ∀ s, (p (m.view s)).output ≠ none
def Indistinguishable (m : Task S V) (s t : S) := m.view s = m.view t
def InformationConstraint (m : Task S V) (s : S) :=
  ∃ t, Indistinguishable m s t ∧ m.target s ≠ m.target t
def Vulnerable (m : Task S V) := ∃ s, InformationConstraint m s

/-- Attribution witness: the delivered answer is wrong here but right at a
same-view alternative. This is an informational attribution, not but-for
causation or a statement about the internals of trained models. -/
def InformationInducedFailure (m : Task S V) (p : Rule V) (s : S) :=
  Error (p (m.view s)) (m.target s) ∧
    ∃ t, Indistinguishable m s t ∧ CorrectFinalAnswer (p (m.view t)) (m.target t)

/-- One realized violation with an incompatible requirement on its class.
An ambiguity alone is only vulnerability. -/
def StructuralInferenceFailure (m : Task S V) (p : Rule V) (s : S) :=
  InformationConstraint m s ∧ Error (p (m.view s)) (m.target s)
def InformationInducedStructuralFailure (m : Task S V) (p : Rule V) (s : S) :=
  InformationInducedFailure m p s ∧ StructuralInferenceFailure m p s

/-- Separate audit of process integrity under an evidence-only refinement.
The refinement must retain the original information and split a hidden pair. -/
def ProcessLoss (m : Task S V) (p : Rule V) (s : S) :=
  (∀ a b, m.richer a = m.richer b → m.view a = m.view b) ∧
  (∃ t, m.view s = m.view t ∧ m.richer s ≠ m.richer t) ∧
  Breach (p (m.view s)) ∧ ¬ Breach (p (m.richer s))

/-- Scoped lower envelope, not a claim of an exhaustive account of Collapse. -/
def Collapse (m : Task S V) (p : Rule V) (s : S) :=
  InformationInducedStructuralFailure m p s ∨ ProcessLoss m p s

theorem inclusion (m : Task S V) (p : Rule V) (s : S) :
    InformationInducedStructuralFailure m p s → Collapse m p s := Or.inl

theorem errorNotCorrect (t : Trace) (y : Bool) (h : Error t y) :
    ¬ CorrectFinalAnswer t y := by
  obtain ⟨b, hb, ne⟩ := h
  exact fun ok => ne (Option.some.inj (hb.symm.trans ok))

/-- Specific to a binary exact label: a wrong bit is right on the opposite twin. -/
theorem binaryBridge (m : Task S V) (p : Rule V) (s : S)
    (h : StructuralInferenceFailure m p s) :
    InformationInducedStructuralFailure m p s := by
  refine ⟨⟨h.2, ?_⟩, h⟩
  obtain ⟨t, same, diff⟩ := h.1
  obtain ⟨b, out, wrong⟩ := h.2
  refine ⟨t, same, ?_⟩
  unfold CorrectFinalAnswer
  unfold Indistinguishable at same
  rw [← same, out]
  have eq : b = m.target t := by
    cases b <;> cases ha : m.target s <;> cases hb : m.target t <;>
      simp_all
  exact congrArg some eq

/-- No fixed event follows just from a conflicting class. -/
theorem decisiveEvidence (m : Task S V) (p : Rule V) (s : S)
    (determined : ∀ t, m.view s = m.view t → m.target s = m.target t)
    (clean : ¬ Breach (p (m.view s))) : ¬ Collapse m p s := by
  rintro (bad | bad)
  · obtain ⟨t, same, ne⟩ := bad.2.1
    exact ne (determined t same)
  · exact clean bad.2.2.1

end RCC.Fidelity
#print axioms RCC.Fidelity.inclusion
#print axioms RCC.Fidelity.errorNotCorrect
#print axioms RCC.Fidelity.binaryBridge
#print axioms RCC.Fidelity.decisiveEvidence
