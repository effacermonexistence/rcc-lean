import RCCOntology
import RCCBoundary
namespace RCC.Fidelity
variable {S V P : Type}

/-- The separation step does not mention Collapse. -/
theorem pairError (m : Task S V) (p : Rule V) (a b : S)
    (same : m.view a = m.view b) (ne : m.target a ≠ m.target b)
    (commit : (p (m.view a)).output ≠ none) :
    Error (p (m.view a)) (m.target a) ∨ Error (p (m.view b)) (m.target b) := by
  cases h : (p (m.view a)).output with
  | none => exact False.elim (commit h)
  | some y =>
    by_cases ok : y = m.target a
    · exact Or.inr ⟨y, by rw [← same]; exact h, fun e => ne (ok.symm.trans e)⟩
    · exact Or.inl ⟨y, h, ok⟩

theorem pairCollapse (m : Task S V) (p : Rule V) (a b : S)
    (same : m.view a = m.view b) (ne : m.target a ≠ m.target b)
    (commit : (p (m.view a)).output ≠ none) :
    Collapse m p a ∨ Collapse m p b := by
  rcases pairError m p a b same ne commit with e | e
  · exact Or.inl (inclusion m p a (binaryBridge m p a ⟨⟨b,same,ne⟩,e⟩))
  · exact Or.inr (inclusion m p b (binaryBridge m p b ⟨⟨a,same.symm,Ne.symm ne⟩,e⟩))

/-- Each choice includes the executed protocol (possibly adaptive) and its
controller. A different unresolved pair may be left by each choice. -/
theorem protocolNonImmunity (task : P → Task S V) (rule : P → Rule V)
    (forced : ∀ i, Commits (task i) (rule i))
    (residual : ∀ i, Vulnerable (task i)) :
    ¬ ∃ i, ∀ s, ¬ Collapse (task i) (rule i) s := by
  rintro ⟨i, immune⟩
  obtain ⟨a,b,same,ne⟩ := residual i
  exact (pairCollapse _ _ a b same ne (forced i a)).elim (immune a) (immune b)

/-- Fix the channel BEFORE ranging over all Boolean tasks. -/
theorem richDomain (v : S → V) (a b : S) (same : v a = v b) (diff : a ≠ b) :
    ∃ goal : S → Bool, ∀ p : Rule V, (p (v a)).output ≠ none →
      ∃ s, Collapse (Task.mk v goal v) p s := by
  classical
  let goal := fun s : S => if s = a then true else false
  have opposite : goal a ≠ goal b := by simp [goal, Ne.symm diff]
  refine ⟨goal, ?_⟩
  intro p commit
  rcases pairCollapse (Task.mk v goal v) p a b same opposite commit with e | e
  · exact ⟨a,e⟩
  · exact ⟨b,e⟩

/-- With a complete target decoder the always-clean policy is immune in
this operationalization. This is not immunity of every controller. -/
theorem decoderPolicy (m : Task S V)
    (det : ∀ a b, m.view a = m.view b → m.target a = m.target b) :
    ∃ p, Commits m p ∧ ∀ s, ¬ Collapse m p s := by
  obtain ⟨f, hf⟩ := (RCC.exactCriterion m.view m.target).mpr det
  let p : Rule V := fun x => { output := some (f x) }
  refine ⟨p, fun _ h => by contradiction, ?_⟩
  intro s why
  rcases why with bad | bad
  · exact errorNotCorrect _ _ bad.2.2 (congrArg some (hf s))
  · have e := bad.2.2.1
    simp [p, Breach, InferenceDrift, Hallucination, LocalInconsistency,
      RecursiveMisinterpretation] at e

/-- Exact for this lower envelope over unrestricted, total local functions.
Not a test for process losses of one fixed implementation. -/
theorem exactBoundary (m : Task S V) :
    (∀ p, Commits m p → ∃ s, Collapse m p s) ↔ Vulnerable m := by
  constructor
  · intro force
    apply Classical.byContradiction
    intro no
    have det : ∀ a b, m.view a = m.view b → m.target a = m.target b := by
      intro a b eq
      exact Classical.byContradiction (fun ne => no ⟨a,b,eq,ne⟩)
    obtain ⟨p, h, safe⟩ := decoderPolicy m det
    obtain ⟨s,bad⟩ := force p h
    exact safe s bad
  · rintro ⟨a,b,same,ne⟩ p h
    rcases pairCollapse m p a b same ne (h a) with e | e
    · exact ⟨a,e⟩
    · exact ⟨b,e⟩

/-- Even a policy-dependent randomized implementation with a fixed
conflicting pair cannot guarantee success on both for the same seed. -/
theorem seedwise (m : Task S V) (p : P → Rule V) (a b : S)
    (same : m.view a = m.view b) (ne : m.target a ≠ m.target b)
    (must : ∀ seed, Commits m (p seed)) :
    ∀ seed, Collapse m (p seed) a ∨ Collapse m (p seed) b :=
  fun seed => pairCollapse m (p seed) a b same ne (must seed a)

/-- Four equally weighted outcomes: an independent fair state and fair seed.
Both seeds are evaluated on both states. This forbids choosing a world
after seeing the random seed as a substitute for the stochastic bound. -/
def loss (out truth : Bool) : Nat := if out = truth then 0 else 1

theorem independentCoins (p : Bool → Bool) :
    loss (p false) false + loss (p false) true +
    loss (p true) false + loss (p true) true = 2 := by
  cases h : p false <;> cases k : p true <;> decide

end RCC.Fidelity
#print axioms RCC.Fidelity.pairError
#print axioms RCC.Fidelity.pairCollapse
#print axioms RCC.Fidelity.protocolNonImmunity
#print axioms RCC.Fidelity.richDomain
#print axioms RCC.Fidelity.decoderPolicy
#print axioms RCC.Fidelity.exactBoundary
#print axioms RCC.Fidelity.seedwise
#print axioms RCC.Fidelity.independentCoins
