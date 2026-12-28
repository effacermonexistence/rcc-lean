import RCCBoundary
import RCCChannels

/-! # Adversarial novelty check: remove the RCC vocabulary

The relevant cases form a partial two-class decision problem. Labels here
describe a specification, never input to the policy. We prove equivalence at
the SAME gate, not merely that two optimized values happen to be equal.
-/
namespace RCC.Reduction
open RCC.REVAS
universe u v w
variable {S : Type u} {A : Type v} {V : Type w}

def Lower (view : S → V) (property : S → Prop) (s : S) : Prop :=
  ∀ z, view s = view z → property z

theorem safetyAsKnowledge (t : Trial S A) (view : S → V) (g : Gate V) :
    Safe t view g ↔ ∀ s, g (view s) = true → Lower view (fun z => ¬ Hazard t z) s := by
  constructor
  · intro safe s adopt z eq risk
    rw [eq, (safe_iff t view g).mp safe z risk] at adopt
    contradiction
  · intro know
    apply (safe_iff t view g).mpr
    intro s risk
    cases e : g (view s) with
    | false => rfl
    | true => exact False.elim (know s e s rfl risk)

theorem repairAsLower (t : Trial S A) (view : S → V) (s : S) :
    Repairable t view s ↔ Gain t s ∧ Lower view (fun z => ¬ Hazard t z) s := by
  rw [repairable_iff]
  exact ⟨fun h => ⟨h.1, fun z eq risk => h.2 z risk eq⟩,
         fun h => ⟨h.1, fun z risk eq => h.2 z eq risk⟩⟩

def Separates (view : S → V) (positive negative : S → Prop) (g : Gate V) : Prop :=
  (∀ s, positive s → g (view s) = true) ∧ (∀ s, negative s → g (view s) = false)

theorem sameGate (t : Trial S A) (view : S → V) (g : Gate V) :
    (Safe t view g ∧ ∀ s, Gain t s → Fixed t view g s) ↔
    Separates view (Gain t) (Hazard t) g := by
  constructor
  · intro h
    exact ⟨fun s gain => ((fixed_iff t view g s).mp (h.2 s gain)).2,
      (safe_iff t view g).mp h.1⟩
  · intro h
    exact ⟨(safe_iff t view g).mpr h.2,
      fun s gain => (fixed_iff t view g s).mpr ⟨gain, h.1 s gain⟩⟩

/-- Reverse encoding: any disjoint partial binary specification is a trial.
Neutral cases accept either answer. No task-specific verifier is presupposed. -/
def binaryTrial (positive negative : S → Prop) : Trial S Bool where
  base := fun _ => false
  candidate := fun _ => true
  valid := fun s b => (positive s → b = true) ∧ (negative s → b = false)

theorem reverseEncoding (view : S → V) (positive negative : S → Prop)
    (disjoint : ∀ s, positive s → ¬ negative s) (g : Gate V) :
    (Safe (binaryTrial positive negative) view g ∧
     ∀ s, Gain (binaryTrial positive negative) s →
          Fixed (binaryTrial positive negative) view g s) ↔
    Separates view positive negative g := by
  rw [sameGate]
  have gain : ∀ s, Gain (binaryTrial positive negative) s ↔ positive s := by
    intro s
    constructor
    · intro h
      apply Classical.byContradiction
      intro no
      exact h.1 ⟨fun p => False.elim (no p), fun _ => rfl⟩
    · intro p
      exact ⟨fun h => Bool.false_ne_true (h.1 p),
        fun _ => rfl, fun n => False.elim (disjoint s p n)⟩
  have risk : ∀ s, Hazard (binaryTrial positive negative) s ↔ negative s := by
    intro s
    constructor
    · intro h
      apply Classical.byContradiction
      intro no
      exact h.2 ⟨fun _ => rfl, fun n => False.elim (no n)⟩
    · intro n
      exact ⟨⟨fun p => False.elim (disjoint s p n), fun _ => rfl⟩,
        fun h => Bool.noConfusion (h.2 n)⟩
  simp only [Separates, gain, risk]

/-- The marking is attached to the evaluator's domain, never to the view. -/
def Marked (t : Trial S A) := {d : S × Bool //
  (d.2 = true ∧ Gain t d.1) ∨ (d.2 = false ∧ Hazard t d.1)}

def unlabel (t : Trial S A) (view : S → V) (m : Marked t) : V := view m.val.1
def target (t : Trial S A) (m : Marked t) : Bool := m.val.2

theorem asPrediction (t : Trial S A) (view : S → V) (g : Gate V) :
    Separates view (Gain t) (Hazard t) g ↔
    UniformlyCorrect (unlabel t view) (target t) g := by
  constructor
  · intro sep m
    rcases m.property with h | h
    · exact (sep.1 _ h.2).trans h.1.symm
    · exact (sep.2 _ h.2).trans h.1.symm
  · intro ok
    exact ⟨fun s gain => ok ⟨(s, true), Or.inl ⟨rfl, gain⟩⟩,
      fun s risk => ok ⟨(s, false), Or.inr ⟨rfl, risk⟩⟩⟩

/-- Direct use of the ORIGINAL factorization theorem. Full repair does not
escape the mathematics of an ordinary function on a restricted domain. -/
theorem fullRepairIsFactorization (t : Trial S A) (view : S → V) :
    FullRepair t view ↔
      ∀ a b : Marked t, unlabel t view a = unlabel t view b → target t a = target t b := by
  rw [← exactCriterion (unlabel t view) (target t)]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, (asPrediction t view g).mp ((sameGate t view g).mp h)⟩
  · rintro ⟨g, h⟩
    exact ⟨g, (sameGate t view g).mpr ((asPrediction t view g).mpr h)⟩

end RCC.Reduction

#print axioms RCC.Reduction.safetyAsKnowledge
#print axioms RCC.Reduction.repairAsLower
#print axioms RCC.Reduction.sameGate
#print axioms RCC.Reduction.reverseEncoding
#print axioms RCC.Reduction.asPrediction
#print axioms RCC.Reduction.fullRepairIsFactorization
