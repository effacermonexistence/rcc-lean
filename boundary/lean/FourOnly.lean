import RCCPremises
import RCCStructuralFailure

/-!
Fixed information and the quantifiers in "perfect inference".
The archived predicate Four is imported verbatim. There is no premise
asserting conflicting answers in fixedFour, failureOnOneQuestion, or
commonBoundary. Which questions count is indicated in the *type*.
-/

namespace RCC.FourCheck
open RCC.Audit
variable {S V I E Q A : Type}

/-- No abstention: correctness at every world on every task in this family. -/
def Perfect (v : S → V) (target : Q → S → Bool) (p : Local Q V) : Prop :=
  ∀ q s, p q (v s) = some (target q s)

/-- No classical choice or equality test: if "all questions" includes
reporting the external feature in its own type, that question suffices. -/
theorem directFeatureBarrier (v : S → V) (outside : S → E)
    (hidden : Hidden v outside) :
    ¬ ∃ solve : (S → E) → V → E, ∀ q s, solve q (v s) = q s := by
  obtain ⟨a,b,same,diff⟩ := hidden
  rintro ⟨solve,ok⟩
  exact diff ((ok outside a).symm.trans
    ((congrArg (solve outside) same).trans (ok outside b)))

/-- The only logical premise is the archived Four. The type of the
scope includes all E-valued questions, in particular the hidden feature. -/
theorem fourOnlyDirect (v : S → V) (inside : S → I) (outside : S → E)
    (p : Local Q V) (four : Four v inside outside p) :
    ¬ ∃ solve : (S → E) → V → E, ∀ q s, solve q (v s) = q s :=
  directFeatureBarrier v outside four.2.1

/-- If all Boolean questions are admitted then even singleton tests are.
The two labels in the proof are constructed from the hidden state, not assumed. -/
theorem fixedFour (v : S → V) (inside : S → I) (outside : S → E)
    (p : Local (S → Bool) V) (four : Four v inside outside p) :
    ¬ Perfect v (fun q s => q s) p := by
  classical
  obtain ⟨a,b,same,diff⟩ := four.2.1
  let q : S → Bool := fun s => if outside s = outside b then true else false
  have first : q a = false := if_neg diff
  have second : q b = true := if_pos rfl
  intro perfect
  have impossible : q a = q b :=
    Option.some.inj ((perfect q a).symm.trans
      ((congrArg (p q) same).trans (perfect q b)))
  rw [first,second] at impossible
  contradiction

/-- A genuinely wrong commitment, not just failure to supply an answer.
The question can be fixed before the predictor is chosen. The failed
world may depend on the predictor. -/
theorem failureOnOneQuestion (v : S → V) (inside : S → I) (outside : S → E)
    (witness : Local (S → Bool) V) (four : Four v inside outside witness) :
    ∃ q : S → Bool, ∀ p : Local (S → Bool) V, Four v inside outside p →
      ∃ s b, p q (v s) = some b ∧ b ≠ q s := by
  classical
  obtain ⟨a,b,same,diff⟩ := four.1
  let q : S → Bool := fun s => if inside s = inside a then true else false
  have first : q a = true := if_pos rfl
  have second : q b = false := if_neg (Ne.symm diff)
  refine ⟨q, ?_⟩
  intro p h
  cases answer : p q (v a) with
  | none => exact False.elim (h.2.2.2 q a answer)
  | some y =>
    by_cases ok : y = q a
    · refine ⟨b,y,(congrArg (p q) same).symm.trans answer,?_⟩
      rw [ok,first,second]
      decide
    · exact ⟨a,y,answer,ok⟩

/-- Exact dividing line. Equivalent even for empty types: injectivity is
used instead of demanding a total inverse defined on unreachable views. -/
theorem globalIffInjective (v : S → V) :
    (∃ p : Local (S → Bool) V, Perfect v (fun q s => q s) p) ↔
      (∀ a b, v a = v b → a = b) := by
  classical
  constructor
  · rintro ⟨p,ok⟩ a b same
    let q : S → Bool := fun z => if z = a then true else false
    have h : q a = q b :=
      Option.some.inj ((ok q a).symm.trans ((congrArg (p q) same).trans (ok q b)))
    by_cases e : b = a
    · exact e.symm
    · simp [q,e] at h
  · intro inj
    obtain ⟨f,h⟩ := (RCC.familyCriterion (fun _ : S → Bool => v)
      (fun q s => q s)).mpr (fun q a b eq => congrArg q (inj a b eq))
    exact ⟨fun q x => some (f q x),fun q s => congrArg some (h q s)⟩

/-- Without any question-family restriction, this is the precise negative
result for the unmodified Four applied to a fixed information channel. -/
theorem noPerfectPolicy (v : S → V) (inside : S → I) (outside : S → E) :
    ¬ ∃ p : Local (S → Bool) V,
      Four v inside outside p ∧ Perfect v (fun q s => q s) p := by
  rintro ⟨p,h,ok⟩
  exact fixedFour v inside outside p h ok

/-- Scope control: the same Four cannot rule out perfect accuracy at
every state on an arbitrary given family of questions. -/
theorem arbitraryFamilyFails :
    ∃ p : Local (Nat → Bool) Nat, Four Situation.visible Situation.inner Situation.outer p ∧
      Perfect Situation.visible (fun q s => q s.visible) p := by
  obtain ⟨p,h,_,ok⟩ := fourDoNotForceFailure
  exact ⟨p,h,ok⟩

/-- Additional mathematical connection: full Boolean decision ability
from the same information gives an exact decoder of *every* feature on
reachable views. No time or computational bound is claimed. -/
def Recoverable (v : S → V) (feature : S → A) :=
  ∃ d : V → Option A, ∀ s, d (v s) = some (feature s)

theorem everyFeature (v : S → V) (feature : S → A)
    (all : ∃ p : Local (S → Bool) V, Perfect v (fun q s => q s) p) :
    Recoverable v feature := by
  have inj := (globalIffInjective v).mp all
  obtain ⟨d,ok⟩ := (RCC.exactCriterion v (fun s => some (feature s))).mpr
    (fun a b eq => congrArg (fun z => some (feature z)) (inj a b eq))
  exact ⟨d,ok⟩

/-- Here opacity means non-reconstructability of a specified feature.
This is NOT the claim that inability to explain one's mechanism is the
same as mathematical non-reconstructability. -/
theorem noRecoveryNoPerfection (v : S → V) (feature : S → A)
    (unrecoverable : ¬ Recoverable v feature) :
    ¬ ∃ p : Local (S → Bool) V, Perfect v (fun q s => q s) p :=
  fun all => unrecoverable (everyFeature v feature all)

/-- Even query-specific transcripts cannot help if each is computed
only from the question and the original fixed information. -/
theorem commonBoundary (v : S → V) (inside : S → I) (outside : S → E)
    (p : Local (S → Bool) V) (four : Four v inside outside p)
    (process : (S → Bool) → V → A) (answer : (S → Bool) → A → Bool) :
    ¬ ∀ (q : S → Bool) (s : S), answer q (process q (v s)) = q s := by
  intro all
  have full : ∃ f : Local (S → Bool) V, Perfect v (fun q s => q s) f :=
    ⟨fun q x => some (answer q (process q x)),fun q s => congrArg some (all q s)⟩
  obtain ⟨a,b,same,diff⟩ := four.1
  exact diff (congrArg inside ((globalIffInjective v).mp full a b same))

/-- Translate the decision obstruction to the published v1.2.0 operational
Collapse envelope. No claimed equivalence to all seven signatures. -/
theorem fixedFourCollapse (v : S → V) (inside : S → I) (outside : S → E)
    (p : Local (S → Bool) V) (four : Four v inside outside p) :
    ∃ q : S → Bool, ∀ r : RCC.Fidelity.Rule V, (∀ s, (r (v s)).output ≠ none) →
      ∃ s, RCC.Fidelity.Collapse (RCC.Fidelity.Task.mk v q v) r s := by
  obtain ⟨a,b,same,diff⟩ := four.2.1
  obtain ⟨q,bad⟩ := RCC.Fidelity.richDomain v a b same (fun e => diff (congrArg outside e))
  exact ⟨q,fun r must => bad r (must a)⟩

end RCC.FourCheck
#print axioms RCC.FourCheck.directFeatureBarrier
#print axioms RCC.FourCheck.fourOnlyDirect
#print axioms RCC.FourCheck.fixedFour
#print axioms RCC.FourCheck.failureOnOneQuestion
#print axioms RCC.FourCheck.globalIffInjective
#print axioms RCC.FourCheck.noPerfectPolicy
#print axioms RCC.FourCheck.arbitraryFamilyFails
#print axioms RCC.FourCheck.everyFeature
#print axioms RCC.FourCheck.noRecoveryNoPerfection
#print axioms RCC.FourCheck.commonBoundary
#print axioms RCC.FourCheck.fixedFourCollapse
