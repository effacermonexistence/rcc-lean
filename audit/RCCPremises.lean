import RCCScope
import RCCDynamics

/-!
# What follows from the four conditions?

This is an explicit information-theoretic reading, not an identification of a
natural-language condition with its only possible mathematical definition.
In particular, uncertainty about a state is NOT defined as uncertainty about
the correct answer. That stronger premise is tested separately.
-/

namespace RCC.Audit
universe u v w x y
variable {S : Type u} {V : Type v} {I : Type w} {E : Type x} {Q : Type y}

def Hidden {B : Type _} (view : S → V) (feature : S → B) : Prop :=
  ∃ a b, view a = view b ∧ feature a ≠ feature b

def NoDecoder (view : S → V) : Prop :=
  ¬ ∃ decode : V → S, ∀ s, decode (view s) = s

/-- A local, possibly abstaining predictor. It gets the question and view only. -/
abbrev Local (Q : Type y) (V : Type v) := Q → V → Option Bool

def Four (view : S → V) (inside : S → I) (outside : S → E) (p : Local Q V) : Prop :=
  Hidden view inside ∧ Hidden view outside ∧ NoDecoder view ∧
    ∀ q s, p q (view s) ≠ none

def Sound (view : S → V) (task : Q → S → Bool) (p : Local Q V) : Prop :=
  ∀ q s y, p q (view s) = some y → y = task q s

/-- Under this reading the third condition is not independent of the first
two: even one inaccessible feature rules out decoding the full state. -/
theorem hidden_noDecoder {B : Type _} (view : S → V) (feature : S → B)
    (h : Hidden view feature) : NoDecoder view := by
  obtain ⟨a, b, same, diff⟩ := h
  rintro ⟨decode, correct⟩
  exact diff (congrArg feature
    ((correct a).symm.trans ((congrArg decode same).trans (correct b))))

/-- If the task family includes every Boolean question about the state,
one inaccessible feature is already enough. No individual task is singled out. -/
theorem unrestrictedBarrier {B : Type _} (view : S → V) (feature : S → B)
    (h : Hidden view feature) :
    ¬ FamilyGuarantee (fun _ : S → Bool => view) (fun q s => q s) := by
  obtain ⟨a, b, same, diff⟩ := h
  have ne : a ≠ b := fun e => diff (congrArg feature e)
  obtain ⟨q, impossible⟩ := someTaskCannotBeGuaranteed view a b same ne
  rintro ⟨solve, ok⟩
  exact impossible ⟨solve q, ok q⟩

/-- Target-relevant uncertainty is the bridge. No extra assumption about
model size, self-awareness, or the number of hidden variables is needed. -/
theorem forcedConflict (view : S → V) (task : Q → S → Bool) (p : Local Q V)
    (must : ∀ q s, p q (view s) ≠ none)
    (conflict : ∃ q a b, view a = view b ∧ task q a ≠ task q b) :
    ¬ Sound view task p := by
  obtain ⟨q, a, b, same, diff⟩ := conflict
  intro correct
  exact must q a (soundGateMustHold view (task q) a b same diff (p q) (correct q))

/-- Without the obligation to answer the same impossibility need not hold
for the weaker objective of never *committing* a wrong answer. -/
theorem holdIsSound (view : S → V) (task : Q → S → Bool) :
    Sound view task (fun _ _ => none) := by
  intro _ _ _ h
  contradiction

structure Situation where
  visible : Nat
  inner : Bool
  outer : Bool

/-- All four conditions, an unbounded visible state, and a family containing
every Boolean question about that visible state. Every answer is correct.
The latent bits vary independently. Their values need not affect the task. -/
theorem fourDoNotForceFailure :
    ∃ p : Local (Nat → Bool) Nat,
      Four Situation.visible Situation.inner Situation.outer p ∧
      Sound Situation.visible (fun q s => q s.visible) p ∧
      (∀ q (s : Situation), p q s.visible = some (q s.visible)) := by
  have hi : Hidden Situation.visible Situation.inner :=
    ⟨⟨0, false, false⟩, ⟨0, true, false⟩, rfl, by decide⟩
  have he : Hidden Situation.visible Situation.outer :=
    ⟨⟨0, false, false⟩, ⟨0, false, true⟩, rfl, by decide⟩
  refine ⟨fun q n => some (q n), ⟨hi, he, hidden_noDecoder _ _ hi, ?_⟩, ?_, ?_⟩
  · intro q s h
    contradiction
  · intro q s y h
    exact (Option.some.inj h).symm
  · intro q s
    rfl

open RCC.Temporal

def quiet : StreamOfBits := fun _ => false
def pulse (k : Nat) : StreamOfBits := fun t => decide (t = k)
def allowed (s : StreamOfBits) : Prop := s = quiet ∨ ∃ k, s = pulse k

private theorem samePast (k n : Nat) (le : n ≤ k) :
    past quiet n = past (pulse k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < k := le
    have h : pulse k n = false := by simp [pulse, Nat.ne_of_lt lt]
    change false :: past quiet n = pulse k n :: past (pulse k) n
    rw [h, ih (Nat.le_of_lt lt)]

/-- The two apparent mistakes of the constant-false policy must be at the
same time. This strengthens the finite-mistake counterexample to at most one. -/
theorem atMostOneMistake (s : StreamOfBits) (adm : allowed s) (i j : Nat)
    (hi : ¬ CorrectAt (fun _ => false) s i)
    (hj : ¬ CorrectAt (fun _ => false) s j) : i = j := by
  rcases adm with h | ⟨k, h⟩
  · subst s
    exact False.elim (hi rfl)
  · subst s
    have ik : i = k := by
      by_cases e : i = k
      · exact e
      · exact False.elim (hi (by simp [CorrectAt, pulse, e]))
    have jk : j = k := by
      by_cases e : j = k
      · exact e
      · exact False.elim (hj (by simp [CorrectAt, pulse, e]))
    exact ik.trans jk.symm

/-- Even along one fixed run there is a live alternative with a different
next bit at every round. Nevertheless a single predictor makes no errors
after some (run-dependent) cutoff on EVERY admissible run. -/
theorem perpetualAmbiguityWithoutRecurrence :
    allowed quiet ∧
    (∀ n, ∃ s, allowed s ∧ past quiet n = past s n ∧ quiet n ≠ s n) ∧
    (∃ p : Policy, ∀ s, allowed s → ¬ ErrorsRecur p s) := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro n
    exact ⟨pulse n, Or.inr ⟨n, rfl⟩, samePast n n (Nat.le_refl n),
      by simp [quiet, pulse]⟩
  · refine ⟨fun _ => false, ?_⟩
    intro s adm recur
    rcases adm with h | ⟨k, h⟩
    · subst s
      obtain ⟨_, _, bad⟩ := recur 0
      exact bad rfl
    · subst s
      obtain ⟨n, hn, bad⟩ := recur (k+1)
      have ne : n ≠ k := (Nat.ne_of_lt (show k < n from hn)).symm
      exact bad (by simp [CorrectAt, pulse, ne])

end RCC.Audit

#print axioms RCC.Audit.hidden_noDecoder
#print axioms RCC.Audit.unrestrictedBarrier
#print axioms RCC.Audit.forcedConflict
#print axioms RCC.Audit.holdIsSound
#print axioms RCC.Audit.fourDoNotForceFailure
#print axioms RCC.Audit.atMostOneMistake
#print axioms RCC.Audit.perpetualAmbiguityWithoutRecurrence
