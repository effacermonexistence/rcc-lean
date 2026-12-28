/-!
# RCC: repeated prediction is not the same claim as a one-step error.

The policy must answer a Boolean question at each time, and can use ALL
previous true answers, in reverse order. The current answer is still hidden.
The environment class in these theorems contains *all* infinite Boolean streams.
No probability distribution, independence or physical attacker is assumed.
The witness stream may depend on the fixed deterministic policy.
-/

namespace RCC.Temporal

abbrev Policy := List Bool → Bool
abbrev StreamOfBits := Nat → Bool

def past (s : StreamOfBits) : Nat → List Bool
  | 0 => []
  | n + 1 => s n :: past s n

def CorrectAt (p : Policy) (s : StreamOfBits) (n : Nat) : Prop :=
  p (past s n) = s n

def ErrorsRecur (p : Policy) (s : StreamOfBits) : Prop :=
  ∀ cutoff : Nat, ∃ n : Nat, cutoff ≤ n ∧ ¬ CorrectAt p s n

/-- Construct one fixed stream for the whole infinite run, not a different
counterexample for each time. The recursion uses only earlier bits. -/
private def buildHistory (step : Policy) : Nat → List Bool
  | 0 => []
  | n + 1 => step (buildHistory step n) :: buildHistory step n

private def streamFor (step : Policy) : StreamOfBits :=
  fun n => step (buildHistory step n)

private theorem past_agrees (step : Policy) (n : Nat) :
    past (streamFor step) n = buildHistory step n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change streamFor step n :: past (streamFor step) n =
      step (buildHistory step n) :: buildHistory step n
    rw [ih]
    rfl

private theorem next_bit (step : Policy) (n : Nat) :
    streamFor step n = step (past (streamFor step) n) := by
  rw [past_agrees]
  rfl

/-- For each fixed policy there is a stream on which it is wrong every time. -/
theorem possiblePersistentFailure (p : Policy) :
    ∃ s : StreamOfBits, ∀ n, ¬ CorrectAt p s n := by
  let flipPrediction : Policy := fun h => !(p h)
  refine ⟨streamFor flipPrediction, ?_⟩
  intro n heq
  have bad : p (past (streamFor flipPrediction) n) =
      !(p (past (streamFor flipPrediction) n)) :=
    Eq.trans heq (next_bit flipPrediction n)
  cases hv : p (past (streamFor flipPrediction) n) <;> rw [hv] at bad <;> contradiction

/-- The SAME policy has a stream on which it is right every time. -/
theorem possiblePersistentSuccess (p : Policy) :
    ∃ s : StreamOfBits, ∀ n, CorrectAt p s n :=
  ⟨streamFor p, fun n => (next_bit p n).symm⟩

/-- Separate the two quantifiers explicitly: recurrence is possible on some
stream, but it is not forced on every stream. -/
theorem recurrenceBoundary (p : Policy) :
    (∃ s, ErrorsRecur p s) ∧ ¬ (∀ s, ErrorsRecur p s) := by
  constructor
  · obtain ⟨s, fails⟩ := possiblePersistentFailure p
    exact ⟨s, fun k => ⟨k, Nat.le_refl k, fails k⟩⟩
  · intro mustFail
    obtain ⟨s, succeeds⟩ := possiblePersistentSuccess p
    obtain ⟨n, _, failed⟩ := mustFail s 0
    exact failed (succeeds n)

end RCC.Temporal

#print axioms RCC.Temporal.possiblePersistentFailure
#print axioms RCC.Temporal.possiblePersistentSuccess
#print axioms RCC.Temporal.recurrenceBoundary
