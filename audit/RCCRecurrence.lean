import RCCDynamics

/-!
# One-step evidence versus permanent guarantees

Two classes of histories have identical finite prefixes. A pointwise
no-regression assertion transfers; a recurrence assertion need not.
In the binary adoption reading the baseline always answers false, the
candidate always answers true, and the policy chooses whether to override.
-/
namespace RCC.Horizon
open RCC.Temporal

abbrev Runs := StreamOfBits → Prop
def AllRuns : Runs := fun _ => True
def EventuallyZero : Runs := fun s => ∃ k, ∀ n, k ≤ n → s n = false
def truncAt (s : StreamOfBits) (k : Nat) : StreamOfBits :=
  fun n => if n < k then s n else false

def PrefixContained (a b : Runs) : Prop :=
  ∀ s, a s → ∀ k, ∃ r, b r ∧ ∀ n, n < k → s n = r n

def RecurrenceUnavoidable (a : Runs) : Prop :=
  ∀ p : Policy, ∃ s, a s ∧ ErrorsRecur p s

def RegressionFree (a : Runs) (p : Policy) : Prop :=
  ∀ s, a s → ∀ n, s n = false → p (past s n) = false

theorem finitePrefixesAgree :
    PrefixContained AllRuns EventuallyZero ∧ PrefixContained EventuallyZero AllRuns := by
  constructor
  · intro s _ k
    refine ⟨truncAt s k, ⟨k, ?_⟩, ?_⟩
    · intro n hn
      exact if_neg (Nat.not_lt.mpr hn)
    · intro n hn
      exact (if_pos hn).symm
  · exact fun s _ _ => ⟨s, trivial, fun _ _ => rfl⟩

private theorem pastEqual (s r : StreamOfBits) (k : Nat)
    (agree : ∀ i, i < k → s i = r i) : past s k = past r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s k :: past s k = r k :: past r k
    rw [agree k (Nat.lt_succ_self k), ih (fun i hi => agree i (Nat.lt_succ_of_lt hi))]

/-- Formal reason the one-step safety test transfers between the two classes. -/
theorem floorTransfer (a b : Runs) (inc : PrefixContained a b) (p : Policy)
    (safe : RegressionFree b p) : RegressionFree a p := by
  intro s ha n good
  obtain ⟨r, hb, agree⟩ := inc s ha (n+1)
  have same := pastEqual s r n (fun i hi => agree i (Nat.lt_succ_of_lt hi))
  rw [same]
  exact safe r hb n ((agree n (Nat.lt_succ_self n)).symm.trans good)

/-- The same finite possibilities do NOT determine recurrence on one
admissible infinite run. Each finite witness may have a different extension. -/
theorem recurrenceDoesNotTransfer :
    RecurrenceUnavoidable AllRuns ∧ ¬ RecurrenceUnavoidable EventuallyZero := by
  constructor
  · intro p
    obtain ⟨s, bad⟩ := (recurrenceBoundary p).1
    exact ⟨s, trivial, bad⟩
  · intro h
    obtain ⟨s, ⟨k, tail⟩, bad⟩ := h (fun _ => false)
    obtain ⟨n, hn, err⟩ := bad k
    exact err (tail n hn).symm

/-- A particularly strong negative control: every finite horizon can exhibit
a mistake on every round, even if no single run forces recurring errors for
the constant-false predictor. -/
theorem noUniformHorizon (p : Policy) (k : Nat) :
    ∃ r, EventuallyZero r ∧ ∀ n, n < k → ¬ CorrectAt p r n := by
  obtain ⟨s, misses⟩ := possiblePersistentFailure p
  obtain ⟨r, adm, agree⟩ := finitePrefixesAgree.1 s trivial k
  refine ⟨r, adm, ?_⟩
  intro n hn ok
  have same := pastEqual s r n (fun i hi => agree i (Nat.lt_trans hi hn))
  apply misses n
  exact (congrArg p same).trans (Eq.trans ok (agree n hn).symm)

/-- Enforcing a strict floor on this smaller class already disables every
override on any observable history, including histories on all-true runs.
For the current truth bit the agent has no external discriminator. -/
theorem forcedFallback (p : Policy) (safe : RegressionFree EventuallyZero p)
    (s : StreamOfBits) (n : Nat) : p (past s n) = false := by
  have closed := floorTransfer AllRuns EventuallyZero finitePrefixesAgree.1 p safe
  have same : past s n = past (truncAt s n) n :=
    pastEqual _ _ _ (fun _ h => (if_pos h).symm)
  rw [same]
  exact closed (truncAt s n) trivial n (if_neg (Nat.lt_irrefl n))

/-- Relaxing the floor to finitely many regressions on *each* run does not
ensure responsiveness: some run can have a tail of only missed gains. -/
theorem finiteRegressionsCanStarve (p : Policy)
    (bound : ∀ s, ∃ k, ∀ n, k ≤ n → s n = false → p (past s n) = false) :
    ∃ s, ∃ k, ∀ n, k ≤ n → s n = true ∧ p (past s n) = false := by
  obtain ⟨s, misses⟩ := possiblePersistentFailure p
  obtain ⟨k, tail⟩ := bound s
  refine ⟨s, k, ?_⟩
  intro n hn
  have wrong : p (past s n) ≠ s n := misses n
  cases e : s n with
  | false => exact False.elim (wrong ((tail n hn e).trans e.symm))
  | true =>
    refine ⟨rfl, ?_⟩
    cases h : p (past s n) with
    | false => rfl
    | true => exact False.elim (wrong (h.trans e.symm))

end RCC.Horizon

#print axioms RCC.Horizon.finitePrefixesAgree
#print axioms RCC.Horizon.floorTransfer
#print axioms RCC.Horizon.recurrenceDoesNotTransfer
#print axioms RCC.Horizon.noUniformHorizon
#print axioms RCC.Horizon.forcedFallback
#print axioms RCC.Horizon.finiteRegressionsCanStarve
