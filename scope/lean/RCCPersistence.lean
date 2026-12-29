import RCCAlignment

/-!
Q1--Q7 in the release notes are not the archived I1--I8.
All recurrence results here reuse RCC.Paths.event, not a new error label.
A is the same set of admissible infinite streams throughout a comparison.
-/
namespace RCC.Persistence
open RCC.Temporal RCC.Paths RCC.Horizon RCC.Level RCC.Fidelity

abbrev Run (A : Runs) := {s // A s}

/-- Same history and incompatible next labels at one opportunity. -/
def Conflict (A : Runs) (n : Nat) : Prop :=
  ∃ s t : Run A, past s.val n = past t.val n ∧ s.val n ≠ t.val n

def NoPerfect (A : Runs) : Prop :=
  ¬ ∃ p : Policy, ∀ s : Run A, ∀ n, CorrectAt p s.val n

/-- Strong persistence test: a fork at every reachable prefix.
Nonempty support is explicit. Not part of the definition of embedding. -/
def Persistent (A : Runs) : Prop :=
  (∃ s, A s) ∧ ∀ s : Run A, ∀ n, Fork A (past s.val n)

def FiniteEvents (e : Nat → Prop) := ∃ k, ∀ n, k ≤ n → ¬ e n

theorem finiteIff (e : Nat → Prop) : FiniteEvents e ↔ ¬ Recurs e := by
  constructor
  · rintro ⟨k,quiet⟩ recur
    obtain ⟨n,lt,bad⟩ := recur k
    exact quiet n (Nat.le_of_lt lt) bad
  · intro no
    apply Classical.byContradiction
    intro absent
    apply no
    intro k
    apply Classical.byContradiction
    intro never
    exact absent ⟨k+1,fun n le e' => never ⟨n,le,e'⟩⟩

/-- For these trace rules, an error is structural precisely when a
compatible history needs the other answer. -/
theorem eventAt (A : Runs) (p : Policy) (s : Run A) (n : Nat) :
    event A p s n ↔
    (¬ CorrectAt p s.val n) ∧
    ∃ t : Run A, past s.val n = past t.val n ∧ s.val n ≠ t.val n := by
  constructor
  · intro loss
    refine ⟨eventNeedsError A p s n loss,?_⟩
    rcases loss with h|h
    · exact h.2.1
    · exact False.elim (h.2.2.2 h.2.2.1)
  · rintro ⟨bad,t,eq,ne⟩
    exact inclusion _ _ _ (binaryBridge _ _ _ ⟨⟨t,eq,ne⟩,⟨_,rfl,bad⟩⟩)

/-- A forced policy must lose on at least one conflicting member,
not necessarily on the realized member picked in advance. -/
theorem oneLoses (A : Runs) (p : Policy) (s t : Run A) (n : Nat)
    (eq : past s.val n = past t.val n) (ne : s.val n ≠ t.val n) :
    event A p s n ∨ event A p t n := by
  by_cases good : CorrectAt p s.val n
  · right
    apply (eventAt _ _ _ _).mpr
    exact ⟨fun other => ne (good.symm.trans ((congrArg p eq).trans other)),
            s,eq.symm,Ne.symm ne⟩
  · exact Or.inl ((eventAt _ _ _ _).mpr ⟨good,t,eq,ne⟩)

theorem conflictIff (A : Runs) (n : Nat) :
    Conflict A n ↔ ∀ p : Policy, ∃ s : Run A, event A p s n := by
  constructor
  · rintro ⟨s,t,eq,ne⟩ p
    rcases oneLoses A p s t n eq ne with h|h
    · exact ⟨s,h⟩
    · exact ⟨t,h⟩
  · intro all
    obtain ⟨s,h⟩ := all (fun _ => false)
    exact ⟨s,((eventAt _ _ _ _).mp h).2⟩

/-- No exercise of omniscience is assumed: the candidate predictor
checks whether the prefix admits a true continuation. Classical
existence, not an effective algorithm on arbitrary stream classes. -/
theorem perfectIff (A : Runs) : NoPerfect A ↔ ∃ n, Conflict A n := by
  classical
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    let p : Policy := fun h => decide (Can A h true)
    apply no
    refine ⟨p,?_⟩
    intro s n
    have possible : Can A (past s.val n) true ↔ s.val n = true := by
      unfold Can
      rw [pastLen]
      constructor
      · rintro ⟨t,mem,same,bit⟩
        exact Classical.byContradiction fun diff =>
          absent ⟨n,s,⟨t,mem⟩,same.symm,fun e => diff (e.trans bit)⟩
      · intro bit
        exact ⟨s.val,s.property,rfl,bit⟩
    simp [CorrectAt,p,possible]
  · rintro ⟨n,h⟩ ⟨p,ok⟩
    obtain ⟨s,bad⟩ := (conflictIff A n).mp h p
    exact eventNeedsError _ _ _ _ bad (ok s n)

/-- Logical non-immunity and no perfect prediction coincide in this
specific game, not by identifying a wrong bit with Collapse. -/
theorem nonImmunityIff (A : Runs) : I1 (event A) ↔ NoPerfect A := by
  rw [nonImmunity,perfectIff]
  constructor
  · intro all
    obtain ⟨s,n,h⟩ := all (fun _ => false)
    exact ⟨n,s,((eventAt _ _ _ _).mp h).2⟩
  · rintro ⟨n,h⟩ p
    obtain ⟨s,loss⟩ := (conflictIff _ _).mp h p
    exact ⟨s,n,loss⟩

theorem lateIff (A : Runs) :
    I3 (event A) ↔ ∀ k, ∃ n, k < n ∧ Conflict A n := by
  constructor
  · intro late k
    obtain ⟨s,n,lt,h⟩ := late (fun _ => false) k
    exact ⟨n,lt,s,((eventAt _ _ _ _).mp h).2⟩
  · intro late p k
    obtain ⟨n,lt,h⟩ := late k
    obtain ⟨s,bad⟩ := (conflictIff _ _).mp h p
    exact ⟨s,n,lt,bad⟩

/-- Within each current prefix, a failure remains possible now for any
fixed deterministic commitment. A new witness may be used at each step. -/
theorem possibilityAtPrefix (A : Runs) (h : Persistent A)
    (p : Policy) (s : Run A) (n : Nat) :
    ∃ t : Run A, past t.val n = past s.val n ∧ event A p t n := by
  have can : Can A (past s.val n) (!(p (past s.val n))) := by
    cases p (past s.val n)
    · exact (h.2 s n).1
    · exact (h.2 s n).2
  unfold Can at can
  rw [pastLen] at can
  obtain ⟨t,mem,eq,bit⟩ := can
  refine ⟨⟨t,mem⟩,eq,atFork _ _ _ _ (h.2 ⟨t,mem⟩ n) ?_⟩
  change p (past t n) ≠ t n
  rw [eq,bit]
  simp

theorem persistentLate (A : Runs) (h : Persistent A) : I3 (event A) := by
  intro p k
  obtain ⟨s,ok⟩ := h.1
  obtain ⟨t,_,bad⟩ := possibilityAtPrefix _ h p ⟨s,ok⟩ (k+1)
  exact ⟨t,k+1,Nat.lt_succ_self k,bad⟩

theorem eventuallyForks : Persistent EventuallyZero := by
  exact ⟨⟨fun _ => false,0,fun _ _ => rfl⟩,
    fun s n => ⟨finiteForks _ _ _,finiteForks _ _ _⟩⟩

theorem allForks : Persistent AllRuns := by
  have can (s : StreamOfBits) (n : Nat) (b : Bool) :
      Can AllRuns (past s n) b := by
    obtain ⟨t,_,eq,e⟩ := finiteForks s n b
    exact ⟨t,trivial,eq,e⟩
  exact ⟨⟨fun _ => false,trivial⟩,fun s n => ⟨can _ _ _,can _ _ _⟩⟩

def zero : Policy := fun _ => false

/-- Fixed family AND fixed policy. The failure pattern on the actual
run equals the bit pattern; the structural witness is an allowed twin. -/
theorem maskLaw (s : StreamOfBits) (n : Nat) :
    event AllRuns zero ⟨s,trivial⟩ n ↔ s n = true := by
  constructor
  · intro bad
    have e : false ≠ s n := eventNeedsError _ _ _ _ bad
    cases bit : s n
    · exact False.elim (e bit.symm)
    · rfl
  · intro yes
    exact atFork _ _ _ _ (allForks.2 ⟨s,trivial⟩ n)
      (fun wrong => Bool.false_ne_true (wrong.trans yes))

theorem exactFiniteOrInfinite (m : Nat) :
    Persistent AllRuns ∧
    (∃ s : Run AllRuns, ∀ n, event AllRuns zero s n ↔ n < m) ∧
    (∃ s : Run AllRuns, ∀ n, event AllRuns zero s n) := by
  refine ⟨allForks,⟨⟨fun n => decide (n < m),trivial⟩,?_⟩,
          ⟨⟨fun _ => true,trivial⟩,?_⟩⟩
  · intro n
    simp only [maskLaw,decide_eq_true_eq]
  · exact fun n => (maskLaw _ n).mpr rfl

theorem persistentYetFinite :
    Persistent EventuallyZero ∧ I3 (event EventuallyZero) ∧
    (∀ s : Run EventuallyZero, FiniteEvents (event EventuallyZero zero s)) ∧
    ¬ I4 (event EventuallyZero) := by
  refine ⟨eventuallyForks,persistentLate _ eventuallyForks,?_,lateNotRecurrent.2.2⟩
  intro s
  obtain ⟨k,tail⟩ := s.property
  exact ⟨k,fun n le bad => eventNeedsError _ _ _ _ bad (tail n le).symm⟩

/-- For each particular infinite trajectory there exists a rule matching it.
The rule may be chosen for that trajectory, not after each individual bit. -/
theorem pathCanBeMatched (A : Runs) (s : Run A) :
    ∃ p : Policy, ∀ n, ¬ event A p s n := by
  refine ⟨fun h => s.val h.length,fun n bad => eventNeedsError _ _ _ _ bad ?_⟩
  simp [CorrectAt,pastLen]

theorem notEveryPath (A : Runs) (live : ∃ t, A t) : ¬ I5 (event A) := by
  obtain ⟨s,h⟩ := live
  obtain ⟨p,ok⟩ := pathCanBeMatched A ⟨s,h⟩
  intro every
  obtain ⟨n,_,bad⟩ := every p ⟨s,h⟩ 0
  exact ok n bad

end RCC.Persistence

#print axioms RCC.Persistence.finiteIff
#print axioms RCC.Persistence.eventAt
#print axioms RCC.Persistence.oneLoses
#print axioms RCC.Persistence.conflictIff
#print axioms RCC.Persistence.perfectIff
#print axioms RCC.Persistence.nonImmunityIff
#print axioms RCC.Persistence.lateIff
#print axioms RCC.Persistence.possibilityAtPrefix
#print axioms RCC.Persistence.persistentLate
#print axioms RCC.Persistence.eventuallyForks
#print axioms RCC.Persistence.allForks
#print axioms RCC.Persistence.maskLaw
#print axioms RCC.Persistence.exactFiniteOrInfinite
#print axioms RCC.Persistence.persistentYetFinite
#print axioms RCC.Persistence.pathCanBeMatched
#print axioms RCC.Persistence.notEveryPath
