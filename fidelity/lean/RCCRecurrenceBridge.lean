import RCCWitnesses
import RCCInevitability
import RCCRecurrence

namespace RCC.Paths
open RCC.Fidelity RCC.Temporal RCC.Horizon RCC.Level

/-- A is the admissible infinite trajectory class. Histories are exact,
reverse-ordered earlier observations. The current bit is not disclosed. -/
def Can (A : Runs) (h : List Bool) (b : Bool) :=
  ∃ s, A s ∧ past s h.length = h ∧ s h.length = b
def Fork (A : Runs) (h : List Bool) := Can A h true ∧ Can A h false
def Closed (A : Runs) :=
  ∀ s, (∀ n, ∃ t, A t ∧ past t n = past s n) → A s
def OftenFork (A : Runs) := ∀ s, A s → Recurs (fun n => Fork A (past s n))

def episode (A : Runs) (n : Nat) : Task {s // A s} (List Bool) :=
  ⟨fun s => past s.val n, fun s => s.val n, fun s => past s.val n⟩
def prediction (p : Policy) : Rule (List Bool) := fun h => {output := some (p h)}
def event (A : Runs) (p : Policy) (s : {s // A s}) (n : Nat) :=
  Collapse (episode A n) (prediction p) s

theorem pastLen (s : StreamOfBits) (n : Nat) : (past s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [past,ih]

theorem atFork (A : Runs) (s : {s // A s}) (p : Policy) (n : Nat)
    (fork : Fork A (past s.val n)) (bad : ¬ CorrectAt p s.val n) :
    event A p s n := by
  have can : Can A (past s.val n) (p (past s.val n)) := by
    cases p (past s.val n)
    · exact fork.2
    · exact fork.1
  unfold Can at can
  rw [pastLen] at can
  obtain ⟨t,ad,eq,ht⟩ := can
  refine inclusion _ _ _ (binaryBridge _ _ _ ⟨⟨⟨t,ad⟩,eq.symm,?_⟩,
    ⟨p (past s.val n),rfl,bad⟩⟩)
  exact fun e => bad (ht.symm.trans e.symm)

theorem eventNeedsError (A : Runs) (p : Policy) (s : {s // A s}) (n : Nat)
    (h : event A p s n) : ¬ CorrectAt p s.val n := by
  intro ok
  rcases h with loss | loss
  · exact errorNotCorrect _ _ loss.2.2 (congrArg some ok)
  · exact loss.2.2.2 loss.2.2.1

/-- At each history choose the opposite bit only if it is possible.
This is a mathematical adversarial choice, not a future predictor. -/
noncomputable def step (A : Runs) (p : Policy) (h : List Bool) : Bool := by
  classical
  exact if Can A h (!p h) then !p h else p h

theorem stepFeasible (A : Runs) (p : Policy) (h : List Bool)
    (possible : ∃ b, Can A h b) : Can A h (step A p h) := by
  classical
  unfold step
  split
  · assumption
  · rename_i no
    obtain ⟨b,hb⟩ := possible
    have eq : b = p h := by
      by_cases e : b = p h
      · exact e
      · have opposite : b = !(p h) := by cases b <;> cases hp : p h <;> simp_all
        exact False.elim (no (opposite ▸ hb))
    exact eq ▸ hb

theorem pathAdmitted (A : Runs) (live : ∃ t, A t) (closed : Closed A)
    (p : Policy) (s : StreamOfBits) (eq : ∀ n, CorrectAt (step A p) s n) : A s := by
  apply closed s
  intro n
  induction n with
  | zero =>
    obtain ⟨t,ht⟩ := live
    exact ⟨t,ht,rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,matchPast⟩ := ih
    have pos : Can A (past s n) (t n) := by
      unfold Can
      rw [pastLen]
      exact ⟨t,ht,matchPast,rfl⟩
    have can := stepFeasible A p _ ⟨_,pos⟩
    unfold Can at can
    rw [pastLen, show step A p (past s n) = s n from eq n] at can
    obtain ⟨u,hu,h1,h2⟩ := can
    refine ⟨u,hu,?_⟩
    change u n :: past u n = s n :: past s n
    rw [h1,h2]

/-- The new environmental premises do not refer to errors. Forks can be
arbitrarily sparse. Closure assembles the finite witnesses into one run. -/
theorem recurrentConflict (A : Runs) (live : ∃ s, A s) (closed : Closed A)
    (often : OftenFork A) : I4 (event A) := by
  classical
  intro p
  obtain ⟨s,eq⟩ := possiblePersistentSuccess (step A p)
  have adm := pathAdmitted A live closed p s eq
  refine ⟨⟨s,adm⟩, ?_⟩
  intro k
  obtain ⟨n,lt,fork⟩ := often s adm k
  refine ⟨n,lt,atFork _ _ _ _ fork ?_⟩
  have opp : Can A (past s n) (!p (past s n)) := by
    cases p (past s n)
    · exact fork.1
    · exact fork.2
  have h : step A p (past s n) = s n := eq n
  unfold step at h
  rw [if_pos opp] at h
  intro ok
  have e : (!(p (past s n))) = p (past s n) := h.trans (Eq.symm ok)
  cases hx : p (past s n) <;> rw [hx] at e <;> contradiction

/-- Every finite prefix has both continuations, yet the limit need not
belong to the environment. The discarded infinite path matters. -/
def withBit (s : StreamOfBits) (n : Nat) (b : Bool) : StreamOfBits :=
  fun i => if i < n then s i else if i = n then b else false

theorem finiteForks (s : StreamOfBits) (n : Nat) (b : Bool) :
    Can EventuallyZero (past s n) b := by
  unfold Can
  rw [pastLen]
  refine ⟨withBit s n b, ⟨n+1,?_⟩, ?_, by simp [withBit]⟩
  · intro i hi
    simp [withBit,show ¬ i < n by omega,show i ≠ n by omega]
  · suffices h : ∀ j, j ≤ n → past (withBit s n b) j = past s j from h n (Nat.le_refl _)
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro le
      have lt : j < n := le
      change withBit s n b j :: past (withBit s n b) j = s j :: past s j
      rw [ih (Nat.le_of_lt lt),show withBit s n b j = s j from if_pos lt]

theorem lateNotRecurrent :
    OftenFork EventuallyZero ∧ I3 (event EventuallyZero) ∧ ¬ I4 (event EventuallyZero) := by
  refine ⟨fun s _ k => ⟨k+1,Nat.lt_succ_self _,finiteForks _ _ _,finiteForks _ _ _⟩,?_,?_⟩
  · intro p k
    obtain ⟨s,adm,misses⟩ := noUniformHorizon p (k+2)
    exact ⟨⟨s,adm⟩,k+1,Nat.lt_succ_self _,
      atFork _ _ _ _ ⟨finiteForks _ _ _,finiteForks _ _ _⟩ (misses _ (Nat.lt_succ_self _))⟩
  · intro h
    obtain ⟨s,recurs⟩ := h (fun _ => false)
    obtain ⟨k,tail⟩ := s.property
    obtain ⟨n,lt,eventHere⟩ := recurs k
    exact eventNeedsError _ _ _ _ eventHere (tail n (Nat.le_of_lt lt)).symm

theorem closureMissing : ¬ Closed EventuallyZero := by
  intro h
  exact lateNotRecurrent.2.2 (recurrentConflict _ ⟨fun _ => false,0,fun _ _ => rfl⟩ h
    lateNotRecurrent.1)

theorem realizedGap : I4 (event AllRuns) ∧ ¬ I5 (event AllRuns) := by
  have often : OftenFork AllRuns := by
    intro s _ k
    have can (b : Bool) : Can AllRuns (past s (k+1)) b := by
      have h := finiteForks s (k+1) b
      obtain ⟨t,_,u,v⟩ := h
      exact ⟨t,trivial,u,v⟩
    exact ⟨k+1,Nat.lt_succ_self _,can true,can false⟩
  refine ⟨recurrentConflict _ ⟨fun _ => false,trivial⟩ (fun _ _ => trivial) often, ?_⟩
  intro every
  obtain ⟨_,_,bad⟩ := every (fun _ => false) ⟨fun _ => false,trivial⟩ 0
  exact eventNeedsError _ _ _ _ bad rfl

end RCC.Paths
#print axioms RCC.Paths.pastLen
#print axioms RCC.Paths.atFork
#print axioms RCC.Paths.eventNeedsError
#print axioms RCC.Paths.stepFeasible
#print axioms RCC.Paths.pathAdmitted
#print axioms RCC.Paths.recurrentConflict
#print axioms RCC.Paths.finiteForks
#print axioms RCC.Paths.lateNotRecurrent
#print axioms RCC.Paths.closureMissing
#print axioms RCC.Paths.realizedGap
