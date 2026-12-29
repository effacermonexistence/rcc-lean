import RCCNullRecurrence

/-! Counts on [0,N), using the actual event and a fixed policy. -/
namespace RCC.Counts
open RCC.Persistence RCC.Temporal RCC.Paths RCC.Level RCC.Horizon

noncomputable def count (e : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => by
    classical
    exact count e n + if e n then 1 else 0

theorem blockCount (m N : Nat) :
    count (event AllRuns zero ⟨fun n => decide (n < m),trivial⟩) N = min N m := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    rw [count,ih]
    simp only [maskLaw,decide_eq_true_eq]
    split <;> omega

theorem everyCount (N : Nat) :
    count (event AllRuns zero ⟨fun _ => true,trivial⟩) N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [count,ih]
    simp [maskLaw]

/-- Same possibility at each global time does not imply possibility from
each reachable history. After a true pulse no second pulse is allowed. -/
theorem onePulse :
    (∀ n, Conflict RCC.Audit.allowed n) ∧ ¬ Persistent RCC.Audit.allowed := by
  obtain ⟨quietOK,alts,_⟩ := RCC.Audit.perpetualAmbiguityWithoutRecurrence
  constructor
  · intro n
    obtain ⟨t,ad,eq,d⟩ := alts n
    exact ⟨⟨_,quietOK⟩,⟨t,ad⟩,eq,d⟩
  · intro h
    let x : Run RCC.Audit.allowed := ⟨RCC.Audit.pulse 0,Or.inr ⟨0,rfl⟩⟩
    have yes := (h.2 x 1).1
    unfold Can at yes
    rw [pastLen] at yes
    obtain ⟨s,adm,same,next⟩ := yes
    have first : s 0 = true := RCC.RunSize.pastEntry s x.val 1 same 0 (by decide)
    have eq := RCC.Audit.atMostOneMistake s adm 0 1
      (fun correct => Bool.false_ne_true (correct.trans first))
      (fun correct => Bool.false_ne_true (correct.trans next))
    contradiction

/-- A one-time fork, on genuine infinite histories. Q2 without Q4. -/
def initialOnly : Runs := fun s => ∀ n, 0 < n → s n = false

theorem initialFork : NoPerfect initialOnly ∧ ¬ I3 (event initialOnly) := by
  constructor
  · apply (perfectIff _).mpr
    have h : initialOnly (RCC.Audit.pulse 0) :=
      fun n pos => by simp [RCC.Audit.pulse, Nat.ne_of_gt pos]
    exact ⟨0,⟨fun _ => false,fun _ _ => rfl⟩,⟨_,h⟩,rfl,Bool.false_ne_true⟩
  · intro late
    obtain ⟨n,pos,a,b,_,diff⟩ := (lateIff _).mp late 0
    exact diff ((a.property n pos).trans (b.property n pos).symm)

/-- Restate the two tail quantifiers, with all dependencies explicit.
No common safe cutoff versus no run-dependent safe cutoff. -/
theorem tailDistinction (A : Runs) :
    (I3 (event A) ↔ ¬ ∃ p k, ∀ s : Run A, ∀ n, k < n → ¬ event A p s n) ∧
    (I4 (event A) ↔ ¬ ∃ p, ∀ s : Run A, FiniteEvents (event A p s)) := by
  constructor
  · constructor
    · rintro late ⟨p,k,tail⟩
      obtain ⟨s,n,lt,bad⟩ := late p k
      exact tail s n lt bad
    · intro no p k
      apply Classical.byContradiction
      intro absent
      exact no ⟨p,k,fun s n lt e => absent ⟨s,n,lt,e⟩⟩
  · constructor
    · rintro bad ⟨p,fin⟩
      obtain ⟨s,recur⟩ := bad p
      exact (finiteIff _).mp (fin s) recur
    · intro no p
      apply Classical.byContradiction
      intro absent
      exact no ⟨p,fun s => (finiteIff _).mpr (fun h => absent ⟨s,h⟩)⟩

end RCC.Counts

#print axioms RCC.Counts.blockCount
#print axioms RCC.Counts.everyCount
#print axioms RCC.Counts.onePulse
#print axioms RCC.Counts.initialFork
#print axioms RCC.Counts.tailDistinction
