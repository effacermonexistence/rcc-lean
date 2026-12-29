import RCCPersistence

/-!
Cardinality in the full, not necessarily computable, binary-prefix model.
Compare Belot (arXiv:2005.04791), Props. 3.1--3.3 for eventual prediction.
This proof concerns the archived conflict event on an arbitrary admissible
class. It does not assume that every error is a structural event.
-/
namespace RCC.RunSize
open RCC.Temporal RCC.Paths RCC.Horizon RCC.Level RCC.Persistence

def Listed (A : Runs) : Prop :=
  ∃ L : Nat → StreamOfBits, ∀ s : Run A, ∃ i, L i = s.val

def serial : List Bool → Nat
  | [] => 0
  | true :: h => 2 * serial h + 1
  | false :: h => 2 * serial h + 2

theorem serialInj (h k : List Bool) (eq : serial h = serial k) : h = k := by
  induction h generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons b k => cases b <;> simp only [serial] at eq <;> omega
  | cons a h ih =>
    cases k with
    | nil => cases a <;> simp only [serial] at eq <;> omega
    | cons b k =>
      cases a <;> cases b <;> simp only [serial] at eq
      all_goals first | omega | exact congrArg (List.cons _) (ih k (by omega))

theorem pastEntry (s t : StreamOfBits) (n : Nat) (eq : past s n = past t n)
    (i : Nat) (lt : i < n) : s i = t i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := List.cons.inj eq
    by_cases e : i = n
    · rw [e]
      exact h.1
    · exact ih h.2 (by omega)

def Settled (A : Runs) (p : Policy) (s : Run A) (h : List Bool) :=
  past s.val h.length = h ∧ ∀ n, h.length ≤ n → ¬ event A p s n

/-- After the last conflict loss, a finite prefix identifies at most one
such continuation. At the first divergence, one would have to lose.
No normalization of the predictor on non-forking prefixes is required. -/
theorem uniqueTail (A : Runs) (p : Policy) (s t : Run A) (h : List Bool)
    (hs : Settled A p s h) (ht : Settled A p t h) : s.val = t.val := by
  have common : ∀ n, h.length ≤ n → past s.val n = past t.val n := by
    intro n le
    induction n with
    | zero =>
      rfl
    | succ n ih =>
      by_cases e : h.length = n+1
      · rw [← e]
        exact hs.1.trans ht.1.symm
      have hn : h.length ≤ n := by omega
      have before := ih hn
      have same : s.val n = t.val n := Classical.byContradiction fun d =>
        (oneLoses A p s t n before d).elim (hs.2 n hn) (ht.2 n hn)
      simp only [past,same,before]
  exact funext fun i => pastEntry _ _ (h.length+i+1) (common _ (by omega)) i (by omega)

/-- For each rule, every run with only finitely many events can be
assigned a natural number; the code is injective on that subset. -/
theorem finiteCodes (A : Runs) (p : Policy) :
    ∃ code : Run A → Nat, ∀ s t : Run A, FiniteEvents (event A p s) →
      FiniteEvents (event A p t) → code s = code t → s = t := by
  classical
  let h : Run A → List Bool := fun s =>
    if e : FiniteEvents (event A p s) then past s.val (Classical.choose e) else []
  have good (s : Run A) (fin : FiniteEvents (event A p s)) : Settled A p s (h s) := by
    simp only [h,dif_pos fin,Settled,pastLen]
    exact ⟨trivial,Classical.choose_spec fin⟩
  refine ⟨fun s => serial (h s),?_⟩
  intro s t fs ft eq
  have same := serialInj (h s) (h t) eq
  apply Subtype.ext
  apply uniqueTail A p s t (h s) (good s fs)
  rw [same]
  exact good t ft

theorem finiteAllListed (A : Runs) (p : Policy)
    (fin : ∀ s : Run A, FiniteEvents (event A p s)) : Listed A := by
  classical
  obtain ⟨code,one⟩ := finiteCodes A p
  let L : Nat → StreamOfBits := fun i =>
    if h : ∃ s, code s = i then (Classical.choose h).val else fun _ => false
  refine ⟨L,?_⟩
  intro s
  have h : ∃ t, code t = code s := ⟨s,rfl⟩
  refine ⟨code s,?_⟩
  unfold L
  rw [dif_pos h]
  exact congrArg Subtype.val (one _ _ (fin _) (fin _) (Classical.choose_spec h))

theorem leastIndex (P : Nat → Prop) (m : Nat) (h : P m) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases ex : ∃ j, j < m ∧ P j
    · obtain ⟨j,lt,hj⟩ := ex
      exact ih j lt hj
    · exact ⟨m,h,fun j hj => Nat.le_of_not_lt fun lt => ex ⟨j,lt,hj⟩⟩

/-- Every earlier, different candidate can be discarded after some finite
time. Duplicates need not be discarded. -/
theorem separateEarlier (L : Nat → StreamOfBits) (s : StreamOfBits) (m : Nat) :
    ∃ k, ∀ n, k ≤ n → ∀ i, i < m → past (L i) n = past s n → L i = s := by
  induction m with
  | zero => exact ⟨0,fun _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | succ m ih =>
    obtain ⟨k,good⟩ := ih
    by_cases e : L m = s
    · refine ⟨k,?_⟩
      intro n kn i lt eq
      by_cases same : i = m
      · exact same.symm ▸ e
      · exact good n kn i (by omega) eq
    have diff : ∃ i, L m i ≠ s i := Classical.byContradiction fun no =>
      e (funext fun i => Classical.byContradiction fun d => no ⟨i,d⟩)
    obtain ⟨j,ne⟩ := diff
    refine ⟨k+j+1,?_⟩
    intro n bound i lt eq
    by_cases same : i = m
    · subst i
      exact False.elim (ne (pastEntry _ _ n eq j (by omega)))
    · exact good n (by omega) i (by omega) eq

/-- Choose the least index matching the observed prefix. This existence
argument is not an implementation for noncomputably presented classes. -/
theorem listedPredictable (A : Runs) (listed : Listed A) :
    ∃ p : Policy, ∀ s : Run A, ∃ k, ∀ n, k ≤ n → CorrectAt p s.val n := by
  classical
  obtain ⟨L,cover⟩ := listed
  let matchesAt := fun (h : List Bool) (i : Nat) => past (L i) h.length = h
  let choiceAt := fun h => ∃ i, matchesAt h i ∧ ∀ j, matchesAt h j → i ≤ j
  let p : Policy := fun h =>
    if ex : choiceAt h then L (Classical.choose ex) h.length else false
  refine ⟨p,?_⟩
  intro s
  obtain ⟨m,hm⟩ := cover s
  obtain ⟨k,sep⟩ := separateEarlier L s.val m
  refine ⟨k,?_⟩
  intro n kn
  let h := past s.val n
  have len : h.length = n := pastLen s.val n
  have yes : matchesAt h m := by unfold matchesAt; rw [len,hm]
  have ex : choiceAt h := leastIndex (matchesAt h) m yes
  let i := Classical.choose ex
  have matchI : matchesAt h i := (Classical.choose_spec ex).1
  have le : i ≤ m := (Classical.choose_spec ex).2 m yes
  have correct : L i = s.val := by
    by_cases eq : i = m
    · rw [eq,hm]
    unfold matchesAt at matchI
    rw [len] at matchI
    exact sep n kn i (by omega) matchI
  change p h = s.val n
  unfold p
  rw [dif_pos ex,len]
  exact congrFun correct n

/-- Exact criterion for Q5 under the archived deterministic next-bit game. -/
theorem recurrenceIffUnlisted (A : Runs) : I4 (event A) ↔ ¬ Listed A := by
  constructor
  · intro recur listed
    obtain ⟨p,ok⟩ := listedPredictable A listed
    obtain ⟨s,bad⟩ := recur p
    obtain ⟨k,good⟩ := ok s
    obtain ⟨n,lt,loss⟩ := bad k
    exact eventNeedsError _ _ _ _ loss (good n (Nat.le_of_lt lt))
  · intro no p
    apply Classical.byContradiction
    intro absent
    exact no (finiteAllListed A p (fun s => (finiteIff _).mpr (fun r => absent ⟨s,r⟩)))

end RCC.RunSize

#print axioms RCC.RunSize.serialInj
#print axioms RCC.RunSize.pastEntry
#print axioms RCC.RunSize.uniqueTail
#print axioms RCC.RunSize.finiteCodes
#print axioms RCC.RunSize.finiteAllListed
#print axioms RCC.RunSize.leastIndex
#print axioms RCC.RunSize.separateEarlier
#print axioms RCC.RunSize.listedPredictable
#print axioms RCC.RunSize.recurrenceIffUnlisted
