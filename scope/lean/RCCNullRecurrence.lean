import RCCRunSize

/-!
A null ideal is not a probability measure. For a fixed countably additive
law on binary paths, "is contained in a measurable null set" supplies one.
No integration, stochastic-process theorem, or learned distribution is
assumed. Changing the law with the policy changes the assertion.
-/
namespace RCC.NullRecurrence
open RCC.Temporal RCC.Paths RCC.Horizon RCC.Level RCC.Persistence RCC.RunSize

structure SmallSets (X : Type) where
  small : (X → Prop) → Prop
  empty : small (fun _ => False)
  proper : ¬ small (fun _ => True)
  down : ∀ E F, small F → (∀ x, E x → F x) → small E
  union : ∀ E : Nat → X → Prop, (∀ i, small (E i)) → small (fun x => ∃ i, E i x)

variable {A : Runs}

def Singletons (N : SmallSets (Run A)) : Prop :=
  ∀ s, N.small (fun t => t = s)

def PerRule (N : SmallSets (Run A)) : Prop :=
  ∀ p : Policy, N.small (fun s => ¬ Recurs (event A p s))

def Shared (N : SmallSets (Run A)) : Prop :=
  N.small (fun s => ¬ ∀ p : Policy, Recurs (event A p s))

/-- For each p the exceptional set is countable. The law, if any,
is fixed on the admissible streams; no fair-coin assumption is used. -/
theorem singletonSufficient (N : SmallSets (Run A)) (singles : Singletons N) :
    PerRule N := by
  intro p
  obtain ⟨code,unique⟩ := finiteCodes A p
  let E := fun i s => FiniteEvents (event A p s) ∧ code s = i
  have each (i : Nat) : N.small (E i) := by
    by_cases h : ∃ s, E i s
    · obtain ⟨s,fs,es⟩ := h
      exact N.down _ _ (singles s)
        (fun t ht => unique t s ht.1 fs (ht.2.trans es.symm))
    · exact N.down _ _ N.empty (fun t ht => h ⟨t,ht⟩)
  exact N.down _ _ (N.union E each)
    (fun s quiet => ⟨code s,(finiteIff _).mpr quiet,rfl⟩)

/-- A path of nonzero mass has its own hard-wired matching rule. -/
theorem singletonNecessary (N : SmallSets (Run A)) (h : PerRule N) :
    Singletons N := by
  intro s
  obtain ⟨p,matchPath⟩ := pathCanBeMatched A s
  apply N.down _ _ (h p)
  rintro t rfl recur
  obtain ⟨n,_,bad⟩ := recur 0
  exact matchPath n bad

theorem perRuleIff (N : SmallSets (Run A)) : PerRule N ↔ Singletons N :=
  ⟨singletonNecessary N,singletonSufficient N⟩

/-- One probability-one set on which every policy loses recurrently
would have to contain at least one path. There is no such path. -/
theorem noShared (N : SmallSets (Run A)) : ¬ Shared N := by
  intro h
  apply N.proper
  apply N.down _ _ h
  intro s _ all
  obtain ⟨p,ok⟩ := pathCanBeMatched A s
  obtain ⟨n,_,bad⟩ := all p 0
  exact ok n bad

theorem perRuleImpliesWitness (N : SmallSets (Run A)) (h : PerRule N) :
    I4 (event A) := by
  intro p
  apply Classical.byContradiction
  intro no
  exact N.proper (N.down _ _ (h p) (fun s _ recurs => no ⟨s,recurs⟩))

/-- A point mass demonstrates why recurrent witnesses are not a law. -/
def atPath (s : Run A) : SmallSets (Run A) where
  small := fun E => ¬ E s
  empty := fun h => h
  proper := fun h => h trivial
  down := fun _ _ nf sub he => nf (sub s he)
  union := fun _ h ex => let ⟨i,hi⟩ := ex; h i hi

theorem witnessNotLaw :
    I4 (event AllRuns) ∧ ¬ PerRule (atPath (A:=AllRuns) ⟨fun _ => false,trivial⟩) := by
  refine ⟨realizedGap.1,?_⟩
  intro h
  exact (singletonNecessary _ h ⟨fun _ => false,trivial⟩) rfl

/-- Preserve the distinction between a structural event and an indicator.
Even the infinite sequence of losses below has no hit under this
particular matched trace and the seven archived detectors. -/
theorem silentLosses :
    ∃ s : Run AllRuns, ∀ n,
      event AllRuns zero s n ∧
      ¬ ∃ j, RCC.Fidelity.Signal (prediction zero (past s.val n))
         (prediction zero (past s.val n)) True j := by
  refine ⟨⟨fun _ => true,trivial⟩,?_⟩
  intro n
  refine ⟨(maskLaw _ n).mpr rfl,?_⟩
  rintro ⟨j,h⟩
  exact RCC.Fidelity.stableNoTag j h

/-- A pointwise coverage assumption transfers recurrence only to the
union of indicators. It does not choose one particular indicator. -/
theorem coveredRecurrence {X : Type} (f : Nat → Prop) (tag : X → Nat → Prop)
    (cover : ∀ n, f n → ∃ j, tag j n) (h : Recurs f) :
    Recurs (fun n => ∃ j, tag j n) := by
  intro k
  obtain ⟨n,lt,hf⟩ := h k
  exact ⟨n,lt,cover n hf⟩

end RCC.NullRecurrence

#print axioms RCC.NullRecurrence.singletonSufficient
#print axioms RCC.NullRecurrence.singletonNecessary
#print axioms RCC.NullRecurrence.perRuleIff
#print axioms RCC.NullRecurrence.noShared
#print axioms RCC.NullRecurrence.perRuleImpliesWitness
#print axioms RCC.NullRecurrence.witnessNotLaw
#print axioms RCC.NullRecurrence.silentLosses
#print axioms RCC.NullRecurrence.coveredRecurrence
