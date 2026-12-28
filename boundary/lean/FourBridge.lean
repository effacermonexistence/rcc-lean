import Observer

/-! Compare with the archived, unchanged Four. Do not silently identify
a missing raw-state decoder with absence of a stable, authoritative frame. -/
namespace RCC.Observer.Bridges
open RCC.Observer RCC.Audit
variable {S V I E Q P : Type}

/-- For inhabited S, the exact content of the older A3 test.
Nonemptiness matters because an unreachable view may need a default. -/
theorem oldA3Iff [Nonempty S] (v : S → V) :
    NoDecoder v ↔ Hidden v id := by
  rw [hiddenIff]
  constructor
  · intro no sep
    exact no ((RCC.exactCriterion v id).mpr sep)
  · rintro fail ⟨f,ok⟩
    exact fail ((RCC.exactCriterion v id).mp ⟨f,ok⟩)

/-- If the two facets exhaust the state, either hidden facet (not necessarily
both) is equivalent to no total decoder. This exhaustiveness is explicit. -/
theorem oldA3Either [Nonempty S] (v : S → V) (inside : S → I) (outside : S → E)
    (cover : ∀ a b, inside a = inside b → outside a = outside b → a = b) :
    NoDecoder v ↔ Hidden v inside ∨ Hidden v outside := by
  constructor
  · intro no
    obtain ⟨a,b,e,ne⟩ := (oldA3Iff v).mp no
    by_cases h : inside a = inside b
    · exact Or.inr ⟨a,b,e,fun same => ne (cover a b h same)⟩
    · exact Or.inl ⟨a,b,e,h⟩
  · rintro (h|h)
    · exact hidden_noDecoder _ _ h
    · exact hidden_noDecoder _ _ h

/-- A1 alone or A2 alone (archived reading) blocks the global goal in
every class. Nothing here forces all policies to answer every question. -/
theorem oneHiddenEnough (v : S → V) (inside : S → I) (outside : S → E)
    (run : P → V → Bool) (h : Hidden v inside ∨ Hidden v outside) :
    ¬ Universal v id run := by
  intro ok
  have sep := ((universalIff v id run).mp ok).1
  rcases h with h|h
  · exact (hiddenIff _ _).mp h (fun a b eq => congrArg inside (sep a b eq))
  · exact (hiddenIff _ _).mp h (fun a b eq => congrArg outside (sep a b eq))

theorem oldFourSuffices (v : S → V) (inside : S → I) (outside : S → E)
    (p : Local Q V) (h : Four v inside outside p) (run : P → V → Bool) :
    ¬ Universal v id run :=
  oneHiddenEnough v inside outside run (Or.inl h.1)

/-- A resource-relative version of a hidden Boolean property, even if
it is not hidden in the sense of the old A1/A2. -/
theorem infeasibleFeature (v : S → V) (feature : S → Bool) (run : P → V → Bool)
    (h : ¬ Exact v feature run) : ¬ Universal v id run := by
  rintro ⟨compile,ok⟩
  exact h ⟨compile feature, ok feature⟩

/-- The joint collision can live in time/history, not in either of the
two chosen components. Both recorded components here vary and are seen. -/
theorem omittedState :
    ∃ v : (Bool × Bool) × Bool → Bool × Bool,
      NoDecoder v ∧ ¬ Hidden v (fun s => s.1.1) ∧ ¬ Hidden v (fun s => s.1.2) := by
  refine ⟨Prod.fst,hidden_noDecoder _ Prod.snd
    ⟨((true,false),true),((true,false),false),rfl,by decide⟩,?_,?_⟩
  · rintro ⟨a,b,h,ne⟩
    exact ne (congrArg Prod.fst h)
  · rintro ⟨a,b,h,ne⟩
    exact ne (congrArg Prod.snd h)

/-- A1 alone is possible, and exchanging the two coordinates witnesses
A2 alone. The commitment policy does not enter these two predicates. -/
theorem independentFacets :
    let a : Bool × Bool → Bool := Prod.fst
    let b : Bool × Bool → Bool := Prod.snd
    (Hidden b a ∧ ¬ Hidden b b) ∧ (Hidden a b ∧ ¬ Hidden a a) := by
  exact ⟨⟨⟨(true,true),(false,true),rfl,by decide⟩,
    fun ⟨_,_,e,d⟩ => d e⟩,
    ⟨⟨(true,true),(true,false),rfl,by decide⟩,fun ⟨_,_,e,d⟩ => d e⟩⟩

/-- A4 as a duty to commit: the alternatives are an actual hold or an
actual wrong commitment. If the rule commits throughout, its total behavior
on reachable views must be realizable in the stipulated class. -/
theorem holdOrWrong (v : S → V) (y : S → Bool) (run : P → V → Bool)
    (h : ¬ Exact v y run) (p : V → Option Bool)
    (admitted : (∀ s, p (v s) ≠ none) → ∃ c, ∀ s, p (v s) = some (run c (v s))) :
    (∃ s, p (v s) = none) ∨ ∃ s b, p (v s) = some b ∧ b ≠ y s := by
  by_cases hold : ∃ s, p (v s) = none
  · exact Or.inl hold
  obtain ⟨c,agree⟩ := admitted (fun s eq => hold ⟨s,eq⟩)
  right
  apply Classical.byContradiction
  intro no
  exact h ⟨c,fun s => Classical.byContradiction fun ne => no ⟨s,_,agree s,ne⟩⟩

/-- An actual information collision and forced Boolean output suffice for
the information branch of the *old* Collapse envelope, even with modes. -/
theorem collisionToOldCollapse {W : Type} (v : S → V) (t : S → W)
    (h : Hidden v t) :
    ∃ q : W → Bool, ∀ r : RCC.Fidelity.Rule V, (∀ s, (r (v s)).output ≠ none) →
      ∃ s, RCC.Fidelity.Collapse ⟨v,fun a => q (t a),v⟩ r s := by
  classical
  obtain ⟨a,b,same,ne⟩ := h
  let q := fun w => if w = t a then true else false
  have diff : q (t a) ≠ q (t b) := by simp [q,Ne.symm ne]
  refine ⟨q,?_⟩
  intro r must
  rcases RCC.Fidelity.pairCollapse ⟨v,fun s => q (t s),v⟩ r a b same diff (must a) with ha|hb
  · exact ⟨a,ha⟩
  · exact ⟨b,hb⟩

/-- With adequate data, a costly decision error is NOT automatically an
event in the historical Collapse definition. No finer view in this test. -/
theorem computationAloneNotOldCollapse (v : S → V) (y : S → Bool)
    (sep : Separates v y) (r : RCC.Fidelity.Rule V) (s : S) :
    ¬ RCC.Fidelity.Collapse ⟨v,y,v⟩ r s := by
  rintro (h | h)
  · obtain ⟨t,e,ne⟩ := h.2.1
    exact ne (sep s t e)
  · obtain ⟨t,eq,ne⟩ := h.2.1
    exact ne eq

end RCC.Observer.Bridges

#print axioms RCC.Observer.Bridges.oldA3Iff
#print axioms RCC.Observer.Bridges.oldA3Either
#print axioms RCC.Observer.Bridges.oneHiddenEnough
#print axioms RCC.Observer.Bridges.oldFourSuffices
#print axioms RCC.Observer.Bridges.infeasibleFeature
#print axioms RCC.Observer.Bridges.omittedState
#print axioms RCC.Observer.Bridges.independentFacets
#print axioms RCC.Observer.Bridges.holdOrWrong
#print axioms RCC.Observer.Bridges.collisionToOldCollapse
#print axioms RCC.Observer.Bridges.computationAloneNotOldCollapse
