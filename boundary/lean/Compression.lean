import Results

/-!
Primary RCC question. Quantify over observers, not over any named substrate.
The old Four is used literally. The single information premise is about
situations, not correctness, error, solvability or an assumed hard question.
It compresses what is needed to preclude universal accuracy, NOT every
semantic aspect of the four conditions.
-/
namespace RCC.Observer.Compression
open RCC.Observer RCC.Audit RCC.FourCheck
variable {S V I E : Type}

/-- The one candidate axiom, at the boundary of all jointly usable information. -/
def Residual (v : S → V) : Prop := ∃ a b, v a = v b ∧ a ≠ b

def Forced (v : S → V) (p : Local (S → Bool) V) : Prop :=
  ∀ q s, p q (v s) ≠ none

def GloballyExact (v : S → V) : Prop :=
  ∃ p : Local (S → Bool) V, Perfect v (fun q s => q s) p

/-- Exactly the older Four, with no new mathematical premise. -/
theorem fourToOne (v : S → V) (inner : S → I) (outer : S → E)
    (p : Local (S → Bool) V) (h : Four v inner outer p) : Residual v := by
  obtain ⟨a,b,same,diff⟩ := h.1
  exact ⟨a,b,same,fun e => diff (congrArg inner e)⟩

/-- No hidden conflict about an answer is assumed; construct a question
from the two situations. The reverse direction uses the archived decoder
existence result. This is equivalence with a conclusion, not with Four. -/
theorem oneIffImpossible (v : S → V) : Residual v ↔ ¬ GloballyExact v := by
  constructor
  · rintro ⟨a,b,same,ne⟩ yes
    exact ne ((globalIffInjective v).mp yes a b same)
  · intro no
    apply Classical.byContradiction
    intro absent
    exact no ((globalIffInjective v).mpr (fun a b eq =>
      Classical.byContradiction fun ne => absent ⟨a,b,eq,ne⟩))

/-- Same fixed question for every committing procedure. Forced is explicit;
a pure information axiom cannot compel the act of answering. -/
theorem oneIffForcedMiss (v : S → V) :
    Residual v ↔ ∃ q : S → Bool, ∀ p : Local (S → Bool) V, Forced v p →
      ∃ s y, p q (v s) = some y ∧ y ≠ q s := by
  classical
  constructor
  · rintro ⟨a,b,same,ne⟩
    let q : S → Bool := fun x => if x = a then true else false
    have diff : q a ≠ q b := by simp [q,Ne.symm ne]
    refine ⟨q,?_⟩
    intro p must
    cases e : p q (v a) with
    | none => exact False.elim (must q a e)
    | some y =>
      by_cases eq : y = q a
      · exact ⟨b,y,(congrArg (p q) same.symm).trans e,fun h => diff (eq.symm.trans h)⟩
      · exact ⟨a,y,e,eq⟩
  · rintro ⟨q,bad⟩
    apply (oneIffImpossible v).mpr
    rintro ⟨p,ok⟩
    obtain ⟨s,y,out,ne⟩ := bad p (fun t s => by rw [ok]; simp)
    exact ne (Option.some.inj (out.symm.trans (ok q s)))

/-- A heterogeneous observer may have its own world, channels, internal and
external features. No opacity or impossibility premise in this structure. -/
structure ObserverSpec where
  State : Type
  Channel : Type
  Reading : Channel → Type
  sense : ∀ j, State → Reading j
  Internal : Type
  External : Type
  inner : State → Internal
  outer : State → External
  act : Local (State → Bool) (∀ j, Reading j)

def total (o : ObserverSpec) := Pool o.sense
def four (o : ObserverSpec) := Four (total o) o.inner o.outer o.act

/-- Per-observer chain. The evidence pair is common to every channel.
The actual wrong commitment is witnessed for the given forced policy. -/
theorem observerChain (o : ObserverSpec) (h : four o) :
    (∃ a b, (∀ j, o.sense j a = o.sense j b) ∧ a ≠ b) ∧
    ¬ GloballyExact (total o) ∧
    ∃ q s y, o.act q (total o s) = some y ∧ y ≠ q s := by
  have one := fourToOne (total o) o.inner o.outer o.act h
  obtain ⟨q,bad⟩ := (oneIffForcedMiss (total o)).mp one
  exact ⟨(poolCriterion o.sense id).mp one,
    (oneIffImpossible (total o)).mp one,⟨q,bad o.act h.2.2.2⟩⟩

/-- Substrate-independent quantification. The range of 'embedded' is a
parameter, not defined to mean blindness. Universal applicability is the
author's postulate here, NOT a theorem about physical observers. -/
theorem allEmbedded (embedded : ObserverSpec → Prop)
    (premises : ∀ o, embedded o → four o) :
    ∀ o, embedded o → Residual (total o) ∧ ¬ GloballyExact (total o) := by
  intro o member
  have one := fourToOne _ _ _ _ (show Four (total o) o.inner o.outer o.act from
    premises o member)
  exact ⟨one,(oneIffImpossible _).mp one⟩

/-- Older observations may be fully pooled. Protect the result against
arbitrary new computation, including variants with a common execution mode. -/
theorem oneBlocksRobust {Code Mode : Type} (v : S → V) (one : Residual v)
    (legal : S → Mode → Prop) (run : Code → Mode → V → Bool)
    (m₀ : Mode) (base : ∀ s, legal s m₀) :
    ¬ Robustness.Robust v id legal run := by
  intro ok
  obtain ⟨a,b,e,d⟩ := one
  exact d (((Robustness.robustIff v id legal run m₀ base).mp ok).1 a b e)

/-- Neither a surrogate with one concealed facet nor a refusal to answer
is a faithful inverse to the four assumptions. Here we even keep A4. -/
theorem reverseFails :
    let v : Bool × Bool → Bool := Prod.fst
    let p : Local (Bool × Bool → Bool) Bool := fun _ _ => some false
    Residual v ∧ Forced v p ∧ ¬ Four v Prod.fst Prod.snd p := by
  refine ⟨⟨(false,true),(false,false),rfl,by decide⟩,fun _ _ e => by contradiction,?_⟩
  intro h
  obtain ⟨_,_,eq,ne⟩ := h.1
  exact ne eq

/-- A counterexample to ANY policy-independent equivalence with Four,
not just to the converse for Residual. The same observer information
admits both a forced and a holding policy. -/
theorem cannotRecoverA4 :
    ¬ ∃ info : (Bool × Bool → Unit) → Prop,
      ∀ (v : Bool × Bool → Unit) (p : Local (Bool × Bool → Bool) Unit),
        info v ↔ Four v Prod.fst Prod.snd p := by
  rintro ⟨info,h⟩
  let v : Bool × Bool → Unit := fun _ => ()
  let yes : Local (Bool × Bool → Bool) Unit := fun _ _ => some true
  let hold : Local (Bool × Bool → Bool) Unit := fun _ _ => none
  have hi : Hidden v Prod.fst := ⟨(false,true),(true,true),rfl,by decide⟩
  have he : Hidden v Prod.snd := ⟨(true,false),(true,true),rfl,by decide⟩
  have a : info v := (h v yes).mpr
    ⟨hi,he,hidden_noDecoder _ _ hi,fun _ _ e => by contradiction⟩
  exact ((h v hold).mp a).2.2.2 (fun _ => false) (false,false) rfl

/-- Exact lossless packaging ON the forced-observer domain. Each side
needs its own collision; no common pair differing on both sides is assumed. -/
def BothSides (v : S → V) (inside : S → I) (outside : S → E) : Prop :=
  ∀ side : Bool, ∃ a b, v a = v b ∧
    (if side then inside a ≠ inside b else outside a ≠ outside b)

theorem losslessOnForced (v : S → V) (inside : S → I) (outside : S → E)
    (p : Local (S → Bool) V) (must : Forced v p) :
    Four v inside outside p ↔ BothSides v inside outside := by
  constructor
  · intro h side
    cases side
    · exact h.2.1
    · exact h.1
  · intro h
    have hi : Hidden v inside := h true
    exact ⟨hi,h false,hidden_noDecoder _ _ hi,must⟩

/-- One substantive axiom schema for the global impossibility conclusion.
The domain is a parameter; no hidden definition of "embedded" is used. -/
def BoundaryAxiom (embedded : ObserverSpec → Prop) : Prop :=
  ∀ o, embedded o → ∃ a b, a ≠ b ∧ ∀ j, o.sense j a = o.sense j b

theorem reduceFour (embedded : ObserverSpec → Prop)
    (premises : ∀ o, embedded o → four o) : BoundaryAxiom embedded := by
  intro o member
  obtain ⟨a,b,h,d⟩ := fourToOne (total o) o.inner o.outer o.act (premises o member)
  exact ⟨a,b,d,fun j => congrFun h j⟩

/-- Main statement: necessity as well as sufficiency. No Four assumption
in either direction. The reverse uses unrestricted mathematical functions. -/
theorem singleAxiomIff (embedded : ObserverSpec → Prop) :
    BoundaryAxiom embedded ↔ ∀ o, embedded o → ¬ GloballyExact (total o) := by
  constructor
  · intro ax o member
    obtain ⟨a,b,d,h⟩ := ax o member
    exact (oneIffImpossible _).mp ⟨a,b,funext h,d⟩
  · intro no o member
    obtain ⟨a,b,h,d⟩ := (oneIffImpossible _).mpr (no o member)
    exact ⟨a,b,d,fun j => congrFun h j⟩

/-- Weakest sufficient property in implication order, not unique syntax. -/
theorem anySufficientImpliesOne (embedded : ObserverSpec → Prop) (premise : Prop)
    (works : premise → ∀ o, embedded o → ¬ GloballyExact (total o)) :
    premise → BoundaryAxiom embedded :=
  fun h => (singleAxiomIff embedded).mpr (works h)

end RCC.Observer.Compression

#print axioms RCC.Observer.Compression.fourToOne
#print axioms RCC.Observer.Compression.oneIffImpossible
#print axioms RCC.Observer.Compression.oneIffForcedMiss
#print axioms RCC.Observer.Compression.observerChain
#print axioms RCC.Observer.Compression.allEmbedded
#print axioms RCC.Observer.Compression.oneBlocksRobust
#print axioms RCC.Observer.Compression.reverseFails
#print axioms RCC.Observer.Compression.cannotRecoverA4
#print axioms RCC.Observer.Compression.losslessOnForced
#print axioms RCC.Observer.Compression.reduceFour
#print axioms RCC.Observer.Compression.singleAxiomIff
#print axioms RCC.Observer.Compression.anySufficientImpliesOne
