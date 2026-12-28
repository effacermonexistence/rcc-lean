import Compression

/-!
We test the exact archived BoundaryAxiom without adding Four.
A situation is a state of the containing system, including the observer.
At the chosen cut, 'inner' includes every register, retained history and
interface bit actually used. Distinguish a physical component from the
number of distinct admissible joint states at that cut.
-/
namespace RCC.Embedding
open RCC.Observer RCC.Observer.Compression
variable (o : ObserverSpec)

/-- A complete description by the internal and external variables together.
This does not assume their statistical or logical independence. -/
def Parts : Prop :=
  ∀ a b, o.inner a = o.inner b → o.outer a = o.outer b → a = b

/-- A local interface: same complete local state entails identical readings. -/
def Mediated : Prop :=
  ∀ a b, o.inner a = o.inner b → ∀ j, o.sense j a = o.sense j b

/-- All differences of the internal register are visible after pooling.
Not required for any of the forward obstruction results. -/
def FullRead : Prop :=
  ∀ a b, total o a = total o b → o.inner a = o.inner b

/-- The admissible support of (inner,outer) contains an external alternative
at a fixed internal state. No mention of sensors, answers, or accuracy. -/
def FreeOutside : Prop :=
  ∃ a b, o.inner a = o.inner b ∧ o.outer a ≠ o.outer b

/-- An independently checkable product-support hypothesis. Stronger than
FreeOutside: all actually occurring components may be recombined. -/
def ProductSupport : Prop :=
  (∃ a b, o.outer a ≠ o.outer b) ∧
  ∀ a b, ∃ s, o.inner s = o.inner a ∧ o.outer s = o.outer b

/-- Policy under test, in the notation of the original proposition. -/
theorem boundaryIff (family : ObserverSpec → Prop) :
    BoundaryAxiom family ↔ ∀ x, family x → Residual (total x) := by
  constructor
  · intro ax x member
    obtain ⟨a,b,d,h⟩ := ax x member
    exact ⟨a,b,funext h,d⟩
  · intro all x member
    obtain ⟨a,b,h,d⟩ := all x member
    exact ⟨a,b,d,fun j => congrFun h j⟩

theorem outsideSuffices (locality : Mediated o) (free : FreeOutside o) :
    Residual (total o) := by
  obtain ⟨a,b,h,d⟩ := free
  exact ⟨a,b,funext (locality a b h),fun eq => d (congrArg o.outer eq)⟩

theorem productFree (h : ProductSupport o) : FreeOutside o := by
  obtain ⟨⟨a,b,d⟩,mix⟩ := h
  obtain ⟨s,ea,eb⟩ := mix a b
  exact ⟨a,s,ea.symm,fun eq => d (eq.trans eb)⟩

/-- Universal over this independently specified class, without Four. -/
theorem productBoundary :
    BoundaryAxiom (fun x => Mediated x ∧ ProductSupport x) :=
  (boundaryIff _).mpr fun x h => outsideSuffices x h.1 (productFree x h.2)

/-- Two distinct ways that the pooled transcript can lose a distinction. -/
theorem twoSources (parts : Parts o) (locality : Mediated o) :
    Residual (total o) ↔ FreeOutside o ∨ RCC.Audit.Hidden (total o) o.inner := by
  constructor
  · rintro ⟨a,b,same,ne⟩
    by_cases eq : o.inner a = o.inner b
    · exact Or.inl ⟨a,b,eq,fun e => ne (parts a b eq e)⟩
    · exact Or.inr ⟨a,b,same,eq⟩
  · rintro (free | ⟨a,b,eq,d⟩)
    · exact outsideSuffices _ locality free
    · exact ⟨a,b,eq,fun e => d (congrArg o.inner e)⟩

theorem preciseTest (parts : Parts o) (locality : Mediated o) (read : FullRead o) :
    Residual (total o) ↔ FreeOutside o := by
  rw [twoSources o parts locality]
  constructor
  · rintro (h | ⟨a,b,eq,d⟩)
    · exact h
    · exact False.elim (d (read a b eq))
  · exact Or.inl

/-- For a fully read local register and a complete state decomposition,
absence of the boundary is exactly functional dependence on the support.
No requirement to decode outside the reachable register values. -/
theorem graphCriterion (parts : Parts o) (locality : Mediated o) (read : FullRead o) :
    ¬ Residual (total o) ↔
      ∃ f : o.Internal → Option o.External, ∀ s, f (o.inner s) = some (o.outer s) := by
  rw [preciseTest o parts locality read]
  constructor
  · intro no
    apply (RCC.exactCriterion o.inner (fun s => some (o.outer s))).mpr
    intro a b eq
    exact congrArg some (Classical.byContradiction fun d => no ⟨a,b,eq,d⟩)
  · rintro ⟨f,h⟩ ⟨a,b,eq,d⟩
    exact d (Option.some.inj ((h a).symm.trans ((congrArg f eq).trans (h b))))

/-- Exact test over a whole class, not only a single observer. -/
theorem classTest (family : ObserverSpec → Prop)
    (domain : ∀ x, family x → Parts x ∧ Mediated x ∧ FullRead x) :
    BoundaryAxiom family ↔ ∀ x, family x → FreeOutside x := by
  rw [boundaryIff]
  have criterion : ∀ x, family x → (Residual (total x) ↔ FreeOutside x) := by
    intro x member
    obtain ⟨p,m,r⟩ := domain x member
    exact preciseTest x p m r
  exact ⟨fun h x u => (criterion x u).mp (h x u),
         fun h x u => (criterion x u).mpr (h x u)⟩

/-- If all channel data flow through the same local register, even an
arbitrarily large list of deterministic tools on that register is local. -/
theorem allLocalExtensions {J : Type} {D : J → Type}
    (locality : Mediated o) (free : FreeOutside o)
    (tools : ∀ j, o.Internal → D j) :
    Residual (fun s => (total o s,fun j => tools j (o.inner s))) := by
  obtain ⟨a,b,e,d⟩ := free
  exact ⟨a,b,Prod.ext (funext (locality a b e))
     (funext (fun j => congrArg (tools j) e)),fun eq => d (congrArg o.outer eq)⟩

end RCC.Embedding

#print axioms RCC.Embedding.boundaryIff
#print axioms RCC.Embedding.outsideSuffices
#print axioms RCC.Embedding.productFree
#print axioms RCC.Embedding.productBoundary
#print axioms RCC.Embedding.twoSources
#print axioms RCC.Embedding.preciseTest
#print axioms RCC.Embedding.graphCriterion
#print axioms RCC.Embedding.classTest
#print axioms RCC.Embedding.allLocalExtensions
