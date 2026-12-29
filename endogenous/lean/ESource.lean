import EOrigin
import ETapes
namespace RCC17.Source
open RCC14.Cert
open RCC17.Origin

/- Physical origin and informational refinement are separate axes.
   The physical label is supplied by the experiment, never inferred from
   a distribution. A stored bit can therefore be a reveal, not a derivation. -/
inductive Place where
  | resident
  | outside
inductive Mechanism where
  | synthetic
  | deduction
  | inspectMemory
  | experiment
  | draw
  | exchange

structure Signal (W Z : Type) where
  place : Place
  byMethod : Mechanism
  value : W → Z

variable {W X Y Z U : Type} (v : W → X) (a : W → Y) (s : Signal W Z)
def internal := s.place=Place.resident
def external := s.place=Place.outside
def derived := Pure v s.value
def revealed := internal s ∧ ¬derived v s
def relevant := Splits v a s.value
def sufficient := Resolves v a s.value
def authentic (possible : W → Z → Prop) := ∀ w, possible w (s.value w)
def uniformExact (possible : W → Z → Prop) :=
  ∃ d : X → Z → Y, ∀ w z, possible w z → d (v w) z = a w
def compatible (possible : W → Z → Prop) :=
  ∀ i j z, v i = v j → possible i z → possible j z → a i = a j

theorem support [Inhabited Y] (possible : W → Z → Prop) :
    uniformExact v a possible ↔ compatible v a possible := by
  classical
  constructor
  · rintro ⟨f,g⟩ i j z h p q
    rw [←g i z p,←g j z q,h]
  · intro h
    let cell := fun (x : X) (z : Z) (w : W) => v w=x ∧ possible w z
    refine ⟨fun x z => if e : ∃ w, cell x z w then a (Classical.choose e) else default,?_⟩
    intro i z p
    have e : ∃ w, cell (v i) z w := ⟨i,rfl,p⟩
    dsimp only
    rw [dif_pos e]
    exact h _ i z (Classical.choose_spec e).1 (Classical.choose_spec e).2 p

theorem reliable [Inhabited Y] (possible : W → Z → Prop)
    (honest : authentic s possible) (verified : uniformExact v a possible) :
    sufficient v a s := by
  intro i j e d same
  have p := honest j
  rw [←same] at p
  exact d ((support _ _ _).mp verified i j _ e (honest i) p)

theorem weakOverlap [Inhabited Y] (possible : W → Z → Prop)
    (i j : W) (e : v i = v j) (d : a i≠a j) (z : Z)
    (hi : possible i z) (hj : possible j z) : ¬uniformExact v a possible :=
  fun t => d ((support _ _ _).mp t i j z e hi hj)

theorem newInternal (inside : internal s) (fresh : relevant v a s) :
    revealed v s :=
  ⟨inside,fun d => (noNew v a _ d).1 fresh⟩

theorem outsideUseless :
    ∃ z : Signal Bool Unit, external z ∧ ¬sufficient origin id z :=
  ⟨⟨.outside,.experiment,fun _ => ()⟩,rfl,
   fun t => t false true rfl (by decide) rfl⟩

theorem memoryUseful :
    ∃ z : Signal Bool Bool, revealed origin z ∧ sufficient origin id z :=
  ⟨⟨.resident,.inspectMemory,id⟩,⟨rfl,fun h => Bool.false_ne_true (h false true rfl)⟩,
    fun _ _ _ d => d⟩

/- Conditional invariance: for a common uniform tape independent of hidden
   refinements given the view, each decision rule pulls back, tape by tape. -/
def closedChannel (v : W → X) (z : U → W → Z) :=
  ∀ u, Pure v (z u)

theorem pullback [Inhabited Z] (z : U → W → Z) (h : closedChannel v z)
    (act : X → Z → Y) :
    ∃ f : U → X → Y, ∀ u w, f u (v w) = act (v w) (z u w) := by
  have r (u) := (criterion _ _).mpr (h u)
  exact ⟨fun u x => act x (Classical.choose (r u) x),fun u w =>
    congrArg (act (v w)) (Classical.choose_spec (r u) w)⟩

theorem sameSupport [Nonempty U] [Inhabited Y] (z : U → W → Z)
    (h : closedChannel v z) :
    uniformExact v a (fun w t => ∃ u, z u w=t) ↔ Exact v a := by
  constructor
  · intro f
    apply (criterion _ _).mpr
    intro i j e
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    exact (support _ _ _).mp f i j _ e ⟨u,rfl⟩ ⟨u,(h u i j e).symm⟩
  · rintro ⟨f,g⟩
    exact ⟨fun x _ => f x,fun w _ _ => g w⟩

/- Fresh noise is independent of the experiment input, not necessarily of
   the output. A test with possible erasure can aid prediction without
   supporting a worst-case exact decision. -/
def erasure (w u : Bool) := if u then some w else none
theorem helpsNotExact :
    (∀ w, erasure w true=some w) ∧
    ¬uniformExact origin id (fun w z => ∃ u, erasure w u=z) :=
  ⟨fun _ => rfl,weakOverlap _ _ _ false true rfl (by decide) none ⟨false,rfl⟩ ⟨false,rfl⟩⟩
end RCC17.Source

#print axioms RCC17.Source.support
#print axioms RCC17.Source.reliable
#print axioms RCC17.Source.weakOverlap
#print axioms RCC17.Source.newInternal
#print axioms RCC17.Source.outsideUseless
#print axioms RCC17.Source.memoryUseful
#print axioms RCC17.Source.pullback
#print axioms RCC17.Source.sameSupport
#print axioms RCC17.Source.helpsNotExact
