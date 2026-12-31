import OriginSeparation
namespace AliasLab
open ProbeBasis OriginSeparation
-- The first source always induces a second. The second is declared;
-- adding the same label to the first is invisible to an OR recorder.
def coact (s i : Bool) := i=true ∨ s=true
def expected (i : Bool) (_ : Unit) := i=true
def bothEmit (_ : Bool) (_ : Unit) := True
theorem shared :
    (∀ s e, observed coact expected s e ↔ observed coact bothEmit s e) ∧
    ¬sub bothEmit expected := by
  constructor
  · intro s e
    exact ⟨fun _ => ⟨true,Or.inl rfl,trivial⟩,fun _ => ⟨true,Or.inl rfl,rfl⟩⟩
  intro v;have := v false () trivial;contradiction

-- A six-key receipt bitset says nothing about an unrecorded seventh.
theorem filtered (s : ToyLab.In) :
    ∃ a b : Map ToyLab.In (Option ToyLab.Label),
      Outside.visible a=Outside.visible b ∧ a s none ∧ ¬b s none := by
  refine ⟨fun _ k => k=none,fun _ _ => False,?_,rfl,fun e => e⟩
  funext x e;apply propext;simp [Outside.visible]

-- An exact enumerator for a bounded nondeterministic program can
-- replace the requirement that one observation exposes every behavior.
def may {X E Z : Type} (choices : List Z) (run : X → Z → E → Prop) : Map X E :=
  fun x e => ∃ z, z∈choices ∧ run x z e
theorem allChoices {X E Z : Type} (choices : List Z) (full : ∀ z, z∈choices)
    (run : X → Z → E → Prop) (d : Map X E) :
    sub (may choices run) d ↔ ∀ z, sub (fun x e => run x z e) d := by
  constructor
  · exact fun h z x e p => h x e ⟨z,full z,p⟩
  rintro h x e ⟨z,_,p⟩
  exact h z x e p

-- If each execution mode is monotone it is valid to union their
-- POSSIBLE outputs, not to co-enable incompatible prerequisites.
theorem mayMono {X E Z : Type} (choices : List Z) (o : Order X)
    (run : X → Z → E → Prop)
    (up : ∀ z, mono o (fun x e => run x z e)) :
    mono o (may choices run) := by
  rintro x y e h ⟨z,k,p⟩
  exact ⟨z,k,up z x y e h p⟩

-- Under an independent triple-probe contract, one allowed group loss
-- on each side of the comparison cannot account for all three witnesses.
theorem residual (i j : Nat) : ∃ k : Fin 3, k.val≠i ∧ k.val≠j := by
  by_cases a : 0≠i ∧ 0≠j
  · exact ⟨0,a⟩
  by_cases b : 1≠i ∧ 1≠j
  · exact ⟨1,b⟩
  exact ⟨2,by change 2≠i ∧ 2≠j;omega⟩
end AliasLab
