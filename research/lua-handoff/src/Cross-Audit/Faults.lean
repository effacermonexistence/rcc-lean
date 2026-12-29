import Std
namespace Faults
variable {I X A Z : Type} (possible : I → X → Prop) (ok : I → A → Prop)
-- i includes a joint fault history. x includes the received label, even if corrupted.
def solves (u : X → A) := ∀ i x, possible i x → ok i (u x)
theorem intersection : (∃ u, solves possible ok u) ↔
    ∀ x, ∃ a, ∀ i, possible i x → ok i a := by
  constructor
  · rintro ⟨u,h⟩ x; exact ⟨u x, fun i => h i x⟩
  · intro h
    exact ⟨fun x => Classical.choose (h x),fun i x => Classical.choose_spec (h x) i⟩
theorem derived (f : X → Z) (g : Z → A) (h : ∀ i x, possible i x → ok i (g (f x))) :
    ∃ u, solves possible ok u := ⟨g ∘ f,h⟩
theorem commonLoss (x : X) (h : ∀ i, possible i x) :
    (∃ u, solves possible ok u) ↔ ∃ a, ∀ i, ok i a := by
  constructor
  · rintro ⟨u,w⟩; exact ⟨u x,fun i => w i x (h i)⟩
  · rintro ⟨a,w⟩; exact ⟨fun _ => a,fun i _ _ => w i⟩
-- Every admissible realized action, including errors, must work.
theorem arbitraryOutput {C : Type} (out : I → C → A → Prop)
    (all : ∀ i c a, out i c a) (live : ∀ i, ∃ x, possible i x) [Nonempty C] :
    (∃ u, solves possible (fun i c => ∀ a, out i c a → ok i a) u) ↔ ∀ i a, ok i a := by
  constructor
  · rintro ⟨u,h⟩ i a
    obtain ⟨x,b⟩ := live i
    exact h i x b a (all i _ _)
  · intro h
    exact ⟨fun _ => Classical.choice (inferInstance : Nonempty C),fun i _ _ a _ => h i a⟩
end Faults
