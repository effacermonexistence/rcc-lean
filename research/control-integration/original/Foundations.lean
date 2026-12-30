import Std
namespace Ground
variable {R : Type} (rule : R → (R → Prop) → Prop)
inductive Proof (seed : R → Prop) : R → Prop
 | root {r} : seed r → Proof seed r
 | infer {r dependencies} : rule r dependencies →
    (∀ i, dependencies i → Proof seed i) → Proof seed r

def Cut (goal : R) (U : R → Prop) :=
 U goal ∧ ∀ r, U r → ∀ deps, rule r deps → ∃ i, deps i ∧ U i

-- All alternative proof chains must be blocked in an unfounded set.
theorem hitIff (goal : R) (seed : R → Prop) :
 Proof rule seed goal ↔ ∀ U, Cut rule goal U → ∃ i, seed i ∧ U i := by
 classical
 constructor
 · intro h U hu
   have aux : ∀ r, Proof rule seed r → U r → ∃ i, seed i ∧ U i := by
     intro r hr
     induction hr with
     | root h => exact fun u => ⟨_,h,u⟩
     | infer h _ ih =>
       intro u
       obtain ⟨i,d,t⟩ := hu.2 _ u _ h
       exact ih i d t
   exact aux goal h hu.1
 · intro h
   apply Classical.byContradiction
   intro missing
   have c : Cut rule goal (fun r => ¬ Proof rule seed r) := by
     refine ⟨missing,?_⟩
     intro r nr d hd
     apply Classical.byContradiction
     intro absent
     apply nr
     exact .infer hd (fun i hi => Classical.byContradiction (fun t => absent ⟨i,hi,t⟩))
   obtain ⟨i,si,ni⟩ := h _ c
   exact ni (.root si)

theorem affordable (goal : R) (cost : (R → Prop) → Nat) (b : Nat) :
 (∃ s, cost s ≤ b ∧ Proof rule s goal) ↔
 (∃ s, cost s ≤ b ∧ ∀ U, Cut rule goal U → ∃ i, s i ∧ U i) := by
 simp only [hitIff]

theorem noCircular :
 ¬ Proof (fun (_ : Unit) d => d ()) (fun _ => False) () := by
 intro h
 obtain ⟨_,bad,_⟩ := (hitIff _ _ _).mp h (fun _ => True)
   ⟨trivial,fun _ _ _ hd => ⟨(),hd,trivial⟩⟩
 exact bad

theorem freeFact :
 Proof (fun (_ : Unit) d => d = fun _ => False) (fun _ => False) () :=
 .infer (dependencies := fun _ => False) rfl (fun _ h => False.elim h)
end Ground

namespace Evidence
variable {W O A I : Type} (obs : W → O) (good : W → A → Prop)
-- A fully informed adviser may transmit one of the symbols I.
theorem menuIff :
 (∃ enc : W → I, ∃ dec : O → I → A, ∀ w, good w (dec (obs w) (enc w))) ↔
 (∃ menu : O → I → A, ∀ w, ∃ i, good w (menu (obs w) i)) := by
 constructor
 · rintro ⟨e,d,h⟩
   exact ⟨d,fun w => ⟨e w,h w⟩⟩
 · rintro ⟨d,h⟩
   exact ⟨fun w => Classical.choose (h w), d, fun w => Classical.choose_spec (h w)⟩

theorem blindConflict {T : Type} (view : W → T) (x y : W)
 (same : view x = view y) (ex : ∀ a, good x a → ¬ good y a) :
 ¬ ∃ p : T → A, ∀ w, good w (p (view w)) := by
 rintro ⟨p,h⟩
 exact ex _ (h x) (by rw [same]; exact h y)

theorem pairwiseNotEnough :
 (∀ x y : Fin 3, ∃ a : Fin 3, a ≠ x ∧ a ≠ y) ∧
 (¬ ∃ a : Fin 3, ∀ x : Fin 3, a ≠ x) := by
 constructor
 · intro x y
   by_cases h : (0 : Fin 3) ≠ x ∧ (0 : Fin 3) ≠ y
   · exact ⟨0,h⟩
   by_cases k : (1 : Fin 3) ≠ x ∧ (1 : Fin 3) ≠ y
   · exact ⟨1,k⟩
   exact ⟨2,by omega⟩
 · rintro ⟨a,h⟩
   exact h a rfl
theorem twoSuffice :
 ∀ x : Fin 3, ∃ i : Fin 2, (i.val : Nat) ≠ x.val := by
 intro x
 by_cases h : x.val = 0
 · exact ⟨1,by omega⟩
 · exact ⟨0,by omega⟩
end Evidence
