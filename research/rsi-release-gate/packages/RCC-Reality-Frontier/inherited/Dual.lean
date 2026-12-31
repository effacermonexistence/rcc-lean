import TimeScope
namespace ReplyDual
open Assurance Poll BoundedPoll Adaptive
variable {W I : Type}
-- Mirror the whole adaptive tree, not just the final observation.
def mirror : {n : Nat} → Tree I n → Tree I n
 | _,.leaf => .leaf
 | _,.ask i t => .ask i (fun b => mirror (t (!b)))
theorem twice {n : Nat} (t : Tree I n) : mirror (mirror t)=t := by
  induction t with
  | leaf => rfl
  | ask i t ih =>
    rw [mirror,mirror]
    exact congrArg (Tree.ask i) (funext (fun b => by simp [ih]))
theorem oppositeCost (v : W → I → Bool) {n : Nat} (t : Tree I n)
    (w : W) (z : Word n) :
    errors v t w z + errors v (mirror t) w (inv z)=n := by
  induction t with
  | leaf => rfl
  | ask i t ih =>
    have a := ih (z 0) (tail z)
    rw [mirror,errors,errors]
    have e : tail (inv z)=inv (tail z) := rfl
    rw [e,show inv z 0=(!z 0) from rfl,Bool.not_not]
    generalize z 0=d at *
    cases u : v w i <;> cases d <;> simp <;> omega

-- Each bad pool must retain a survivor in the SAME mirrored question tree.
def survives (v : W → I → Bool) {n : Nat} (t : Tree I n)
    (A : W → Prop) (r : Nat) :=
  ∀ z,∃ x,A x ∧ errors v t x z≤r

theorem duality {F : (W → Prop) → Prop} (mono : closedDown F) (A : W → Prop)
    (v : W → I → Bool) {n : Nat} (t : Tree I n) (b : Nat) (h : b<n) :
    cover F A (fun x z => errors v t x z≤b) ↔
    ∀ B : W → Prop,(∀ x,B x → A x) → ¬F B → survives v (mirror t) B (n-b-1) := by
  rw [exclusion mono]
  constructor
  · intro k B sub no z
    obtain ⟨x,p,r⟩ := k B sub no (inv z)
    have a := oppositeCost v t x (inv z)
    rw [show inv (inv z)=z by funext i;simp [inv]] at a
    exact ⟨x,p,by omega⟩
  intro k B sub no z
  obtain ⟨x,p,r⟩ := k B sub no (inv z)
  have := oppositeCost v t x z
  exact ⟨x,p,by omega⟩

-- A single critical block: exact reduction to the survival version
-- of the binary liar game with restricted questions and complementary budget.
theorem blockLaw (k : Nat) (v : Site → I → Bool)
    {n : Nat} (t : Tree I n) (b : Nat) (h : b<n) :
    cover (risky k) (block k) (fun x z => errors v t x z≤b) ↔
    survives v (mirror t) (block k) (n-b-1) := by
  classical
  constructor
  · intro s z
    apply Classical.byContradiction
    intro no
    refine (riskyIff k _).mpr ?_ (s (inv z))
    intro x a
    have l : ¬errors v (mirror t) x z≤n-b-1 := fun p => no ⟨x,a,p⟩
    have q := oppositeCost v t x (inv z)
    rw [show inv (inv z)=z by funext i;simp [inv]] at q
    exact ⟨a,by omega⟩
  intro s z
  obtain ⟨x,a,p⟩ := s (inv z)
  apply Classical.byContradiction
  intro no
  have l := ((riskyIff k _).mp no x a).2
  have := oppositeCost v t x z
  omega

theorem strategies (k : Nat) (v : Site → I → Bool) (n b : Nat) (h : b<n) :
    (∃ t : Tree I n,cover (risky k) (block k) (fun x z => errors v t x z≤b)) ↔
    ∃ t : Tree I n,survives v t (block k) (n-b-1) := by
  constructor
  · rintro ⟨t,u⟩;exact ⟨_,(blockLaw k v t b h).mp u⟩
  rintro ⟨t,u⟩
  exact ⟨mirror t,(blockLaw k v _ b h).mpr (by rw [twice];exact u)⟩

-- This is a right/authorization result, not merely a channel identity.
-- A successor can be a complete indefinite policy with all safety constraints.
theorem policies {P : Type} (ok : W → P → Prop) (A : W → Prop)
    (v : W → I → Bool) {n : Nat} (t : Tree I n) (b : Nat) (h : b<n) :
    (∃ select : Word n → P,∀ w z,A w → errors v t w z≤b → ok w (select z)) ↔
    ∀ B : W → Prop,(∀ x,B x → A x) → ¬compatible ok B →
      survives v (mirror t) B (n-b-1) := by
  rw [←Assurance.policy];exact duality (downward _) A v t b h
end ReplyDual
