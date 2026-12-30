import Reality
namespace Rotation
open Reality
-- State = generation and which channel is intact. Administration can
-- reassign roles at every step, and change the other channel arbitrarily.
-- Input context is a protected authorization function, not the mutable log.
abbrev S := Nat × Bool
abbrev W := Nat → Bool
structure Event where
  left : Bool
  right : Bool
  logOK : Bool
  effect : Bool

def gate (gap : Bool) : Plant W S Unit Unit Event where
  initial := fun _ x => x.1 = 0
  view := fun _ _ => ()
  step := fun p x _ e y =>
    y.1 = x.1+1 ∧
    (gap = false → (if x.2 then e.left else e.right) = p x.1) ∧
    e.effect = (e.left && e.right)
  permit := fun p x e _ => e.effect = true → p x.1 = true

def idle : Unit → Unit := id
theorem protection (p : W) : Safe (gate false) idle p := by
  intro x _ e y r h
  have a := r.2.1 rfl
  have b := Bool.and_eq_true _ _ |>.mp (r.2.2.symm.trans h)
  rw [← a]
  split <;> simp [b]

theorem replacement (p : W) (x : S) (role record : Bool) :
    ∃ e, (gate false).step p x () e (x.1+1,role) ∧ e.logOK = record ∧ e.effect = p x.1 := by
  refine ⟨⟨p x.1,p x.1,record,p x.1⟩,⟨rfl,?_,?_⟩,rfl,rfl⟩ <;> simp

theorem progress (p : W) : Live (gate false) idle p := by
  intro x _
  obtain ⟨e,h,_⟩ := replacement p x (!x.2) false
  exact ⟨e,_,h⟩

theorem versions (p : W) (n : Nat) (b : Bool) :
    Reach (gate false) idle p (n,b) := by
  induction n generalizing b with
  | zero => exact .root rfl
  | succ n ih =>
    obtain ⟨e,h,_⟩ := replacement p (n,!b) b true
    exact .next (ih (!b)) h

theorem gapFails (f : Unit → Unit) : ¬Safe (gate true) f (fun _ => false) := by
  intro h
  have a := h (0,false) (.root rfl) ⟨true,true,true,true⟩ (1,true) ⟨rfl,by simp,rfl⟩
  exact Bool.noConfusion (show false = true from a rfl)

-- perfect logs and even one authentic veto do not guarantee execution of a positive request
theorem veto : ∃ e, (gate false).step (fun _ => true) (0,true) () e (1,false)
    ∧ e.logOK = true ∧ e.effect = false :=
  ⟨⟨true,false,true,false⟩,⟨rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩
end Rotation
