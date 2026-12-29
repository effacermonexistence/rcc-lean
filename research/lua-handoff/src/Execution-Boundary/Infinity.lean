import Trace
namespace Boundary
def forever : LTS Unit Unit := ⟨fun _ => True,fun _ _ _ => True⟩
def countdown : LTS (Option Nat) Unit where
  init s := s=none
  step s _ t := match s,t with
  | none,some _ => True
  | some n,some k => n=k+1
  | _,_ => False
theorem anyLength (w : List Unit) (a : Unit) (n : Nat) :
    countdown.front (a::w) (some n) := by
  induction w generalizing n a with
  | nil => exact ⟨none,rfl,trivial⟩
  | cons x w ih => exact ⟨some (n+1),ih x _,rfl⟩
theorem finiteOK : forever.FiniteCover countdown := by
  intro w _
  cases w with
  | nil => exact ⟨none,rfl⟩
  | cons a w => exact ⟨_,anyLength w a 0⟩
theorem omegaGap : ¬forever.Cover countdown := by
  intro h
  obtain ⟨f,z,u⟩ := h.2 (fun _ => ()) ⟨fun _ => (),trivial,fun _ => trivial⟩
  have first := u 0
  change f 0=none at z
  rw [z] at first
  cases e : f 1 with
  | none => rw [e] at first;exact first
  | some n =>
    have down (j) : ∃ k,f (j+1)=some k ∧ k+j=n := by
      induction j with
      | zero => exact ⟨n,e,rfl⟩
      | succ j ih =>
        obtain ⟨k,x,a⟩ := ih
        have b := u (j+1)
        rw [x] at b
        cases w : f (j+1+1) with
        | none => rw [w] at b;exact False.elim b
        | some l =>
          rw [w] at b
          change k=l+1 at b
          exact ⟨l,rfl,by omega⟩
    obtain ⟨_,_,a⟩ := down (n+1)
    omega
end Boundary
