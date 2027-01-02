import Fork
namespace Panel
open scoped Classical
open Arrow Arrow.Trains ReadGame
abbrev World (n : Nat) := Bool × {x : Bits // Legal n x}
def channel (n : Nat) : System (World n) (Fin n) (Frame n) where
  value w := w.1
  read i w := view n (fun j => j<n) w.2.val w.1 ⟨i.val,i.isLt⟩

variable {n : Nat}
theorem injective (g : 3≤n) (x y : World n) (d : x.1=y.1) (i : Fin n)
    (eq : (channel n).read i x=(channel n).read i y) : x=y := by
  rcases x with ⟨a,⟨x,h⟩⟩
  rcases y with ⟨b,⟨y,k⟩⟩
  change a=b at d
  subst b
  have e := determines (S:=fun j => j<n) g (fun _ h => h) ⟨i.val,i.isLt⟩ x y a h k eq
  subst y;rfl

theorem noSlack (g : 3≤n) (s : List (Fin n)) : thin (channel n) s 0 := by
  intro x y eq ne
  induction s with
  | nil => simp [dist]
  | cons i s ih =>
    have e : (channel n).read i x≠(channel n).read i y :=
      fun h => ne (injective g x y eq i h)
    rw [dist,miss,if_neg e,List.length_cons];omega

theorem ringFork (g : 3≤n) (four : 4∣n) : fork (channel n) := by
  have a := legalRegular (by decide : 3≤4) four
  have c := shifted (by omega : 0<n) a 2
  refine ⟨⟨true,_,a⟩,⟨false,_,a⟩,⟨false,_,c⟩,(by decide : true≠false),(by decide : true≠false),?_⟩
  intro i
  have hi := i.isLt
  have same (k t : Nat) (r : (2*i.val+k)%4=0) :
      regular 4 (t+(n-i.val)) = regular 4 (t+i.val+k) := by
    unfold regular
    rw [show (t+(n-i.val))%4=(t+i.val+k)%4 by omega]
  by_cases p : (2*i.val)%4=0
  · left
    funext t
    change listen n (row n (regular 4) true 0) i.val t.val =
      listen n (row n (regular 4) false 0) i.val t.val
    rw [tap g a true _ _ hi,tap g a false _ _ hi]
    exact same 0 _ p
  right
  funext t
  change listen n (row n (regular 4) true 0) i.val t.val =
    listen n (row n (Nine.Sep.skip (regular 4) 2) false 0) i.val t.val
  rw [tap g a true _ _ hi,tap g c false _ _ hi]
  exact same 2 _ (by omega)

theorem frontier (g : 3≤n) (four : 4∣n) (s : List (Fin n)) (b h m : Nat) :
    can (channel n) s b h m ↔ enough (channel n) s b h ∧ 3*b+2+h≤m :=
  sharp _ (noSlack g s) (ringFork g four) b h m
end Panel
