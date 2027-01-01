import Limits
namespace Panel
open Arrow Arrow.Trains ReadGame
open scoped Classical
variable {n : Nat}

def noCopies (s : List (Fin n)) :=
  ∀ i ∈ s, ∀ j ∈ s, i≠j →
   ∃ x y : World n, x.1≠y.1 ∧
    (channel n).read i x=(channel n).read i y ∧
    (channel n).read j x≠(channel n).read j y

-- For any two sites in the first half, an opposite-direction pair
-- agrees at the former and disagrees at the latter.
theorem privatePair (g : 3≤n) (i j : Fin n) (hi : 2*i.val<n) (hj : 2*j.val<n) (ne : i≠j) :
    ∃ x y : World n, x.1≠y.1 ∧ (channel n).read i x=(channel n).read i y ∧
      (channel n).read j x≠(channel n).read j y := by
  have a := legalRegular g (Nat.dvd_refl n)
  have b := shifted (by omega : 0<n) a (2*(n-i.val))
  let x : World n := ⟨true,_,a⟩
  let y : World n := ⟨false,_,b⟩
  refine ⟨x,y,(by decide : true≠false),?_,?_⟩
  · funext t
    change listen n (row n (regular n) true 0) i.val t.val =
        listen n (row n (Nine.Sep.skip (regular n) (2*(n-i.val))) false 0) i.val t.val
    rw [tap g a true _ _ i.isLt,tap g b false _ _ i.isLt]
    change regular n (t.val+(n-i.val))=regular n (t.val+i.val+2*(n-i.val))
    rw [show t.val+i.val+2*(n-i.val)=t.val+(n-i.val)+n by omega,a.cyc]
  intro eq
  have h := projection g a b j.val j.isLt (fun t v => congrFun eq ⟨t,v⟩)
  have u := h 0
  change regular n 0=regular n (0+2*j.val+2*(n-i.val)) at u
  have p : n∣2*j.val+2*(n-i.val) := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [regular] using u.symm
  have q : n∣2*i.val+2*(n-i.val) := by
    rw [show 2*i.val+2*(n-i.val)=2*n by omega]
    exact Nat.dvd_mul_left ..
  have l := diffMod _ _ n (show n ∣ 2*(j.val-i.val) by
    have l := Nat.dvd_sub p q
    rwa [show 2*j.val+2*(n-i.val)-(2*i.val+2*(n-i.val))=2*(j.val-i.val) by omega] at l)
    (show n ∣ 2*(i.val-j.val) by
      have l := Nat.dvd_sub q p
      rwa [show 2*i.val+2*(n-i.val)-(2*j.val+2*(n-i.val))=2*(i.val-j.val) by omega] at l)
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at l
  exact ne (Fin.ext (by omega))

theorem minimumWithoutCopies (b h : Nat) :
    let d := 2*b+h+1
    ∃ s : List (Fin (4*d)), s.Nodup ∧ s.length=2*d ∧ noCopies s ∧
      (∀ m, can (channel (4*d)) s b h m ↔ 3*b+h+2≤m) ∧
      (∀ t : List (Fin (4*d)), fixed (channel (4*d)) t b h → 2*d≤t.length) := by
  intro d
  have g : 3≤4*d := by unfold d;omega
  have four : 4∣4*d := Nat.dvd_mul_right ..
  have w : 2*d≤4*d := by omega
  obtain ⟨u,k⟩ := plain w
  refine ⟨line d w,u,k,?_,?_,?_⟩
  · intro i a j r v
    have := insideLine w i a
    have := insideLine w j r
    exact privatePair g i j (by omega) (by omega) v
  · intro m
    have e : enough (channel (4*d)) (line d w) b h :=
      fun x y ne => lineGap g w x y ne
    rw [frontier g four]
    exact ⟨fun v => by have := v.2;omega,fun a => ⟨e,by omega⟩⟩
  exact fun t f => forkSize _ (ringFork g four) t ((fixedIff ..).mp f)
end Panel
