import CoverPair
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h t : Nat}

structure Moment (s : List I) (l : W → Nat) (b h t : Nat) : Prop where
  sep : distinctAt C s
  room : ready C s l b h
  time : safe C l b b t
  duo : ∀ x y, C.value x=C.value y → x≠y → t≤l x+l y
  trio : ∀ x y z, C.value x=C.value y → C.value x=C.value z →
     x≠y → x≠z → y≠z → 2*t≤l x+l y+l z
  extra : ∀ x y z, opposed C x y → opposed C x z → y≠z →
    h+t < weight (outsideBoth C x y z) s+l x+l y+l z

theorem beginAt (v : thin C s 0) (d : enough C s b h) (e : escape C s h) :
    Moment C s (fun _ => 0) b h 0 := by
  refine ⟨unpack C v,?_,?_,?_,?_,?_⟩
  · simpa [ready,opposed] using d
  · exact fun _ _ _ _ _ => Nat.zero_le _
  · simp
  · simp
  simpa using e

theorem twoLoss {x y : Y} (z : Y) (e : x≠y) : 1≤miss x z+miss y z := by
  have v := triangle x y z
  rwa [miss,if_neg e] at v

theorem moreLoss {x y z : Y} (r : Y) (e : x≠y) (f : x≠z) (k : y≠z) :
    2≤miss x r+miss y r+miss z r := by
  have := twoLoss r e
  have := twoLoss r f
  have := twoLoss r k
  omega

theorem dropOne (m : Moment C s l b h t) (p : s.Perm (i::u)) (j : 0<h) :
    Moment C u l b (h-1) t := by
  refine ⟨fun x y a d k e => m.sep x y a d k (p.mem_iff.mpr (by simp [e])),
    discard C p m.room j,m.time,m.duo,m.trio,?_⟩
  intro x y z a c ne
  have e := m.extra x y z a c ne
  rw [weightPerm _ p,weight] at e
  have : outsideBoth C x y z i ≤ 1 := by unfold outsideBoth;split <;> omega
  omega

theorem addOne (m : Moment C s l b h t) (p : s.Perm (i::u))
    (w : permitted C l b b t i) (r : Y) : Moment C u (bump C l i r) b h (t+1) := by
  have mem := p.mem_iff.mpr (List.mem_cons_self ..)
  refine ⟨fun x y a d k e => m.sep x y a d k (p.mem_iff.mpr (by simp [e])),
    shift C p m.room r,spend C m.time w r,?_,?_,?_⟩
  · intro x y e ne
    have := twoLoss r (m.sep x y e ne i mem)
    have := m.duo x y e ne
    unfold bump;omega
  · intro x y z a c u v f
    have := moreLoss r (m.sep x y a u i mem) (m.sep x z c v i mem)
      (m.sep y z (a.symm.trans c) f i mem)
    have := m.trio x y z a c u v f
    unfold bump;omega
  intro x y z a c ne
  have e := m.extra x y z a c ne
  rw [weightPerm _ p,weight] at e
  have yz := m.sep y z (otherLabel C a c) ne i mem
  have v : 1+outsideBoth C x y z i ≤
       miss (C.read i x) r + miss (C.read i y) r + miss (C.read i z) r := by
    unfold outsideBoth
    split
    · have := twoLoss r yz;omega
    · rename_i o
      exact moreLoss r (fun e => o (.inl e)) (fun e => o (.inr e)) yz
  unfold bump;omega
end Inverse
