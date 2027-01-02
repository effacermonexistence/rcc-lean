import Trade
namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h t : Nat}

def dispersed (s : List I) :=
  ∀ x y z, opposed C x y → z≠x → z≠y → ∀ i ∈ s,
    C.read i x=C.read i y → C.read i x≠C.read i z

theorem sameCondition (s : List I) : sparse C s 0 ↔ dispersed C s := by
  constructor
  · intro k x y z p e f j m r v
    obtain ⟨a,d,g⟩ := List.mem_iff_append.mp m
    have w := k _ _ _ p e f
    have q : s.Perm (j::(a++d)) := g.symm ▸ List.perm_middle
    have h : joint C x y z j=1 := if_pos ⟨r,v⟩
    rw [weightPerm _ q,weight,h] at w;omega
  intro k x y z p e f
  have v := k x y z p e f
  clear k
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    have a : joint C x y z i=0 := if_neg (fun h => v i (by simp) h.1 h.2)
    rw [weight,a,Nat.zero_add]
    exact ih (fun j m => v j (by simp [m]))

-- Three different symbols; weaker alternative counts all sites
-- separating the center even when the two rivals agree with each other.
def rainbow (x y z : W) (i : I) :=
  if C.read i y=C.read i z then 0 else outsideBoth C x y z i

def robust (s : List I) (b h : Nat) :=
  ∀ x y z, opposed C x y → opposed C x z → y≠z →
    h<weight (rainbow C x y z) s ∨ b+h<weight (outsideBoth C x y z) s

-- These disjuncts are alternative protections, not additive budgets.
structure State (s : List I) (l : W → Nat) (b h t : Nat) : Prop where
  sep : dispersed C s
  room : ready C s l b h
  time : safe C l b b t
  triple : ∀ x y z, opposed C x y → z≠x → z≠y → t ≤ l x+l y+l z
  crossing : ∀ x y u v, opposed C x y → opposed C u v → u≠x → u≠y → v≠x → v≠y →
    2*t ≤ l x+l y+l u+l v
  fan : ∀ x y z w, opposed C x y → opposed C x z → opposed C x w →
    y≠z → y≠w → z≠w → 2*t ≤ 2*l x+l y+l z+l w
  reserve : ∀ x y z, opposed C x y → opposed C x z → y≠z →
    h+t<weight (rainbow C x y z) s+l x+l y+l z ∨
    b+h+t<weight (outsideBoth C x y z) s+2*l x+l y+l z

theorem init (p : dispersed C s) (d : enough C s b h) (r : robust C s b h) :
    State C s (fun _ => 0) b h 0 := by
  refine ⟨p,?_,?_,?_,?_,?_,?_⟩
  · simpa [ready,opposed] using d
  · exact fun _ _ _ _ _ => Nat.zero_le _
  · simp
  · simp
  · simp
  simpa [robust] using r

theorem charges (d : dispersed C s) (m : i ∈ s) (a : Y)
    (x y z : W) (p : opposed C x y) (u : z≠x) (v : z≠y) :
    1 ≤ miss (C.read i x) a+miss (C.read i y) a+miss (C.read i z) a := by
  have j := d x y z p u v i m
  by_cases r : C.read i x=a
  · by_cases k : C.read i y=a
    · have e : C.read i z≠a := fun f => j (r.trans k.symm) (r.trans f.symm)
      unfold miss;rw [if_neg e];omega
    unfold miss;rw [if_neg k];omega
  unfold miss;rw [if_neg r];omega

theorem carry (v : State C s l b h t) (e : s.Perm (i::u)) (k : 0<h) :
    State C u l b (h-1) t := by
  refine ⟨fun x y z p a b j m => v.sep x y z p a b j (e.mem_iff.mpr (by simp [m])),
    discard C e v.room k,v.time,v.triple,v.crossing,v.fan,?_⟩
  intro x y z g f ne
  have r := v.reserve x y z g f ne
  rw [weightPerm _ e,weightPerm (outsideBoth C x y z) e,weight,weight] at r
  have a : outsideBoth C x y z i≤1 := by unfold outsideBoth;split <;> omega
  have c : rainbow C x y z i≤1 := by unfold rainbow;split <;> omega
  omega

theorem update (v : State C s l b h t) (e : s.Perm (i::u))
    (k : permitted C l b b t i) (r : Y) : State C u (bump C l i r) b h (t+1) := by
  have mem := e.mem_iff.mpr (List.mem_cons_self ..)
  have cost := charges C v.sep mem r
  refine ⟨fun x y z p a b j m => v.sep x y z p a b j (e.mem_iff.mpr (by simp [m])),
    shift C e v.room r,spend C v.time k r,?_,?_,?_,?_⟩
  · intro x y z g a d
    have := v.triple x y z g a d
    have := cost x y z g a d
    unfold bump;omega
  · intro x y z w a c l f n m
    have := v.crossing x y z w a c l f n m
    have := cost x y z a l f
    have := cost x y w a n m
    have := cost z w x c (Ne.symm l) (Ne.symm n)
    have := cost z w y c (Ne.symm f) (Ne.symm m)
    unfold bump;omega
  · intro x y z w p q a yz yw zw
    have := v.fan x y z w p q a yz yw zw
    have := cost x y z p (fun j => q (congrArg C.value j.symm)) (Ne.symm yz)
    have := cost x y w p (fun j => a (congrArg C.value j.symm)) (Ne.symm yw)
    have := cost x z w q (fun j => a (congrArg C.value j.symm)) (Ne.symm zw)
    unfold bump;omega
  intro x y z p q ne
  have main := v.reserve x y z p q ne
  rw [weightPerm _ e,weightPerm (outsideBoth C x y z) e,weight,weight] at main
  have base := cost x y z p (fun j => q (congrArg C.value j.symm)) (Ne.symm ne)
  have a : 1+rainbow C x y z i≤miss (C.read i x) r+miss (C.read i y) r+miss (C.read i z) r := by
    unfold rainbow outsideBoth
    split
    · omega
    · rename_i yz
      split
      · omega
      · rename_i nx
        exact moreLoss r (fun j => nx (.inl j)) (fun j => nx (.inr j)) yz
  have c : 1+outsideBoth C x y z i≤
      2*miss (C.read i x) r+miss (C.read i y) r+miss (C.read i z) r := by
    unfold outsideBoth
    split
    · omega
    · rename_i nx
      have := twoLoss r (show C.read i x≠C.read i y from fun j => nx (.inl j))
      have := twoLoss r (show C.read i x≠C.read i z from fun j => nx (.inr j))
      omega
  unfold bump;omega
end Triangular
