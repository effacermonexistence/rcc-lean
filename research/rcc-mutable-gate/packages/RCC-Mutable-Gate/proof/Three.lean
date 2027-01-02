import Gate
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h a t m : Nat}

def joint (x y z : W) (i : I) :=
  if C.read i x=C.read i y ∧ C.read i x=C.read i z then 1 else 0

def sparse (s : List I) (a : Nat) :=
  ∀ x y z, opposed C x y → z≠x → z≠y → weight (joint C x y z) s≤a

-- This retains only the incidence of triple coincidences. Even
-- arbitrarily many agreements within a label need not cost anything.
def three (s : List I) (l : W → Nat) (a t : Nat) :=
  ∀ x y z, opposed C x y → z≠x → z≠y →
    t+weight (joint C x y z) s ≤ a+l x+l y+l z

theorem relax (v : thin C s a) : sparse C s a := by
  intro x y z ne dx dy
  have upper (w : W) (same : C.value w=C.value z) (diff : w≠z)
      (sub : ∀ i, C.read i x=C.read i y → C.read i x=C.read i z → C.read i w=C.read i z) :
      weight (joint C x y z) s≤a := by
    have d := v w z same diff
    have e (l : List I) : weight (joint C x y z) l + dist C w z l ≤ l.length := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons j l ih =>
        rw [weight,dist,List.length_cons]
        have p : joint C x y z j + miss (C.read j w) (C.read j z) ≤ 1 := by
          unfold joint
          split
          · rename_i h
            simp [miss,sub j h.1 h.2]
          unfold miss;split <;> omega
        omega
    have := e s;omega
  by_cases q : C.value x=C.value z
  · exact upper x q dx.symm (fun _ _ h => h)
  have k : C.value y=C.value z := by
    unfold opposed at ne
    cases e1 : C.value x <;> cases e2 : C.value y <;> cases e3 : C.value z <;>
      simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true]
  exact upper y k dy.symm (fun _ e f => e.symm.trans f)

theorem threeStep (v : three C s l a t) (p : s.Perm (i::u)) (r : Y) :
    three C u (bump C l i r) a (t+1) := by
  intro x y z ne dx dy
  have k := v x y z ne dx dy
  rw [weightPerm _ p,weight] at k
  have guard : 1≤joint C x y z i+miss (C.read i x) r+miss (C.read i y) r+miss (C.read i z) r := by
    unfold miss
    by_cases f : C.read i x=r
    · by_cases g : C.read i y=r
      · by_cases h : C.read i z=r
        · simp [joint,f,g,h]
        rw [if_neg h];omega
      rw [if_neg g];omega
    rw [if_neg f];omega
  unfold bump;omega

theorem threeErase (v : three C s l a t) (p : s.Perm (i::u)) : three C u l a t := by
  intro x y z ne dx dy
  have k := v x y z ne dx dy
  rw [weightPerm _ p,weight] at k;omega

theorem threePolicy (v : three C s l a t) (d : ready C s l b h)
    (z : ¬close C b l) : ∃ i ∈ s, permitted C l b (a+b+1) t i := by
  classical
  by_cases hit : ∃ x y, urgent C l b (a+b+1) t x y
  · obtain ⟨x,y,e⟩ := hit
    obtain ⟨ne,hx,hy,tight⟩ := e
    obtain ⟨i,r,f⟩ := splitSite C d x y ne hx hy
    have only (w) (k : l w≤b) : w=x ∨ w=y := by
      by_cases ex : w=x
      · exact .inl ex
      by_cases ey : w=y
      · exact .inr ey
      have := v x y w ne ex ey;omega
    refine ⟨i,r,?_⟩
    rintro w j ⟨diff,m,n,_⟩
    unfold opposed at diff
    rcases only w m with rfl|rfl <;> rcases only j n with rfl|rfl <;>
      first | exact f | exact f.symm | contradiction
  obtain ⟨i,r⟩ := anySite C d z
  exact ⟨i,r,fun x y e => False.elim (hit ⟨x,y,e⟩)⟩

theorem threeWin (v : three C s l a t) (d : ready C s l b h) (p : safe C l b (a+b+1) t)
    (time : a+3*b+h+2≤m+t) : win C b m s l h := by
  classical
  induction m generalizing t s l h with
  | zero => exact spent C p (by omega)
  | succ m ih =>
    rw [win]
    by_cases z : close C b l
    · exact .inl z
    obtain ⟨i,r,f⟩ := threePolicy C v d z
    obtain ⟨w,g,rfl⟩ := List.mem_iff_append.mp r
    have e : (w++i::g).Perm (i::(w++g)) := List.perm_middle
    exact .inr ⟨i,_,e,fun y => ih (threeStep C v e y) (shift C e d y) (spend C p f y) (by omega),
      fun k => ih (threeErase C v e) (discard C e d k) p (by omega)⟩

theorem tripleLaw (g : sparse C s a) (room : a+3*b+h+2≤m) :
    can C s b h m ↔ enough C s b h := by
  refine ⟨necessity C,fun v => threeWin C (a:=a) (t:=0) ?_ ?_ ?_ room⟩
  · simpa [three] using g
  · simpa [ready,opposed] using v
  exact fun _ _ _ _ _ => Nat.zero_le _
end Inverse
