import Triad
namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h t m : Nat} {x y z f g : W}

theorem touch (v : State C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (w : urgent C l b b t f g) :
    f=x ∨ f=y ∨ g=x ∨ g=y := by
  by_cases a : f=x
  · exact .inl a
  by_cases d : f=y
  · exact .inr (.inl d)
  by_cases c : g=x
  · exact .inr (.inr (.inl c))
  by_cases e : g=y
  · exact .inr (.inr (.inr e))
  have := v.crossing _ _ _ _ u.1 w.1 a d c e
  have := u.2.2.2
  have := w.2.2.2
  omega

theorem forcedCosts (v : State C s l b h t)
    (u : urgent C l b b t x y) (w : urgent C l b b t x z) (d : y≠z) :
    l y=b ∧ l z=b ∧ t=2*b+l x := by
  have := v.triple x y z u.1 (fun e => w.1 (congrArg C.value e.symm)) (Ne.symm d)
  have := u.2
  have := w.2
  omega

theorem chooseBoth (v : State C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (w : urgent C l b b t x z) (d : y≠z) :
    ∃ i ∈ s, permitted C l b b t i := by
  classical
  have costs := forcedCosts C v u w d
  have room := v.reserve x y z u.1 w.1 d
  have lx := u.2.1
  have sub : weight (rainbow C x y z) s≤weight (outsideBoth C x y z) s := by
    apply Geometry.weightLE
    intro i
    unfold rainbow;split <;> omega
  have ok : 0<weight (outsideBoth C x y z) s := by omega
  have get : ∃ i ∈ s, C.read i x≠C.read i y ∧ C.read i x≠C.read i z := by
    have aux (r : List I) (e : 0<weight (outsideBoth C x y z) r) :
        ∃ i ∈ r, C.read i x≠C.read i y ∧ C.read i x≠C.read i z := by
      induction r with
      | nil => simp [weight] at e
      | cons j t ih =>
        rw [weight] at e
        by_cases a : C.read j x=C.read j y ∨ C.read j x=C.read j z
        · have f : outsideBoth C x y z j=0 := if_pos a
          obtain ⟨i,m,k⟩ := ih (by omega)
          exact ⟨i,List.mem_cons_of_mem _ m,k⟩
        exact ⟨j,by simp,fun l => a (.inl l),fun l => a (.inr l)⟩
    exact aux s ok
  obtain ⟨i,m,k,r⟩ := get
  have edges (a) (j : urgent C l b b t x a) : C.read i x≠C.read i a := by
    by_cases e : y=a
    · rwa [←e]
    by_cases n : z=a
    · rwa [←n]
    have := v.fan x y z a u.1 w.1 j.1 d e n
    have := j.2.2.1;omega
  refine ⟨i,m,?_⟩
  intro a c j
  have left := touch C v pos u j
  have right := touch C v pos w j
  by_cases e : a=x
  · subst a;exact edges c j
  by_cases n : c=x
  · subst c;exact Ne.symm (edges a (reverseUrgent C j))
  have bad := j.1
  unfold opposed at bad
  have same := otherLabel C u.1 w.1
  rcases left with f|f|f|f <;> rcases right with g|g|g|g <;>
    first | contradiction | (simp_all only [ne_eq,not_true_eq_false])
  
theorem selectSite (v : State C s l b h t) (pos : 0<b) (pending : ¬close C b l) :
    ∃ i ∈ s, permitted C l b b t i := by
  classical
  by_cases e : ∃ x y, urgent C l b b t x y
  · obtain ⟨x,y,k⟩ := e
    by_cases a : ∃ z, urgent C l b b t x z ∧ y≠z
    · obtain ⟨z,u,d⟩ := a
      exact chooseBoth C v pos k u d
    by_cases o : ∃ z, urgent C l b b t y z ∧ x≠z
    · obtain ⟨z,u,d⟩ := o
      exact chooseBoth C v pos (reverseUrgent C k) u d
    obtain ⟨i,m,r⟩ := splitSite C v.room x y k.1 k.2.1 k.2.2.1
    have j (z) (f : urgent C l b b t x z) : C.read i x≠C.read i z := by
      have : y=z := Classical.byContradiction (fun l => a ⟨z,f,l⟩)
      rwa [←this]
    have b' (z) (f : urgent C l b b t y z) : C.read i y≠C.read i z := by
      have : x=z := Classical.byContradiction (fun l => o ⟨z,f,l⟩)
      rw [←this];exact Ne.symm r
    refine ⟨i,m,?_⟩
    intro f g u
    rcases touch C v pos k u with rfl|rfl|rfl|rfl
    · exact j _ u
    · exact b' _ u
    · exact Ne.symm (j _ (reverseUrgent C u))
    exact Ne.symm (b' _ (reverseUrgent C u))
  obtain ⟨i,m⟩ := anySite C v.room pending
  exact ⟨i,m,fun x y k => False.elim (e ⟨x,y,k⟩)⟩

theorem finish (v : State C s l b h t) (pos : 0<b) (time : 3*b+h+1≤m+t) :
    win C b m s l h := by
  classical
  induction m generalizing t s l h with
  | zero => exact spent C v.time (by omega)
  | succ m ih =>
    rw [win]
    by_cases pending : close C b l
    · exact .inl pending
    obtain ⟨i,u,w⟩ := selectSite C v pos pending
    obtain ⟨a,g,rfl⟩ := List.mem_iff_append.mp u
    have e : (a++i::g).Perm (i::(a++g)) := List.perm_middle
    exact .inr ⟨i,_,e,fun r => ih (update C v e w r) (by omega),
      fun k => ih (carry C v e k) (by omega)⟩
end Triangular
