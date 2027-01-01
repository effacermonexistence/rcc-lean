import Moment
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h t m : Nat} {x y z : W}

omit [DecidableEq Y] in
theorem reverseUrgent (e : urgent C l b b t x y) : urgent C l b b t y x :=
  ⟨Ne.symm e.1,e.2.2.1,e.2.1,by rw [e.2.2.2];omega⟩

theorem star (v : Moment C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (order : l x≤l y)
    (i : I) (disc : ∀ z, urgent C l b b t x z → C.read i x≠C.read i z) :
    permitted C l b b t i := by
  have center (f g : W) (k : urgent C l b b t f g) (eq : C.value x=C.value f) :
      C.read i f≠C.read i g := by
    by_cases same : x=f
    · subst f;exact disc g k
    have := v.duo x f eq same
    obtain ⟨_,_,_,e⟩ := u
    obtain ⟨_,_,_,r⟩ := k
    omega
  intro f g k
  by_cases e : C.value x=C.value f
  · exact center f g k e
  exact Ne.symm (center g f (reverseUrgent C k) (otherLabel C (x:=f) (Ne.symm e) k.1))

theorem tension (v : Moment C s l b h t)
    (u : urgent C l b b t x y) (a : urgent C l b b t x z) (d : y≠z) :
    t=2*b ∧ l x=0 ∧ l y=b ∧ l z=b := by
  have := v.duo y z (otherLabel C u.1 a.1) d
  obtain ⟨_,_,_,_⟩ := u
  obtain ⟨_,_,_,_⟩ := a
  omega

theorem leaves (v : Moment C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (a : urgent C l b b t x z) (d : y≠z)
    (w : W) (k : urgent C l b b t x w) : w=y ∨ w=z := by
  by_cases p : w=y
  · exact .inl p
  by_cases q : w=z
  · exact .inr q
  have := v.trio y z w (otherLabel C u.1 a.1) (otherLabel C u.1 k.1) d (Ne.symm p) (Ne.symm q)
  have := tension C v u a d
  have := k.2.2.1
  omega

theorem select (v : Moment C s l b h t) (pos : 0<b) (pending : ¬close C b l) :
    ∃ i ∈ s, permitted C l b b t i := by
  classical
  by_cases k : ∃ x y, urgent C l b b t x y
  · have e : ∃ x y, urgent C l b b t x y ∧ l x≤l y := by
      obtain ⟨u,w,r⟩ := k
      rcases Nat.le_total (l u) (l w) with j|j
      · exact ⟨u,w,r,j⟩
      exact ⟨w,u,reverseUrgent C r,j⟩
    obtain ⟨x,y,q,le⟩ := e
    by_cases another : ∃ z, urgent C l b b t x z ∧ y≠z
    · obtain ⟨z,a,d⟩ := another
      have p := v.extra x y z q.1 a.1 d
      have := tension C v q a d
      have positive : 0<weight (outsideBoth C x y z) s := by omega
      have find : ∃ i ∈ s, C.read i x≠C.read i y ∧ C.read i x≠C.read i z := by
        apply Classical.byContradiction
        intro no
        have zero (g : List I) (sub : ∀ i ∈ g, i ∈ s) : weight (outsideBoth C x y z) g=0 := by
          induction g with
          | nil => rfl
          | cons i g ih =>
            have j : C.read i x=C.read i y ∨ C.read i x=C.read i z := by
              apply Classical.byContradiction
              intro f
              exact no ⟨i,sub i (by simp),fun a => f (.inl a),fun a => f (.inr a)⟩
            have a : outsideBoth C x y z i=0 := if_pos j
            rw [weight,a,ih (fun j b => sub j (by simp [b]))]
        have := zero s (fun i b => b)
        omega
      obtain ⟨i,u,f,g⟩ := find
      refine ⟨i,u,star C v pos q le i ?_⟩
      intro w k
      rcases leaves C v pos q a d w k with rfl|rfl
      · exact f
      exact g
    obtain ⟨i,u,r⟩ := splitSite C v.room x y q.1 q.2.1 q.2.2.1
    refine ⟨i,u,star C v pos q le i ?_⟩
    intro w j
    by_cases a : y=w
    · subst w;exact r
    exact False.elim (another ⟨w,j,a⟩)
  obtain ⟨i,u⟩ := anySite C v.room pending
  exact ⟨i,u,fun x y r => False.elim (k ⟨x,y,r⟩)⟩

theorem attain (v : Moment C s l b h t) (pos : 0<b) (time : 3*b+h+1≤m+t) :
    win C b m s l h := by
  classical
  induction m generalizing t s l h with
  | zero => exact spent C v.time (by omega)
  | succ m ih =>
    rw [win]
    by_cases pending : close C b l
    · exact .inl pending
    obtain ⟨i,u,w⟩ := select C v pos pending
    obtain ⟨a,g,rfl⟩ := List.mem_iff_append.mp u
    have e : (a++i::g).Perm (i::(a++g)) := List.perm_middle
    exact .inr ⟨i,_,e,fun r => ih (addOne C v e w r) (by omega),
      fun k => ih (dropOne C v e k) (by omega)⟩

theorem oneLess (v : thin C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧ escape C s h := by
  constructor
  · exact fun w => ⟨necessity C w,necessaryEscape C w⟩
  rintro ⟨d,e⟩
  exact attain C (beginAt C v d e) pos (by omega)

theorem spectrum (v : thin C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧
    ∀ x y z, opposed C x y → opposed C x z → y≠z →
      s.length+h < dist C x y s+dist C x z s := by
  rw [oneLess C v pos]
  apply and_congr_right
  intro _
  constructor
  · intro g x y z p q e
    have := sumIdentity C (unpack C v) x y z p q e
    have := g x y z p q e
    omega
  intro g x y z p q e
  have := sumIdentity C (unpack C v) x y z p q e
  have := g x y z p q e
  omega

theorem sharpIff (v : thin C s 0) (pos : 0<b) (d : enough C s b h) :
    (can C s b h (3*b+h+2) ∧ ¬can C s b h (3*b+h+1)) ↔ ¬escape C s h := by
  have w : can C s b h (3*b+h+2) := (budgetIff C v (by omega)).mpr d
  rw [oneLess C v pos]
  simp [w,d]
end Inverse
