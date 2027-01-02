import ReadGame
namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]
variable (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h a t m : Nat}

-- t counts only non-erased replies. The third inequality prevents
-- excessive future ambiguity by steering the next read at equality.
structure Ledger (s : List I) (l : W → Nat) (b h a t : Nat) : Prop where
  reserve : ∀ x y, C.value x≠C.value y → 2*b+h<l x+l y+dist C x y s
  same : ∀ x y, C.value x=C.value y → x≠y →
    t+s.length≤a+l x+l y+dist C x y s
  balance : ∀ x y, C.value x≠C.value y → l x≤b → l y≤b →
    t≤a+b+1+l x+l y

def tight (l : W → Nat) (b a t : Nat) (x y : W) :=
  C.value x≠C.value y ∧ l x≤b ∧ l y≤b ∧ t=a+b+1+l x+l y

def focus (l : W → Nat) (b a t : Nat) (i : I) :=
  ∀ x y, tight C l b a t x y → C.read i x≠C.read i y

theorem single (v : Ledger C s l b h a t) {x y : W} (r : tight C l b a t x y)
    (z : W) (lz : l z≤b) : z=x ∨ z=y := by
  obtain ⟨k,_,_,eq⟩ := r
  by_cases p : z=x
  · exact .inl p
  by_cases q : z=y
  · exact .inr q
  by_cases e : C.value x=C.value z
  · have := v.same x z e (Ne.symm p)
    have := lengthCap C x z s
    omega
  have f : C.value y=C.value z := by
    cases a1 : C.value x <;> cases a2 : C.value y <;> cases a3 : C.value z <;>
      simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true]
  have := v.same y z f (Ne.symm q)
  have := lengthCap C y z s
  omega

theorem pick (v : Ledger C s l b h a t) (pending : ¬close C b l) :
    ∃ i u, s.Perm (i::u) ∧ focus C l b a t i := by
  classical
  have find (x y) (ne : C.value x≠C.value y) (lx : l x≤b) (ly : l y≤b) :
      ∃ i u, s.Perm (i::u) ∧ C.read i x≠C.read i y := by
    have pos := v.reserve x y ne
    have some : ∃ i ∈ s, C.read i x≠C.read i y := by
      apply Classical.byContradiction
      intro no
      have q := (aligned C x y s).mpr
        (fun i m => Classical.byContradiction fun e => no ⟨i,m,e⟩)
      omega
    obtain ⟨i,mem,k⟩ := some
    obtain ⟨u,w,eq⟩ := List.mem_iff_append.mp mem
    exact ⟨i,u++w,eq.symm ▸ List.perm_middle,k⟩
  by_cases r : ∃ x y, tight C l b a t x y
  · obtain ⟨x,y,z⟩ := r
    obtain ⟨i,u,d,q⟩ := find x y z.1 z.2.1 z.2.2.1
    refine ⟨i,u,d,?_⟩
    intro f g k
    have ne := k.1
    rcases single C v z f k.2.1 with rfl|rfl <;>
      rcases single C v z g k.2.2.1 with rfl|rfl <;> first | exact q | exact Ne.symm q | contradiction
  have e : ∃ x y, C.value x≠C.value y ∧ l x≤b ∧ l y≤b := by
    apply Classical.byContradiction
    intro no
    exact pending fun x y hx hy => Classical.byContradiction fun ne => no ⟨x,y,ne,hx,hy⟩
  obtain ⟨x,y,ne,hx,hy⟩ := e
  obtain ⟨i,u,d,_⟩ := find x y ne hx hy
  exact ⟨i,u,d,fun z w k => False.elim (r ⟨z,w,k⟩)⟩

theorem answer (v : Ledger C s l b h a t) {u : List I} {i : I}
    (p : s.Perm (i::u)) (f : focus C l b a t i) (r : Y) :
    Ledger C u (bump C l i r) b h a (t+1) := by
  constructor
  · intro x y ne
    have m := v.reserve x y ne
    rw [permutation C x y p,dist] at m
    have := triangle (C.read i x) (C.read i y) r
    unfold bump;omega
  · intro x y eq ne
    have m := v.same x y eq ne
    rw [permutation C x y p,dist,p.length_eq,List.length_cons] at m
    have := triangle (C.read i x) (C.read i y) r
    unfold bump;omega
  intro x y ne hx hy
  unfold bump at hx hy ⊢
  have m := v.balance x y ne (by omega) (by omega)
  by_cases eq : t=a+b+1+l x+l y
  · have z : miss (C.read i x) (C.read i y)=1 := if_neg (f x y ⟨ne,by omega,by omega,eq⟩)
    have := triangle (C.read i x) (C.read i y) r
    omega
  omega

theorem hole (v : Ledger C s l b h a t) {u : List I} {i : I}
    (p : s.Perm (i::u)) (k : 0<h) : Ledger C u l b (h-1) a t := by
  have e (x y) : miss (C.read i x) (C.read i y)≤1 := by unfold miss;split <;> omega
  refine ⟨?_,?_,v.balance⟩
  · intro x y ne
    have m := v.reserve x y ne
    rw [permutation C x y p,dist] at m
    have := e x y
    omega
  intro x y eq ne
  have m := v.same x y eq ne
  rw [permutation C x y p,dist,p.length_eq,List.length_cons] at m
  have := e x y
  omega

theorem finish (v : Ledger C s l b h a t) (room : a+3*b+2+h≤m+t) : win C b m s l h := by
  classical
  induction m generalizing s l h t with
  | zero =>
    intro x y hx hy
    apply Classical.byContradiction
    intro no
    have := v.balance x y no hx hy
    omega
  | succ m ih =>
    rw [win]
    by_cases e : close C b l
    · exact Or.inl e
    obtain ⟨i,u,p,f⟩ := pick C v e
    exact Or.inr ⟨i,u,p,fun r => ih (answer C v p f r) (by omega),
      fun k => ih (hole C v p k) (by omega)⟩

theorem budgetIff (n : thin C s a) (room : a+3*b+2+h≤m) :
    can C s b h m ↔ enough C s b h := by
  refine ⟨necessity C,?_⟩
  intro ok
  have v : Ledger C s (fun _ => 0) b h a 0 := by
    constructor
    · simpa using ok
    · simpa using n
    exact fun _ _ _ _ _ => Nat.zero_le _
  exact finish C v (by omega)

end ReadGame
