import NoRepeat
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h r t : Nat}

def opposed (x y : W) := C.value x≠C.value y
def ready (s : List I) (l : W → Nat) (b h : Nat) :=
  ∀ x y, opposed C x y → 2*b+h < l x+l y+dist C x y s
def safe (l : W → Nat) (b r t : Nat) :=
  ∀ x y, opposed C x y → l x≤b → l y≤b → t≤r+l x+l y
def urgent (l : W → Nat) (b r t : Nat) (x y : W) :=
  opposed C x y ∧ l x≤b ∧ l y≤b ∧ t=r+l x+l y
def permitted (l : W → Nat) (b r t : Nat) (i : I) :=
  ∀ x y, urgent C l b r t x y → C.read i x≠C.read i y

theorem shift (p : s.Perm (i::u)) (v : ready C s l b h) (z : Y) :
    ready C u (bump C l i z) b h := by
  intro x y a
  have m := v x y a
  rw [permutation C x y p,dist] at m
  have := triangle (C.read i x) (C.read i y) z
  unfold bump;omega

theorem discard (p : s.Perm (i::u)) (v : ready C s l b h) (k : 0<h) :
    ready C u l b (h-1) := by
  intro x y a
  have m := v x y a
  rw [permutation C x y p,dist] at m
  unfold miss at m;split at m <;> omega

theorem spend (v : safe C l b r t) (p : permitted C l b r t i) (z : Y) :
    safe C (bump C l i z) b r (t+1) := by
  intro x y ne hx hy
  unfold bump at hx hy ⊢
  have m := v x y ne (by omega) (by omega)
  by_cases eq : t=r+l x+l y
  · have d : miss (C.read i x) (C.read i y)=1 := if_neg (p x y ⟨ne,by omega,by omega,eq⟩)
    have := triangle (C.read i x) (C.read i y) z
    omega
  omega

omit [DecidableEq Y] in
theorem spent (v : safe C l b r t) (k : r+2*b+1≤t) : close C b l := by
  intro x y hx hy
  apply Classical.byContradiction
  intro no
  have := v x y no hx hy
  omega

theorem splitSite (v : ready C s l b h) (x y : W) (ne : opposed C x y)
    (hx : l x≤b) (hy : l y≤b) : ∃ i ∈ s, C.read i x≠C.read i y := by
  apply Classical.byContradiction
  intro no
  have e := (aligned C x y s).mpr
    (fun i m => Classical.byContradiction fun a => no ⟨i,m,a⟩)
  have := v x y ne
  omega

theorem anySite (v : ready C s l b h) (z : ¬close C b l) : ∃ i, i ∈ s := by
  apply Classical.byContradiction
  intro no
  apply z
  intro x y a m
  apply Classical.byContradiction
  intro e
  obtain ⟨i,k,_⟩ := splitSite C v x y e a m
  exact no ⟨i,k⟩

theorem mono (s : List I) (b h m m' : Nat) (w : win C b m s l h) (le : m≤m') :
    win C b m' s l h := by
  induction m generalizing s l h m' with
  | zero =>
    cases m' with
    | zero => exact w
    | succ _ => exact Or.inl w
  | succ m ih =>
    cases m' with
    | zero => omega
    | succ r =>
      rw [win] at w ⊢
      rcases w with e|⟨i,u,p,g,v⟩
      · exact .inl e
      exact .inr ⟨i,u,p,fun z => ih _ _ _ (g z) (by omega),
        fun q => ih _ _ _ (v q) (by omega)⟩

-- A deadline-tight pair forces the next read to separate it.
theorem mandatory {m : Nat} (e : t+(m+1)=r+2*b+h+1)
    (w : ∀ z, win C b m u (bump C l i z) h) : permitted C l b r t i := by
  rintro x y ⟨ne,hx,hy,a⟩ eq
  have p : bump C l i (C.read i x) x=l x := by simp [bump,miss]
  have q : bump C l i (C.read i x) y=l y := by simp [bump,miss,eq]
  have k := (noConfusion C (w (C.read i x)) x y ne (by omega) (by omega)).2
  omega

end Inverse
