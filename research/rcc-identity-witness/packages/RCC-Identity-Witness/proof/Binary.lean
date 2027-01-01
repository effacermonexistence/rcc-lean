import Audit

/- Exactly two reply symbols and two intended outcomes. No missing
   replies, no change to the target. The transition may be nondeterministic. -/
namespace IW.Binary
variable {W : Type} {r : Nat}
structure Law (g : Lab W (Fin r) Bool Bool) (t : W → Bool) : Prop where
  total : ∀ w q, ∃ z v, g.step w q z v
  fixed : ∀ w a, g.ok w a ↔ a=t w
  keeps : ∀ w q z v, g.step w q z v → t v=t w

variable {g : Lab W (Fin r) Bool Bool} {t : W → Bool}
def reply (g : Lab W (Fin r) Bool Bool) (w : W) (q : Fin r) (z : Bool) :=
  ∃ v, g.step w q z v

theorem oneIff (l : Law g t) (C : Cell W) :
    can g 1 C ↔ ∃ q : Fin r, ∃ p : Bool → Bool,
      ∀ w, C w → ∀ z, reply g w q z → p z=t w := by
  constructor
  · intro h
    obtain ⟨q,_,k⟩ := (IW.split ..).mp h
    have a z := (zero ..).mp (k z)
    refine ⟨q,fun z => Classical.choose (a z),?_⟩
    rintro w mem z ⟨v,e⟩
    exact ((l.fixed ..).mp (Classical.choose_spec (a z) v ⟨w,mem,e⟩)).trans (l.keeps _ _ _ _ e)
  rintro ⟨q,p,h⟩
  refine (IW.split ..).mpr ⟨q,fun w _ => l.total w q,fun z => (zero ..).mpr ⟨p z,?_⟩⟩
  rintro v ⟨w,m,e⟩
  exact (l.fixed ..).mpr ((h _ m z ⟨_,e⟩).trans (l.keeps _ _ _ _ e).symm)

theorem collision (l : Law g t) {C : Cell W} (bad : ¬can g 1 C) (q : Fin r) :
    ∃ x y z, C x ∧ C y ∧ reply g x q z ∧ reply g y q z ∧ t x≠t y := by
  classical
  apply Classical.byContradiction
  intro no
  have possible (z : Bool) : ∃ a, ∀ w, C w → reply g w q z → a=t w := by
    by_cases haveX : ∃ x, C x ∧ reply g x q z
    · obtain ⟨x,m,e⟩ := haveX
      exact ⟨t x,fun y n f => Classical.byContradiction (fun v => no ⟨x,y,z,m,n,e,f,v⟩)⟩
    exact ⟨false,fun w m e => False.elim (haveX ⟨w,m,e⟩)⟩
  apply bad
  exact (oneIff l C).mpr ⟨q,fun z => Classical.choose (possible z),
    fun w m z => Classical.choose_spec (possible z) w m⟩

def orient (x z : Bool) (u : Bool) := if u=z then x else !x

theorem forced (p : Bool → Bool) (z v : Bool) (n : p z≠p v) :
    ∀ u, p u=orient (p z) z u := by
  intro u
  cases z <;> cases v <;> cases u <;> cases a : p false <;> cases b : p true <;>
    simp_all [orient]

theorem one (hr : 0<r) (l : Law g t) : small g 1 (r+1) := by
  classical
  intro C bad
  let q0 : Fin r := ⟨0,hr⟩
  obtain ⟨x,y,z,m,n,rx,ry,ne⟩ := collision l bad q0
  have partner (q : Fin r) : ∃ u, C u ∧ (q=q0 → u=y) ∧
      ∃ i j, reply g x q i ∧ reply g u q j ∧ orient (t x) i j≠t u := by
    by_cases eq : q=q0
    · subst q
      exact ⟨y,n,fun _ => rfl,z,z,rx,ry,by simpa [orient] using ne⟩
    obtain ⟨i,v,a⟩ := l.total x q
    apply Classical.byContradiction
    intro no
    apply bad
    refine (oneIff l C).mpr ⟨q,orient (t x) i,?_⟩
    intro w k j b
    exact Classical.byContradiction (fun e =>
      no ⟨w,k,fun h => False.elim (eq h),i,j,⟨v,a⟩,b,e⟩)
  let u := fun q => Classical.choose (partner q)
  have data (q) : C (u q) ∧ (q=q0 → u q=y) ∧
      ∃ i j, reply g x q i ∧ reply g (u q) q j ∧ orient (t x) i j≠t (u q) :=
    Classical.choose_spec (partner q)
  let f : Fin (r+1) → W := Fin.cases x u
  refine ⟨f,?_,?_⟩
  · intro i
    exact Fin.cases m (fun j => (data j).1) i
  intro good
  obtain ⟨q,p,h⟩ := (oneIff l _).mp good
  obtain ⟨i,j,ex,eu,miss⟩ := (data q).2.2
  have hx : p i=t x := h x ⟨0,rfl⟩ i ex
  have hu : p j=t (u q) := h (u q) ⟨q.succ,rfl⟩ j eu
  obtain ⟨v,w,rw'⟩ := l.total y q
  have hy := h y ⟨q0.succ,(data q0).2.1 rfl⟩ v ⟨w,rw'⟩
  have pn : p i≠p v := by rw [hx,hy];exact ne
  have corr := forced p i v pn j
  rw [hx,hu] at corr
  exact miss corr.symm

theorem upperBits (hr : 0<r) (l : Law g t) (d : Nat) :
    small g (d+1) ((r+1)*r^d) := by
  rw [Nat.add_comm d 1]
  exact iterate hr (by omega) (one hr l) d
end IW.Binary
