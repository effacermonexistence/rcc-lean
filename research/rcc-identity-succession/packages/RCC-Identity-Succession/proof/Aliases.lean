import Alphabet

/- Each world may admit several different implementations of the same
   protected continuation. The list is a bound, not a sensor. -/
namespace IS
open IW
variable {W A O : Type} {r b : Nat}
def width (g : Lab W (Fin r) O A) (b : Nat) :=
  ∀ w, ∃ f : Fin b → A, ∀ a, g.ok w a → ∃ i, f i=a

structure Frozen (g : Lab W (Fin r) O A) : Prop where
  total : ∀ w q, ∃ z v, g.step w q z v
  same : ∀ w q z v, g.step w q z v → ∀ a, g.ok w a ↔ g.ok v a

theorem blockers {g : Lab W (Fin r) O A} (h : width g b) (x : W)
    (C : Cell W) (fail : ¬can g 0 C) :
    ∃ f : Fin b → W, (∀ i, C (f i)) ∧
      ∀ a, g.ok x a → (∀ i, g.ok (f i) a) → False := by
  classical
  obtain ⟨u,c⟩ := h x
  have one (i : Fin b) : ∃ w, C w ∧ ¬g.ok w (u i) := by
    apply Classical.byContradiction
    intro no
    apply fail
    exact (IW.zero ..).mpr ⟨u i,fun w t => Classical.byContradiction (fun p => no ⟨w,t,p⟩)⟩
  let f := fun i => Classical.choose (one i)
  have m (i) : C (f i) ∧ ¬g.ok (f i) (u i) := Classical.choose_spec (one i)
  refine ⟨f,fun i => (m i).1,?_⟩
  intro a ok all
  obtain ⟨j,rfl⟩ := c a ok
  exact (m j).2 (all j)

theorem base [Nonempty A] {g : Lab W (Fin r) O A} (h : width g b) :
    small g 0 (b+1) := by
  intro C fail
  have existsX : ∃ x, C x := by
    apply Classical.byContradiction
    intro no
    exact fail ((IW.zero ..).mpr ⟨Classical.choice inferInstance,fun w t => False.elim (no ⟨w,t⟩)⟩)
  obtain ⟨x,c⟩ := existsX
  obtain ⟨f,m,v⟩ := blockers h x C fail
  refine ⟨Fin.cases x f,fun i => Fin.cases c (fun j => m j) i,?_⟩
  intro ok
  obtain ⟨a,ha⟩ := (IW.zero ..).mp ok
  exact v a (ha _ ⟨0,rfl⟩) (fun i => ha _ ⟨i.succ,rfl⟩)

theorem broad [Nonempty A] {g : Lab W (Fin r) O A}
    (hr : 0<r) (h : width g b) (d : Nat) : small g d ((b+1)*r^d) :=
  IW.upper hr (by omega) (base h) d

variable {g : Lab W (Fin r) Bool A}
def branch (g : Lab W (Fin r) Bool A) (C : Cell W) (q : Fin r) (z : Bool) : Cell W :=
  fun w => C w ∧ ∃ v, g.step w q z v

theorem equivalent (s : Frozen g) (C : Cell W) (q : Fin r) (z : Bool) :
    can g 0 (post g C q z) ↔ can g 0 (branch g C q z) := by
  rw [IW.zero,IW.zero]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    rintro w ⟨m,v,e⟩
    exact (s.same w q z v e a).mpr (h _ ⟨w,m,e⟩)
  rintro ⟨a,h⟩
  refine ⟨a,?_⟩
  rintro v ⟨w,m,e⟩
  exact (s.same w q z v e a).mp (h _ ⟨m,v,e⟩)

theorem stalled (s : Frozen g) {C : Cell W} (bad : ¬can g 1 C) (q : Fin r) :
    ∃ z, ¬can g 0 (branch g C q z) := by
  apply Classical.byContradiction
  intro no
  exact bad ((IW.split ..).mpr ⟨q,fun w _ => s.total w q,fun z =>
    (equivalent s C q z).mpr (Classical.byContradiction (fun h => no ⟨z,h⟩))⟩)

-- Reuse a failed terminal sample S. For any other question either
-- a bad branch intersects S (one pivot plus b blockers), or all of S
-- can emit the opposite reply, which is already fatal.
theorem reuse (s : Frozen g) (cap : width g b)
    {C S : Cell W} (fail : ¬can g 1 C) (bad : ¬can g 0 S)
    (x : W) (xmem : C x) (q : Fin r) :
    ∃ f : Fin b → W, (∀ i, C (f i)) ∧ ∀ D : Cell W,
      (∀ w, S w → D w) → (∀ i, D (f i)) → (∀ z, can g 0 (branch g D q z)) → False := by
  classical
  obtain ⟨z,stuck⟩ := stalled s fail q
  by_cases hit : ∃ w, S w ∧ ∃ v, g.step w q z v
  · obtain ⟨w,m,y,t⟩ := hit
    obtain ⟨f,a,k⟩ := blockers cap w _ stuck
    refine ⟨f,fun i => (a i).1,?_⟩
    intro D keep mem choices
    obtain ⟨u,legal⟩ := (IW.zero ..).mp (choices z)
    exact k u (legal w ⟨keep _ m,y,t⟩) (fun i => legal _ ⟨mem i,(a i).2⟩)
  refine ⟨fun _ => x,fun _ => xmem,?_⟩
  intro D keep _ choices
  apply bad
  apply weaken _ (choices (!z))
  intro w m
  obtain ⟨e,v,j⟩ := s.total w q
  have ne : e≠z := by
    intro eq
    subst e
    exact hit ⟨w,m,v,j⟩
  have eq : e=(!z) := by cases e <;> cases z <;> simp_all
  exact ⟨keep _ m,v,eq ▸ j⟩

theorem binaryBase [Nonempty A] (hr : 0<r) (s : Frozen g) (cap : width g b) :
    small g 1 (b*r+1) := by
  classical
  intro C fail
  let first : Fin r := ⟨0,hr⟩
  obtain ⟨z,stuck⟩ := stalled s fail first
  obtain ⟨f,m,bad⟩ := base cap _ stuck
  let extra := fun q => reuse s cap fail bad (f 0) (m 0).1 q
  let a := fun q => Classical.choose (extra q)
  let block := fun q (j : Fin b) => if q=first then f j.succ else a q j
  let u : Fin (b*r+1) → W :=
    Fin.cases (f 0) (fun i => block (headQ hr i) (tailQ hr i))
  have addr (q : Fin r) (j : Fin b) : u (slot q j).succ=block q j := by
    simp only [u,Fin.cases_succ,(slotParts hr q j).1,(slotParts hr q j).2]
  have keep : ∀ w, image f w → image u w := by
    rintro w ⟨i,rfl⟩
    induction i using Fin.cases with
    | zero => exact ⟨0,rfl⟩
    | succ j => exact ⟨_,(addr first j).trans (by simp [block])⟩
  refine ⟨u,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact (m 0).1
    | succ j =>
      change C (block _ _)
      unfold block
      split
      · exact (m _).1
      exact (Classical.choose_spec (extra _)).1 _
  intro win
  obtain ⟨q,_,p⟩ := (IW.split ..).mp win
  have all z' := (equivalent s _ _ _).mp (p z')
  by_cases eq : q=first
  · subst q
    apply bad
    apply weaken _ (all z)
    rintro _ ⟨i,rfl⟩
    exact ⟨keep _ ⟨i,rfl⟩,(m i).2⟩
  apply (Classical.choose_spec (extra q)).2 (image u) keep _ all
  intro j
  exact ⟨_,(addr q j).trans (by simp [block,eq];rfl)⟩

theorem binaryBound [Nonempty A] (hr : 0<r) (s : Frozen g) (cap : width g b)
    (d : Nat) : small g (d+1) ((b*r+1)*r^d) :=
  Nat.add_comm 1 d ▸ iterate hr (by omega) (binaryBase hr s cap) d
end IS
