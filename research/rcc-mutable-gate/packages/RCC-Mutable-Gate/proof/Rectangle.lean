import Bank
namespace Depth
open ReadGame Inverse
abbrev Side (W : Type) := W → Prop
variable {W I Y : Type} (C : System W I Y)

def big (P : Side W) := ∃ a c, P a ∧ P c ∧ a≠c
def flat (P : Side W) (i : I) := ∃ y, ∀ x, P x → C.read i x=y
def separates (P Q : Side W) (i : I) :=
  ∀ x y, P x → Q y → C.read i x≠C.read i y
def spl (P Q : Side W) (i : I) := separates C P Q i ∧ ¬flat C P i
def spr (P Q : Side W) (i : I) := separates C P Q i ∧ ¬flat C Q i
def both (P Q : Side W) (i : I) := spl C P Q i ∧ ¬flat C Q i

-- a, c and h are residual corruption slots for the left shore,
-- right shore, and marked omissions. These are the four Hall tests.
def jam (s : List I) (P Q : Side W) (a c h : Nat) :=
  count s (separates C P Q)≤a+c+h ∧
  count s (spl C P Q)≤a+h ∧ count s (spr C P Q)≤c+h ∧
  count s (both C P Q)≤h

def corners (s : List I) (b h : Nat) :=
  ∀ P Q, big P → big Q → (∀ x y, P x → Q y → opposed C x y) → ¬jam C s P Q b b h

variable {P Q : Side W} {s u : List I} {a c h : Nat} {i : I}

theorem balance (s : List I) (P Q : Side W) :
    count s (spl C P Q) + count s (spr C P Q) ≤
      count s (separates C P Q)+count s (both C P Q) := by
  classical
  induction s with
  | nil => exact Nat.le_refl _
  | cons j u ih =>
    have e := List.Perm.refl (j::u)
    rw [cut e _,cut e (spr C P Q),cut e (separates C P Q),cut e (both C P Q)]
    have t : ind (spl C P Q) j+ind (spr C P Q) j ≤
        ind (separates C P Q) j + ind (both C P Q) j := by
      by_cases d : spl C P Q j
      · rw [hit d,hit d.1]
        by_cases f : spr C P Q j
        · have g : both C P Q j := ⟨d,f.2⟩
          rw [hit f,hit g];omega
        rw [fail f];omega
      rw [fail d]
      by_cases f : spr C P Q j
      · rw [hit f,hit f.1];omega
      rw [fail f];omega
    omega

theorem spendSlot (p : s.Perm (i::u)) (e : separates C P Q i) (v : jam C s P Q a c h) :
    (0<h ∧ jam C u P Q a c (h-1)) ∨
    (flat C Q i ∧ 0<a ∧ jam C u P Q (a-1) c h) ∨
    (flat C P i ∧ 0<c ∧ jam C u P Q a (c-1) h) := by
  classical
  unfold jam at *
  rw [cut p _,cut p (spl C P Q),cut p (spr C P Q),cut p (both C P Q),hit e] at v
  have ba := balance C u P Q
  have one (D E : I → Prop) (f : ∀ j, D j → E j) : count u D≤count u E := by
    apply Geometry.weightLE
    intro j
    by_cases d : D j
    · rw [hit d,hit (f j d)];omega
    rw [fail d];omega
  have := one _ _ (fun j (x : spl C P Q j) => x.1)
  have := one _ _ (fun j (x : spr C P Q j) => x.1)
  have := one _ _ (fun j (x : both C P Q j) => x.1)
  have t : count u (both C P Q)≤count u (spr C P Q) :=
    one _ _ (fun _ x => ⟨x.1.1,x.2⟩)
  by_cases l : flat C P i <;> by_cases r : flat C Q i
  · simp only [l,r,true_and];omega
  · have k : spr C P Q i := ⟨e,r⟩
    rw [hit k] at v
    simp only [l,r,true_and,false_and,false_or];omega
  · have k : spl C P Q i := ⟨e,l⟩
    rw [hit k] at v
    simp only [l,r,true_and,false_and,or_false];omega
  · have k : both C P Q i := ⟨⟨e,l⟩,r⟩
    rw [hit k,hit k.1,hit (show spr C P Q i from ⟨e,r⟩)] at v
    exact .inl (by omega)

theorem plusSlot (p : s.Perm (i::u)) (v :
    (0<h ∧ jam C u P Q a c (h-1)) ∨
    (flat C Q i ∧ 0<a ∧ jam C u P Q (a-1) c h) ∨
    (flat C P i ∧ 0<c ∧ jam C u P Q a (c-1) h)) : jam C s P Q a c h := by
  unfold jam at *
  rw [cut p _,cut p (spl C P Q),cut p (spr C P Q),cut p (both C P Q)]
  have := atMost (separates C P Q) i
  have := atMost (spl C P Q) i
  have := atMost (spr C P Q) i
  have := atMost (both C P Q) i
  rcases v with d | ⟨r,e⟩ | ⟨l,e⟩
  · omega
  · have y : ¬spr C P Q i := fun k => k.2 r
    have z : ¬both C P Q i := fun k => k.2 r
    rw [fail y,fail z];omega
  have y : ¬spl C P Q i := fun k => k.2 l
  have z : ¬both C P Q i := fun k => y k.1
  rw [fail y,fail z];omega

theorem usable (v : ¬jam C s P Q a c h) : ∃ j ∈ s, separates C P Q j := by
  classical
  apply Classical.byContradiction
  intro no
  have z (f : I → Prop) (e : ∀ j, f j → separates C P Q j) :
      count s f=0 := by
    clear v
    induction s with
    | nil => rfl
    | cons i t ih =>
      have d : ¬f i := fun u => no ⟨i,by simp,e i u⟩
      rw [cut (List.Perm.refl _),fail d,ih (fun ⟨j,h,e⟩ => no ⟨j,by simp [h],e⟩)]
  apply v
  unfold jam
  rw [z _ (fun _ g => g),z _ (fun _ g => g.1),z _ (fun _ g => g.1),z _ (fun _ g => g.1.1)]
  omega
end Depth
