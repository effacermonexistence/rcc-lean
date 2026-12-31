import Outside
namespace Checkable
open ProbeBasis
variable {X E : Type}

def reverse (o : Order X) : Order X :=
  ⟨fun x y => o.le y x,o.refl,fun f g => o.trans g f,fun f g => o.anti g f⟩
def complement (d : Map X E) : Map X E := fun x e => ¬d x e

theorem dual (o : Order X) (d : Map X E) (q : X → Prop) :
    lower o d q ↔ upper (reverse o) (complement d) q := by
  classical
  simp [lower,upper,reverse,complement]

def both (o : Order X) (d : Map X E) (x : X) :=
  frontier o d x ∨ frontier (reverse o) (complement d) x

theorem minimum (o : Order X) (d : Map X E) (q : X → Prop)
    (all : List X) (full : ∀ x, x∈all) (md : mono o d) :
    (∀ a, mono o a → agrees q a d → sub a d ∧ sub d a) ↔
    ∀ x, both o d x → q x := by
  rw [twoSided o d q md,dual,least _ _ _ all full,least _ _ _ all full]
  constructor
  · rintro ⟨u,l⟩ x (h|h)
    · exact u x h
    exact l x h
  intro h;exact ⟨fun x e => h x (.inl e),fun x e => h x (.inr e)⟩

structure Space (X E : Type) where
  ord : Order X
  le : X → X → Bool
  reflect : ∀ x y, le x y=true ↔ ord.le x y
  rows : List X
  cols : List E
  completeX : ∀ x, x∈rows
  completeE : ∀ e, e∈cols

abbrev Bits (X E : Type) := X → E → Bool
def asProp (d : Bits X E) : Map X E := fun x e => d x e=true
variable (s : Space X E) (d a : Bits X E)

def required (x : X) :=
  s.cols.any fun e => !d x e &&
    s.rows.all (fun y => !s.le x y || d y e || s.le y x)
def selected := s.rows.filter (required s d)
def pass := (selected s d).all fun x =>
  s.cols.all fun e => !a x e || d x e

theorem characterization (x : X) :
    required s d x=true ↔ frontier s.ord (asProp d) x := by
  simp only [required,List.any_eq_true,s.completeE,true_and,
    Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,s.completeX,forall_const,
    Bool.or_eq_true,frontier,maximal,asProp]
  constructor
  · rintro ⟨e,u,h⟩
    refine ⟨e,by simp [u],?_⟩
    intro y g w
    have t := h y
    have b := (s.reflect x y).mpr g
    simp [b,w] at t
    exact s.ord.anti ((s.reflect ..).mp t) g
  rintro ⟨e,u,h⟩
  refine ⟨e,by simpa using u,?_⟩
  intro y
  cases p : s.le x y
  · simp
  cases q : d y e
  · have eq := h y ((s.reflect ..).mp p) (by simp [q])
    exact Or.inr ((s.reflect y x).mpr (eq ▸ s.ord.refl _))
  simp

theorem member (x : X) :
    x∈selected s d ↔ frontier s.ord (asProp d) x := by
  simp [selected,s.completeX,characterization]

theorem universal :
    upper s.ord (asProp d) (fun x => x∈selected s d) :=
  (least _ _ _ s.rows s.completeX).mpr (fun x => (member s d x).mpr)

theorem sharp (h : mono s.ord (asProp a)) :
    pass s d a=true ↔ sub (asProp a) (asProp d) := by
  unfold pass
  rw [List.all_eq_true]
  constructor
  · intro k
    apply (noMissing ..).mpr (universal s d) _ h
    intro x t e v
    have z := List.all_eq_true.mp (k x t) e (s.completeE e)
    change a x e=true at v
    simpa [v,asProp] using z
  intro g x _
  apply List.all_eq_true.mpr
  intro y _
  cases e : a x y
  · simp
  exact (Bool.or_eq_true ..).mpr (.inr (g x y e))
end Checkable
