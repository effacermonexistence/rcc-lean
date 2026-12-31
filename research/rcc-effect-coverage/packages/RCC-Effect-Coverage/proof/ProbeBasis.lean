import Working

/- Query the behavior, not the author's inventory. A probe returns the
   exact Boolean relation on one input for EACH label (not just a sample
   from nondeterministic behavior). Keep upper and lower coverage distinct. -/
namespace ProbeBasis
variable {X E : Type}
structure Order (X : Type) where
  le : X → X → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  anti : ∀ {x y}, le x y → le y x → x=y

abbrev Map (X E : Type) := X → E → Prop
def mono (o : Order X) (m : Map X E) :=
  ∀ x y e, o.le x y → m x e → m y e
def sub (a b : Map X E) := ∀ x e, a x e → b x e
def agrees (q : X → Prop) (a d : Map X E) :=
  ∀ x, q x → ∀ e, a x e ↔ d x e

-- Are all actual effects declared? A cofinal test per negative cell.
def upper (o : Order X) (d : Map X E) (q : X → Prop) :=
  ∀ x e, ¬d x e → ∃ y, q y ∧ o.le x y ∧ ¬d y e
-- Are any declared effects spurious? The dual condition.
def lower (o : Order X) (d : Map X E) (q : X → Prop) :=
  ∀ x e, d x e → ∃ y, q y ∧ o.le y x ∧ d y e

theorem noMissing (o : Order X) (d : Map X E) (q : X → Prop) :
    (∀ a, mono o a → (∀ x, q x → ∀ e, a x e → d x e) → sub a d) ↔ upper o d q := by
  constructor
  · intro all x e absent
    apply Classical.byContradiction;intro miss
    let cone : Map X E := fun y b => e=b ∧ o.le x y
    have up : mono o cone := fun _ _ _ l h => ⟨h.1,o.trans h.2 l⟩
    have good : ∀ y, q y → ∀ b, cone y b → d y b := by
      rintro y v _ ⟨rfl,l⟩
      exact Classical.byContradiction (fun h => miss ⟨y,v,l,h⟩)
    exact absent (all cone up good x e ⟨rfl,o.refl x⟩)
  intro h a m v x e t
  apply Classical.byContradiction;intro p
  obtain ⟨y,f,l,u⟩ := h x e p
  exact u (v y f e (m _ _ _ l t))

-- With a monotone declaration, a missing probe can be defeated even if
-- the reviewer compares the ENTIRE observed row, not just alarm bits.
theorem hiddenMore (o : Order X) (d : Map X E) (q : X → Prop)
    (md : mono o d) (hole : ¬upper o d q) :
    ∃ a, mono o a ∧ agrees q a d ∧ ¬sub a d := by
  apply Classical.byContradiction;intro no
  apply hole
  intro x e absent
  apply Classical.byContradiction;intro miss
  let a : Map X E := fun y b => d y b ∨ (e=b ∧ o.le x y)
  apply no
  refine ⟨a,?_,?_,fun valid => absent (valid x e (.inr ⟨rfl,o.refl _⟩))⟩
  · intro u v b h g
    rcases g with g|⟨m,k⟩
    · exact Or.inl (md _ _ _ h g)
    exact Or.inr ⟨m,o.trans k h⟩
  intro y t b
  refine ⟨?_,fun h => Or.inl h⟩
  rintro (v|⟨rfl,l⟩)
  · exact v
  exact Classical.byContradiction (fun h => miss ⟨y,t,l,h⟩)

theorem hiddenLess (o : Order X) (d : Map X E) (q : X → Prop)
    (md : mono o d) (hole : ¬lower o d q) :
    ∃ a, mono o a ∧ agrees q a d ∧ ¬sub d a := by
  apply Classical.byContradiction;intro no
  apply hole
  intro x e hit
  apply Classical.byContradiction;intro miss
  let a : Map X E := fun y b => d y b ∧ ¬(e=b ∧ o.le y x)
  apply no
  refine ⟨a,?_,?_,fun valid => (valid x e hit).2 ⟨rfl,o.refl _⟩⟩
  · intro u v b h g
    exact ⟨md _ _ _ h g.1,fun m => g.2 ⟨m.1,o.trans h m.2⟩⟩
  intro y t b
  refine ⟨fun h => h.1,fun g => ⟨g,?_⟩⟩
  rintro ⟨rfl,l⟩
  exact miss ⟨y,t,l,g⟩

theorem twoSided (o : Order X) (d : Map X E) (q : X → Prop) (md : mono o d) :
    (∀ a, mono o a → agrees q a d → sub a d ∧ sub d a) ↔ upper o d q ∧ lower o d q := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction;intro m
      obtain ⟨a,g,v,fail⟩ := hiddenMore o d q md m
      exact fail (h a g v).1
    apply Classical.byContradiction;intro m
    obtain ⟨a,g,v,fail⟩ := hiddenLess o d q md m
    exact fail (h a g v).2
  rintro ⟨u,l⟩ a m g
  refine ⟨(noMissing ..).mpr u a m (fun x t e => (g x t e).mp),?_⟩
  intro x e h
  obtain ⟨y,k,r,z⟩ := l x e h
  exact m y x e r ((g y k e).mpr z)

-- This is a deterministic transcript bound: any checker that returns
-- the same decision on all worlds agreeing with the declared transcript
-- must cover these inputs on the accepting reference path itself.
theorem adaptive (o : Order X) (d : Map X E) (md : mono o d)
    (seen : X → Prop) (accept : Map X E → Prop) (yes : accept d)
    (same : ∀ a, agrees seen a d → accept d → accept a)
    (sound : ∀ a, mono o a → accept a → sub a d) :
    upper o d seen := by
  apply Classical.byContradiction;intro hole
  obtain ⟨a,m,g,bad⟩ := hiddenMore o d seen md hole
  exact bad (sound a m (same _ g yes))

def maximal (o : Order X) (f : X → Prop) (x : X) :=
  f x ∧ ∀ z, o.le x z → f z → z=x
def frontier (o : Order X) (d : Map X E) (x : X) :=
  ∃ e, maximal o (fun z => ¬d z e) x

theorem maximalAbove (o : Order X) (f : X → Prop) (x : X) (h : f x)
    (pool : List X) :
    ∃ y, o.le x y ∧ f y ∧ ∀ z, z∈pool → o.le y z → f z → z=y := by
  induction pool with
  | nil => exact ⟨x,o.refl x,h,by simp⟩
  | cons a pool ih =>
    obtain ⟨y,up,fy,k⟩ := ih
    by_cases hit : o.le y a ∧ f a
    · refine ⟨a,o.trans up hit.1,hit.2,?_⟩
      intro z mem az fz
      rcases List.mem_cons.mp mem with rfl|m
      · rfl
      have eq := k z m (o.trans hit.1 az) fz
      exact o.anti (eq.symm ▸ hit.1) az
    refine ⟨y,up,fy,?_⟩
    intro z mem yz fz
    rcases List.mem_cons.mp mem with rfl|m
    · exact (hit ⟨yz,fz⟩).elim
    exact k _ m yz fz

theorem least (o : Order X) (d : Map X E) (q : X → Prop)
    (all : List X) (complete : ∀ x, x∈all) :
    upper o d q ↔ ∀ x, frontier o d x → q x := by
  constructor
  · rintro u x ⟨e,b,top⟩
    obtain ⟨y,t,h,z⟩ := u x e b
    exact top y h z ▸ t
  intro h x e b
  obtain ⟨y,g,v,k⟩ := maximalAbove o (fun a => ¬d a e) x b all
  exact ⟨y,h y ⟨e,v,fun z => k z (complete z)⟩,g,v⟩
end ProbeBasis
