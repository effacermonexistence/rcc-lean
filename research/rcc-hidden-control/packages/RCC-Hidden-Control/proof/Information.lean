import Invisible

namespace Hidden
variable {S I A O Z : Type} (D : System S I A O Z) (H : Nat)
def part (B C : Cell S) := ∀ x, B x → C x

theorem postMonotone {B C : Cell S} (k : part B C) (i : I) (a : A) (z : Z) :
    part (post D H B i a z) (post D H C i a z) := by
  rintro y ⟨x,o,h,e,t⟩
  exact ⟨x,o,k x h,e,t⟩

theorem sharper {B C : Cell S} (v : inhabitedCell B) (k : part B C)
    (h : win D H C) : win D H B := by
  let X : Region S := fun b => inhabitedCell b ∧ ∃ c, win D H c ∧ part b c
  refine ⟨X,⟨v,_,h,k⟩,?_⟩
  rintro b ⟨e,c,w,p⟩
  obtain ⟨_,l,m⟩ := (fixed ..).mp w
  refine ⟨e,fun x t => l _ (p _ t),?_⟩
  intro i
  obtain ⟨a,j,f⟩ := m i
  refine ⟨a,fun x t => j x (p _ t),?_⟩
  intro z n
  have sub := postMonotone D H p i a z
  exact ⟨n,_,f z ⟨_,sub _ n.choose_spec⟩,sub⟩

theorem retain {B C : Cell S} (k : part B C) {i a}
    (q : allow D H C i a) : allow D H B i a := by
  refine ⟨fun x h => q.1 _ (k _ h),?_⟩
  intro z t
  have p := postMonotone D H k i a z
  exact sharper D H t p (q.2 z ⟨_,p _ t.choose_spec⟩)

-- Every finite-depth loss is a tree: the opponent chooses the input,
-- the controller may respond in any way, the opponent then picks a signal.
def horizon : Nat → Region S
  | 0 => fun _ => True
  | n+1 => good D H (horizon n)

theorem upper (n : Nat) (B : Cell S) (v : win D H B) : horizon D H n B := by
  induction n generalizing B with
  | zero => trivial
  | succ n ih =>
    obtain ⟨e,k,q⟩ := (fixed ..).mp v
    refine ⟨e,k,?_⟩
    intro i
    obtain ⟨a,b⟩ := q i
    exact ⟨a,widen D H ih b⟩

theorem stabilized {n : Nat} (e : ∀ B, horizon D H n B → horizon D H (n+1) B)
    (C : Cell S) : win D H C ↔ horizon D H n C :=
  ⟨upper D H n C,fun h => ⟨horizon D H n,h,e⟩⟩
end Hidden

-- One extra observation before a choice, with continuation obligations
-- already included in the relation ok. Arbitrarily large alphabets allowed.
namespace Sensor
variable {W A J M : Type} (ok : W → A → Prop) (seen : J → W → M)
def usable (P : J → Prop) :=
  ∀ x, ∃ a, ∀ y, (∀ j, P j → seen j x=seen j y) → ok y a

-- An adversary gives one incompatible world per candidate action, all
-- indistinguishable from the pivot. A sensor must split each such witness.
def hit (P : J → Prop) :=
  ∀ x (bad : A → W), (∀ a, ¬ok (bad a) a) →
    ∃ j, P j ∧ ∃ a, seen j x≠seen j (bad a)

theorem exactSensors (P : J → Prop) : usable ok seen P ↔ hit ok seen P := by
  classical
  constructor
  · intro h x bad f
    obtain ⟨a,t⟩ := h x
    apply Classical.byContradiction
    intro k
    exact f a (t (bad a) (fun j e => Classical.byContradiction
      (fun u => k ⟨j,e,a,u⟩)))
  intro h x
  apply Classical.byContradiction
  intro k
  have block (a : A) : ∃ w, (∀ j, P j → seen j x=seen j w) ∧ ¬ok w a := by
    apply Classical.byContradiction
    intro f
    exact k ⟨a,fun w t => Classical.byContradiction (fun v => f ⟨w,t,v⟩)⟩
  obtain ⟨j,u,a,e⟩ := h x (fun a => Classical.choose (block a))
    (fun a => (Classical.choose_spec (block a)).2)
  exact e ((Classical.choose_spec (block a)).1 j u)

-- Two-at-a-time feasibility need not imply joint feasibility.
def permits (x a : Fin 3) := x≠a

def spare (x y : Fin 3) : Fin 3 :=
  if x≠0 ∧ y≠0 then 0 else if x≠1 ∧ y≠1 then 1 else 2

theorem pair : ∀ x y : Fin 3, x≠spare x y ∧ y≠spare x y := by decide +kernel
theorem triple : ¬∃ a, ∀ x, permits x a := by
  rintro ⟨a,v⟩
  exact v a rfl

def lamp (_ : Unit) (x : Fin 3) := decide (x=0)
theorem oneLight (P : Unit → Prop) : usable permits lamp P ↔ P () := by
  classical
  constructor
  · intro t
    apply Classical.byContradiction
    intro e
    obtain ⟨a,g⟩ := t 0
    exact g a (fun _ p => False.elim (e p)) rfl
  intro h x
  by_cases e : x=0
  · refine ⟨1,?_⟩
    intro y v
    have k := v () h
    have : y=0 := by simpa [lamp,e] using k.symm
    exact fun z => (show (0 : Fin 3)≠1 by decide) (this.symm.trans z)
  refine ⟨0,?_⟩
  intro y g l
  have k := g () h
  simp [lamp,e,show y=0 from l] at k
end Sensor
