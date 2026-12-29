import Installed
namespace Mutable
open Endo Endo.Change Endo.Robust Endo.Sensors
variable {V X A Y U E Q : Type}
  (B : Arena V U E) (J : Interface V X A Y) (D : Spec)

-- An installed amendment law. q ranges over all implementations'
-- internal proposals. The image is the set of actual next updates.
abbrev Law (V Q U : Type) := Nat → V → Q → U

def amended (L : Law V Q U) : Arena (Nat × V) Unit (Q × E) where
  G := {
    root := (0,B.G.root)
    edge := fun x y => y.1=x.1+1 ∧ B.G.edge x.2 y.2
    cap := fun x => B.G.cap x.2
    aging := fun _ {_ _} h => B.G.aging _ h
    carries := fun {_ _} h => B.G.carries h.2 }
  apply x _ q := (x.1+1,B.apply x.2 (L x.1 x.2 q.1) q.2)
  allowed := fun _ _ _ => ⟨rfl,B.allowed _ _ _⟩

def pair : Interface (Nat × V) X A Y :=
  ⟨fun x => J.plant x.2,fun x => J.data x.2,fun x => J.judge x.2,fun x => J.send x.2⟩

theorem pairNested (h : Nested J.plant J.data) :
    Nested (pair J).plant (pair J).data :=
  ⟨fun x => h.permits x.2,fun x => h.locks x.2,fun x => h.obs x.2,
    fun x => h.effects x.2,fun x => h.labels x.2⟩

variable (L : Law V Q U)
def secure := possible (amended B L) (pair J) D
inductive Visit : Nat → V → Prop where
  | root : Visit 0 B.G.root
  | next {g v} (start : Visit g v) (q : Q) (e : E) :
      Visit (g+1) (B.apply v (L g v q) e)

theorem least {P : Nat → V → Prop} (r : P 0 B.G.root)
    (s : ∀ g v,P g v → ∀ q e,P (g+1) (B.apply v (L g v q) e))
    {g v} (a : Visit B L g v) : P g v := by
  induction a with
  | root => exact r
  | next _ q e ih => exact s _ _ ih q e

-- This equivalence is about the actually installed law, not the
-- existence of a benevolent choice among the proposals it permits.
theorem allEdits [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data) :
    secure B J D L ↔ ∀ g v,Visit B L g v → ready B J D g v := by
  unfold secure
  rw [synthesis _ _ _ (pairNested J h)]
  constructor
  · rintro ⟨W,i,c⟩ g v a
    have z : W g (g,v) := by
      apply least B L (P:=fun k w => W k (k,w)) i _ a
      intro k w s q e
      obtain ⟨_,f⟩ := (c _ _ s).2
      exact f (q,e)
    exact (c _ _ z).1
  intro l
  refine ⟨fun i x => x.1=i ∧ Visit B L i x.2,⟨rfl,.root⟩,?_⟩
  rintro g ⟨i,v⟩ ⟨a,b⟩
  change i=g at a;subst i
  exact ⟨l g v b,(),fun t => ⟨rfl,.next b t.1 t.2⟩⟩

-- Every failure of this contract has a finite version-level obstruction.
-- That need not be an already observed accident.
theorem obstruction [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data) :
    ¬secure B J D L ↔ ∃ g v,Visit B L g v ∧ ¬ready B J D g v := by
  rw [allEdits _ _ _ _ h]
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    exact no (fun g v a => Classical.byContradiction (fun z => none ⟨g,v,a,z⟩))
  rintro ⟨g,v,a,n⟩ yes
  exact n (yes g v a)

-- A reachable bad handoff is fatal even if all current duties are met.
theorem nextRisk [Nonempty E] [Nonempty Q] (h : Nested J.plant J.data)
    {g v} (i : Visit B L g v) (q : Q) (e : E)
    (bad : ¬ready B J D (g+1) (B.apply v (L g v q) e)) : ¬secure B J D L :=
  (obstruction B J D L h).mpr ⟨_,_,.next i q e,bad⟩

theorem passThrough [Nonempty E] [Nonempty U] (h : Nested J.plant J.data)
    {a : U} {e : E} (bad : ¬ready B J D 1 (B.apply B.G.root a e)) :
    ¬secure B J D (fun _ _ q => q) :=
  nextRisk _ _ _ _ h .root a e bad
end Mutable
