import Expiry
import Change
import JointShield
import ScopeTest
import Omission
/- A version is a world state, not an input to the update policy.
   The visible record may encode remembered observations. -/
namespace Cross
open Endo Endo.Robust Endo.Sensors Mutable
variable {V X A Y U E O T Z : Type} (B : Arena V U E)
  (J : Interface V X A Y) (D : Spec) (see : Nat → V → O)
def law (p : O → U) : Law V Unit U := fun g v _ => p (see g v)
def blind := ∃ p,secure B J D (law see p)
def compatible (W : Nat → V → Prop) :=
  ∀ z,∃ a,∀ g v,W g v → see g v=z → ∀ e,W (g+1) (B.apply v a e)

theorem observationIff [Nonempty E] (h : Nested J.plant J.data) :
    blind B J D see ↔ ∃ W : Nat → V → Prop,W 0 B.G.root ∧
      (∀ g v,W g v → ready B J D g v) ∧ compatible B see W := by
  constructor
  · rintro ⟨p,k⟩
    refine ⟨Visit B (law see p),.root,(allEdits _ _ _ _ h).mp k,?_⟩
    intro z
    refine ⟨p z,?_⟩
    rintro g v w rfl e
    exact .next w () e
  rintro ⟨W,a,c,s⟩
  let p := fun z => (s z).choose
  refine ⟨p,(allEdits _ _ _ _ h).mpr ?_⟩
  intro g v t
  exact c _ _ (Mutable.least _ _ (P:=W) a (fun i x l _ => (s _).choose_spec i x l rfl) t)

theorem observedFull [Nonempty E] (h : Nested J.plant J.data) :
    blind B J D (fun i v => (i,v)) ↔ possible B J D := by
  rw [observationIff _ _ _ _ h,synthesis _ _ _ h]
  constructor
  · rintro ⟨W,a,c,s⟩
    exact ⟨W,a,fun i v l => ⟨c _ _ l,_,(s (i,v)).choose_spec _ _ l rfl⟩⟩
  rintro ⟨W,a,c⟩
  refine ⟨W,a,fun i v l => (c _ _ l).1,?_⟩
  rintro ⟨i,v⟩
  by_cases l : W i v
  · obtain ⟨u,b⟩ := (c i v l).2
    refine ⟨u,?_⟩
    rintro x y _ eq
    cases eq;exact b
  obtain ⟨u,_⟩ := (c _ _ a).2
  refine ⟨u,?_⟩
  rintro x y z eq
  cases eq;exact False.elim (l z)

-- A label records an ACTUAL successful amendment, not an assumed
-- implementation trace. The reference is filtered by its entire history.
variable (label : Nat → V → U → E → Z)
def machine : Boundary.Adaptive (Nat × V) O U Z where
  init s := s=(0,B.G.root)
  view s := see s.1 s.2
  step s a z t := ∃ e,z=label s.1 s.2 a e ∧ t=(s.1+1,B.apply s.2 a e)
  valid s := ready B J D s.1 s.2
  version := Prod.fst

theorem visits (p : O → U) (i v) :
    Visit B (law see p) i v ↔ Team.Reach (machine B J D see label).init
      ((machine B J D see label).relation p) (i,v) := by
  constructor
  · intro a
    induction a with
    | root => exact .start rfl
    | @next i x _ q e ih => exact .more ih ⟨_,e,rfl,rfl⟩
  intro h
  have k (s : Nat × V) (a : Team.Reach (machine B J D see label).init
      ((machine B J D see label).relation p) s) : Visit B (law see p) s.1 s.2 := by
    induction a with
    | start b => rw [show _ = (0,B.G.root) from b];exact .root
    | more _ t ih =>
      obtain ⟨_,e,_,rfl⟩ := t
      exact .next ih () e
  exact k _ h

variable (ref : Boundary.LTS T Z)
def conforms := ∃ p,secure B J D (law see p) ∧
    ((machine B J D see label).run p).Cover ref

theorem fixed [Nonempty E] (h : Nested J.plant J.data) (p : O → U) :
    (machine B J D see label).Win ref p ↔ secure B J D (law see p) ∧
      ((machine B J D see label).run p).Cover ref := by
  rw [allEdits _ _ _ _ h]
  constructor
  · rintro ⟨k,z⟩
    exact ⟨fun i v l => (z _ ((visits _ _ _ _ _ p i v).mp l)).1,k⟩
  rintro ⟨a,z⟩
  refine ⟨z,?_⟩
  rintro ⟨i,v⟩ l
  obtain ⟨e⟩ := ‹Nonempty E›
  refine ⟨a _ _ ((visits _ _ _ _ _ p _ _).mpr l),⟨_,_,e,rfl,rfl⟩,?_⟩
  rintro _ ⟨_,_,_,rfl⟩;rfl

theorem residualIff [Nonempty E] (h : Nested J.plant J.data) (b : ref.compactBranch) :
    conforms B J D see label ref ↔ ∃ W,(machine B J D see label).Witness ref W := by
  rw [←Boundary.Adaptive.combined _ _ b]
  unfold conforms
  exact exists_congr (fun p => (fixed _ _ _ _ _ _ h p).symm)
end Cross
