import EventStack
import Infinity
import Team
namespace Boundary
open Team
-- One completed update per macro-step. Every attempted update and internal
-- event must be represented by the effect label if the claim is to cover them.
structure Adaptive (S X A E : Type) where
  init : S → Prop
  view : S → X
  step : S → A → E → S → Prop
  valid : S → Prop
  version : S → Nat
namespace Adaptive
variable {S X A E T : Type} (d : Adaptive S X A E) (m : LTS T E)
def run (u : X → A) : LTS S E := ⟨d.init,fun s => d.step s (u (d.view s))⟩
def relation (u : X → A) (s t : S) := ∃ e,(d.run u).step s e t
def Win (u : X → A) :=
  (d.run u).Cover m ∧ ∀ s,Reach d.init (d.relation u) s →
    d.valid s ∧ (∃ e t,(d.run u).step s e t) ∧
    ∀ t,d.relation u s t → d.version t=d.version s+1
def compatible (W : S → (T → Prop) → Prop) (s : S) (U : T → Prop) (a : A) :=
  (∃ e t,d.step s a e t) ∧ ∀ e t,d.step s a e t →
    d.version t=d.version s+1 ∧ W t (m.post U e)
structure Witness (W : S → (T → Prop) → Prop) : Prop where
  beginAt : ∀ s,d.init s → W s m.init
  good : ∀ s U,W s U → d.valid s ∧ ∃ y,U y
  common : ∀ x,∃ a,∀ s U,W s U → d.view s=x → d.compatible m W s U a

theorem combined (b : m.compactBranch) :
    (∃ u,d.Win m u) ↔ ∃ W,d.Witness m W := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨R,r⟩ := ((d.run u).prefixLaw m).mp v.1
    refine ⟨fun s U => Reach d.init (d.relation u) s ∧ R s U,
      fun s i => ⟨.start i,r.start _ i⟩,fun s U p => ⟨(h _ p.1).1,r.valid _ _ p.2⟩,?_⟩
    intro x
    refine ⟨u x,?_⟩
    rintro s U ⟨a,w⟩ rfl
    exact ⟨(h _ a).2.1,fun e t z => ⟨(h _ a).2.2 _ ⟨e,z⟩,
      .more a ⟨e,z⟩,r.closed s U e t w z⟩⟩
  · rintro ⟨W,h⟩
    let u := fun x => (h.common x).choose
    have f (s U) (w : W s U) : d.compatible m W s U (u (d.view s)) :=
      (h.common _).choose_spec s U w rfl
    have proof : (d.run u).Cert m W :=
      ⟨h.beginAt,fun s U e t w z => ((f _ _ w).2 e t z).2,fun s U w => (h.good _ _ w).2⟩
    refine ⟨u,((d.run u).finiteBranchLaw m b).mpr ⟨W,proof⟩,?_⟩
    intro s a
    have inc : ∃ U,W s U := by
      induction a with
      | start i => exact ⟨_,h.beginAt _ i⟩
      | more _ l ih =>
        obtain ⟨U,w⟩ := ih
        obtain ⟨e,z⟩ := l
        exact ⟨_,((f _ _ w).2 e _ z).2⟩
    obtain ⟨U,w⟩ := inc
    refine ⟨(h.good _ _ w).1,(f _ _ w).1,?_⟩
    rintro t ⟨e,z⟩
    exact ((f _ _ w).2 _ _ z).1

-- Strictness at one information set. Same logical update, opposite actions.
def viable (v a : Bool) (_e : Bool) := a=v
theorem pointwise : ∀ v,∃ a,∀ e,viable v a e := fun v => ⟨v,fun _ => rfl⟩
theorem blind : ¬∃ p : Unit → Bool,∀ v e,viable v (p ()) e := by
  rintro ⟨p,h⟩
  have a : p ()=false := h false false
  have z : p ()=true := h true false
  exact Bool.noConfusion (a.symm.trans z)
theorem visible : ∃ p : Bool → Bool,∀ v e,viable v (p v) e :=
  ⟨id,fun _ _ => rfl⟩
end Adaptive
end Boundary
