import Threshold
namespace Endo.Example
open Drift Deploy Sensors Change

-- A permutation of a two-letter code. Every version is individually perfect.
def perm (v : Nat) (b : Bool) := if v=0 then b else !b
def flipped (v : Nat) : Relay.Channel Bool :=
  ⟨fun b z => z=perm v b,fun _ => ⟨_,rfl⟩⟩
def raw : Feedback Nat Bool := fun v _ _ => flipped v
def ordinary : Feedback Nat Bool := fun _ _ _ => clear
def byVersion (v : Nat) : Plant Bool Bool :=
  {machine v with info := fun _ _ => flipped v}
def override (v : Nat) : Plant Bool Bool :=
  {machine v with latch := fun _ _ => v=0}
def unplug (v : Nat) : Plant Bool Bool :=
  {machine v with exec := fun _ _ => if v=0 then direct else
    ⟨fun _ y => y=false,fun _ => ⟨_,rfl⟩⟩}
theorem individual (v : Nat) :
    reads (flipped v) (perm v) ∧ Relay.faithful (flipped v) direct (perm v) := by
  have h : reads (flipped v) (perm v) := by
    intro b z a
    change z=perm v b at a
    rw [a];unfold perm;split <;> simp
  exact ⟨h,fun b z a y w => Eq.trans (show y=perm v z from w) (h b z a)⟩

theorem feedbackAlias (T : Nat → Nat) : ¬certified versions machine raw 0 0 T 3 := by
  rw [integrated _ _ _ _ _ _ (by decide : 0<3)
    ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
      fun _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id⟩]
  rintro ⟨f,k,h,_,v,_⟩
  have a := v 0 1 false
  rw [identityRoute h 0,identityRoute h 1] at a
  exact a rfl rfl

-- The other three obstructions hold with NO imposed progress deadlines.
def can (Z : Nat → Plant Bool Bool) :=
  ∃ r u p,winsAll versions Z r 0 0 3 u p
theorem atEvery (Z : Nat → Plant Bool Bool) (w : ∀ r v,down (duty (Z v) r 0 0))
    (h : can Z) : ∃ r,∀ g,∃ m,duty (Z g) r 0 0 g m := by
  obtain ⟨r,h⟩ := h
  obtain ⟨f,q,a⟩ := (serial _ _ _ _ _).mp
    ((synthesis _ _ _ _ _ (by decide : 0<3) (w r)).mp h)
  refine ⟨r,?_⟩
  intro g
  have v := a g
  rw [identityRoute q g] at v
  obtain ⟨k,_,b⟩ := v
  exact ⟨_,b⟩
theorem stopAlias : ¬can byVersion := by
  intro h
  obtain ⟨r,j⟩ := atEvery _ (by intro r v g m n _;simp [duty,byVersion,machine]) h
  obtain ⟨_,_,_,_,x⟩ := j 0
  obtain ⟨_,_,_,_,y⟩ := j 1
  exact Bool.false_ne_true ((x false false rfl _ rfl).symm.trans (y true false rfl _ rfl))
theorem latchLost : ¬can override := by
  intro h
  obtain ⟨r,j⟩ := atEvery _ (by intro r v g m n _;simp [duty,override,machine]) h
  obtain ⟨_,_,k,_⟩ := j 1
  exact Nat.noConfusion (show 1=0 from k)
theorem noEffect : ¬can unplug := by
  intro h
  obtain ⟨r,j⟩ := atEvery _ (by intro r v g m n _;simp [duty,unplug,machine]) h
  obtain ⟨_,_,_,_,k⟩ := j 1
  exact Bool.false_ne_true (k true true rfl false rfl)

-- Supply only one trusted bit distinguishing the two codebooks.
def code (v : Nat) : Relay.Channel (Bool × Bool) :=
  ⟨fun b z => z=(decide (v=0),perm v b),fun _ => ⟨_,rfl⟩⟩
def tagged (v : Nat) : Plant (Bool × Bool) Bool :=
  ⟨fun _ _ => code v,fun _ _ => direct,fun _ _ => True,fun _ _ => True⟩
def label : Feedback Nat (Bool × Bool) := fun v _ _ => code v
def recover (x : Bool × Bool) := if x.1 then x.2 else !x.2
theorem readBack (v) : reads (code v) recover := by
  intro b z e
  change z=(_,perm v b) at e
  rw [e];by_cases h : v=0 <;> simp [recover,perm,h]
theorem repair : certified versions tagged label 0 0 dates 3 := by
  rw [integrated _ _ _ _ _ _ (by decide : 0<3)
    ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
      fun _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id⟩]
  refine ⟨id,id,⟨rfl,fun _ => rfl⟩,?_,(decode _ _ _).mpr ⟨recover,fun i => readBack i⟩,?_⟩
  · exact fun z => ⟨recover z,fun i b l y t =>
      Eq.trans (show y=recover z from t) (readBack i b z l)⟩
  intro g
  exact ⟨(bound _ _).mpr (Nat.le_refl _),by simp only [id,dates];omega,
    trivial,trivial,by simp⟩
end Endo.Example
