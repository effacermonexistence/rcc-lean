import Footprint
namespace Mutable.Cut
open Endo Endo.Robust Endo.Sensors
variable {I V X A Y U E : Type}
def subset (P R : I → Prop) := ∀ i,P i → R i
def Least (ok : (I → Prop) → Prop) (P : I → Prop) :=
  ok P ∧ ∀ R,ok R → subset P R
def Minimal (ok : (I → Prop) → Prop) (P : I → Prop) :=
  ok P ∧ ∀ R,ok R → subset R P → subset P R

variable (B : Arena V U E) (J : Interface V X A Y) (D : Spec) (C : Cost V U I)
  (Q : Type) [Nonempty E] [Nonempty Q]
def forced (i : I) := ∃ S,fatal B J D C S ∧ ∀ j,S j → j=i
variable (h : Nested J.plant J.data)
include h
theorem mandatory (i : I) :
    (∀ P,protectedBy B J D C Q P → P i) ↔ forced B J D C i := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    apply all (fun j => j≠i) _ rfl
    apply (pathCut B J D C Q h _).mpr
    intro S b
    apply Classical.byContradiction
    intro nohit
    exact no ⟨S,b,fun j w => Classical.byContradiction (fun n => nohit ⟨j,n,w⟩)⟩
  rintro ⟨S,b,x⟩ P k
  obtain ⟨j,a,q⟩ := (pathCut B J D C Q h _).mp k S b
  rw [←x j q];exact a

theorem leastIff :
    (∃ P,Least (protectedBy B J D C Q) P) ↔
    ∀ S,fatal B J D C S → ∃ i,forced B J D C i ∧ S i := by
  constructor
  · rintro ⟨P,k,m⟩ S b
    obtain ⟨i,l,e⟩ := (pathCut B J D C Q h _).mp k S b
    exact ⟨i,(mandatory _ _ _ _ Q h _).mp (fun R r => m R r i l),e⟩
  intro w
  exact ⟨_,(pathCut B J D C Q h _).mpr w,
    fun P k i u => (mandatory _ _ _ _ Q h i).mpr u P k⟩

theorem privateWitness (P : I → Prop) :
    Minimal (protectedBy B J D C Q) P ↔
    protectedBy B J D C Q P ∧
    ∀ i,P i → ∃ S,fatal B J D C S ∧ ∀ j,P j → S j → j=i := by
  constructor
  · rintro ⟨z,u⟩
    refine ⟨z,?_⟩
    intro i b
    apply Classical.byContradiction
    intro no
    let R := fun j => P j ∧ j≠i
    have k : protectedBy B J D C Q R := by
      apply (pathCut B J D C Q h _).mpr
      intro S l
      apply Classical.byContradiction
      intro w
      exact no ⟨S,l,fun j r s =>
        Classical.byContradiction (fun n => w ⟨j,⟨r,n⟩,s⟩)⟩
    exact (u R k (fun _ l => l.1) i b).2 rfl
  rintro ⟨z,u⟩
  refine ⟨z,?_⟩
  intro R ok sub i b
  obtain ⟨S,w,y⟩ := u _ b
  obtain ⟨j,r,s⟩ := (pathCut B J D C Q h _).mp ok S w
  rw [←y j (sub j r) s];exact r
end Mutable.Cut
