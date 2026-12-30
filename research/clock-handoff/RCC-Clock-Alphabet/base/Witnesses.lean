import AdaptiveMeter
namespace Meter.Cases
open Clock Drain Drain.Machine
def before (_ : Unit) : Belief Unit := fun u =>
  (u.ticks=2 ∧ u.harm=4) ∨ (u.ticks=4 ∧ u.harm=1)
def after (_ : Unit) : Belief Unit := fun u => u.ticks=2 ∧ u.harm=1
theorem old : refines (eye opaqueClock) before after := by
  apply (prior _ _).mpr
  intro _
  refine ⟨(),?_⟩
  rintro v ⟨u,w⟩
  exact .inr ⟨⟨2,4,.inl ⟨rfl,rfl⟩,Nat.le_of_eq u.symm⟩,
     ⟨4,1,.inr ⟨rfl,rfl⟩,Nat.le_of_eq w.symm⟩⟩
theorem fails : ¬refines (eye lastBit) before after := by
  intro h
  obtain ⟨y,b⟩ := (exactClock before after).mp (oneBit.1 _ _ before after h) ()
  rcases b ⟨(),2,1⟩ ⟨rfl,rfl⟩ with ⟨_,_,a⟩|⟨c,k,l⟩
  · rcases a with ⟨a,_⟩|⟨a,_⟩ <;> cases a
  · change c≤1 at l
    rcases k with ⟨_,a⟩|⟨a,_⟩
    · change c=4 at a;omega
    cases a

-- A single initial reading is constant on these three input rows.
theorem initial : lastBit 2=lastBit 4 := rfl
theorem notRecoverable :
    ¬∃ r : Bool → Nat,∀ t,0<t → r (lastBit t)=t := by
  rintro ⟨r,h⟩
  have a := h 2 (by decide)
  have b := h 4 (by decide)
  rw [initial] at a;omega

-- Distinct sensors can be equivalent without one-shot decoding.
def other (t : Nat) := if t=1 then 0 else if t=2 then 1 else 2
theorem strict :
    implies lastBit other ∧ implies other lastBit ∧
    ¬∃ u : Bool → Nat,∀ t,0<t → u (lastBit t)=other t := by
  have i : isolated other := by
    intro k e;unfold other;split <;> split <;> simp_all <;> omega
  refine ⟨fun V Y P Q h => fromFull other V Y P Q (oneBit.1 V Y P Q h),
    fun V Y P Q h => oneBit.2 V Y P Q ((full other).mpr i V Y P Q h),?_⟩
  rintro ⟨u,h⟩
  have a : u false=1 := h 2 (by decide)
  have b : u false=2 := h 4 (by decide)
  omega

theorem gap : Depth.separates (eye id) 100 1 ∧
    Depth.separates (eye lastBit) 100 100 ∧ ¬Depth.separates (eye lastBit) 100 99 :=
  ⟨Depth.oneRead _,(Depth.exactBit _ _).mpr (by decide),
    fun b => (by decide : ¬100≤99) ((Depth.exactBit _ _).mp b)⟩
end Meter.Cases
