import UnifiedRates
import Bridge

namespace Rates
open JointRate DriftBits Five

-- Positive actuator speed mu. v messages are available at the start
-- of each emergency round, before any of its mu physical service slots.
def stream (v mu i : Nat) := (i / mu + 1) * v
def earlier (a b v mu D : Nat) :=
  if v=0 then D*mu else min (D*mu) (((a+b+1)/v)*mu)
def laterSlots (a b v mu D : Nat) := D*mu-earlier a b v mu D
def bound (a b v mu D H : Nat) :=
  capacity (earlier a b v mu D) (laterSlots a b v mu D) H

theorem beforeIff {v mu : Nat} (hv : 0<v) (hm : 0<mu) (i k : Nat) :
    stream v mu i ≤ k ↔ i < (k/v)*mu := by
  rw [stream,←Nat.le_div_iff_mul_le hv]
  exact Nat.div_lt_iff_lt_mul hm

theorem clockSplit (a b v mu D : Nat) (hm : 0<mu) :
    Split a b (earlier a b v mu D) (laterSlots a b v mu D) (stream v mu) := by
  by_cases e : v=0
  · subst v;simp [Split,earlier,laterSlots,stream,need]
  have k (i) := beforeIff (Nat.pos_of_ne_zero e) hm i (a+b+1)
  have is : earlier a b v mu D=min (D*mu) (((a+b+1)/v)*mu) := if_neg e
  unfold Split need laterSlots
  rw [is]
  constructor
  · intro i p
    have := (k i).mpr (by omega)
    omega
  intro j p
  have := k (min (D*mu) (((a+b+1)/v)*mu)+j)
  omega

theorem taxLaw (a b v mu D H : Nat) :
    bound a b v mu D H + ((earlier a b v mu D-H)+1)/2 = D*mu := by
  rw [bound,tax,laterSlots]
  have k : earlier a b v mu D ≤ D*mu := by unfold earlier;split <;> omega
  omega

-- Every pre-repair prefix is a potential interruption. The issued unit
-- costs alpha and the remaining workload f is exogenous.
def running (a b v mu D H alpha q f r : Nat) :=
  ∀ t,service a b (earlier a b v mu D) (laterSlots a b v mu D) H
    (peak (steady (alpha*q+f)) (steady r) t) (stream v mu)

theorem constantIff (a b v mu D H alpha q f r : Nat) (hm : 0<mu) :
    running a b v mu D H alpha q f r ↔
      alpha*q+f ≤ min r (bound a b v mu D H) := by
  have cap (m : Nat) : limit 0 0 m 0 (steady 0 0) = m := by simp [limit,steady]
  let M := bound a b v mu D H
  have baseq := flat 0 0 M 0 (alpha*q+f) r 0
  rw [peak_iff,show limit 0 0 M 0 0=M from cap _] at baseq
  simp only [show ∀ t, limit 0 0 M 0 (steady 0 t)=M from fun _ => cap M] at baseq
  rw [Nat.min_comm r]
  unfold running
  simp only [exactCapacity (clockSplit _ _ _ _ _ hm)]
  exact baseq

theorem steadyMax (a b v mu D H alpha q f r : Nat) (hm : 0<mu) (ha : 0<alpha) :
    running a b v mu D H alpha q f r ↔
      f≤min r (bound a b v mu D H) ∧
      q≤(min r (bound a b v mu D H)-f)/alpha := by
  rw [constantIff _ _ _ _ _ _ _ _ _ _ hm,Nat.le_div_iff_mul_le ha,Nat.mul_comm q]
  omega

-- A selected intervention changes read rate, reconfiguration budget and
-- the urgency of the remaining cleanup. Use the earlier guard at EVERY phase.
structure Mode where
  prep : JointBridge.Prep
  drift0 : Nat
  drift1 : Nat
  reads : Nat
  speed : Nat
  added : Nat
  positive : 0<speed

def protectedBy (m : Mode) (f H D B : Nat) :=
  JointBridge.guard f H D m.prep ∧
  let d := D-m.prep.elapsed m.prep.phases
  service m.drift0 m.drift1 (earlier m.drift0 m.drift1 m.reads m.speed d)
     (laterSlots m.drift0 m.drift1 m.reads m.speed d)
     (H-m.prep.harm m.prep.phases) (B+m.added) (stream m.reads m.speed)
def room (m : Mode) (H D : Nat) :=
   bound m.drift0 m.drift1 m.reads m.speed (D-m.prep.elapsed m.prep.phases)
     (H-m.prep.harm m.prep.phases)

theorem repairIff (m : Mode) (f H D B : Nat) :
    protectedBy m f H D B ↔
      JointBridge.guard f H D m.prep ∧ B+m.added≤room m H D := by
  unfold protectedBy
  simp only [exactCapacity (clockSplit _ _ _ _ _ m.positive)]
  rfl

-- Strict benefit = eligibility after preparation and not before.
theorem rescue (x y : Mode) (f H D B : Nat)
    (oldOK : JointBridge.guard f H D x.prep) :
    (protectedBy y f H D B ∧ ¬protectedBy x f H D B) ↔
    JointBridge.guard f H D y.prep ∧ B+y.added≤room y H D ∧ room x H D<B+x.added := by
  rw [repairIff,repairIff];simp [oldOK,and_assoc]

-- Finite wall-clock examples: the working reserve is checked between stages.
def raw : Mode where
  prep := {JointBridge.trial 2 2 with phases := 0}
  drift0 := 0
  drift1 := 0
  reads := 0
  speed := 1
  added := 0
  positive := by decide
def fix (v time : Nat) : Mode :=
  {raw with prep := JointBridge.trial v time, reads:=2}

theorem demo :
    ¬protectedBy raw 1 0 6 4 ∧
    protectedBy (fix 2 2) 1 0 6 4 ∧
    ¬protectedBy (fix 1 2) 1 0 6 4 ∧
    ¬protectedBy (fix 2 3) 1 0 6 4 := by
  have fault : ¬JointBridge.guard 1 0 6 (fix 1 2).prep := fun g =>
    (by decide : ¬(2≤1)) (g 1 (by decide)).1
  have ok : JointBridge.guard 1 0 6 (fix 2 2).prep := by
    intro i h
    change i≤2 at h
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with rfl|rfl|rfl <;> decide
  simp only [repairIff]
  exact ⟨fun z => (by decide : ¬4+raw.added≤room raw 0 6) z.2,⟨ok,by decide⟩,
         fun z => fault z.1, fun z => (by decide : ¬4+(fix 2 3).added≤room (fix 2 3) 0 6) z.2⟩
end Rates
