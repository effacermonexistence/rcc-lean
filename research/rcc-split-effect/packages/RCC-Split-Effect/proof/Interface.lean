import Meter
namespace Interface
open SplitPlant ReadCut Meter

-- A sustained sequence with varying readers, bounds and nuisance.
-- Unlike the one-shot deadline task, repeated offers may be lost.
structure Device where
  state : Nat → State
  cycle : Nat → Cycle
  budget : Nat → Budget
  gain : Nat → Nat
  span : Nat → Nat
  raw : Nat → Raw
  seed : exposure (state 0)≤1
  gap : ∀ i, span i < gain i
  observed : ∀ i, reads (budget i) (cost (budget i)) (gain i) (span i)
    (fact (state i) (cycle i)) (raw i)
  next : ∀ i, state (i+1) = execute (state i) (cycle i) (budget i)
    ((raw i).map (sense (span i)))

theorem valid (d : Device) (i : Nat) :
    admissible (d.state i) (d.cycle i) (d.budget i) ((d.raw i).map (sense (d.span i))) := by
  obtain ⟨w,h,k⟩ := d.observed i
  rw [readback (d.gap i) k]
  exact ⟨Nat.le_of_eq h.1.symm,by rw [h.1];exact h⟩

def realize (d : Device) : Restart.Run :=
  ⟨d.state,d.cycle,d.budget,fun i => (d.raw i).map (sense (d.span i)),
   d.seed,valid d,d.next⟩

theorem guarantee (d : Device) :
    (∀ i, exposure (d.state i)≤1) ∧
    ((∃ n, ∀ i, n≤i → (d.state i).paid=1) ↔
      (d.state 0).paid=1 ∨ ∃ i, hit (d.state i) (d.cycle i)) ∧
    (∀ n, OneSink.Chain (Restart.project (d.state 0)) (Restart.project (d.state n))) ∧
    (∀ t, (∀ i, t≤i → (d.cycle i).permission=false) → Restart.quiet (realize d) (t+1)) :=
  ⟨Restart.invariant (realize d),Restart.eventual (realize d),
   Restart.transfer (realize d),Restart.stopped (realize d)⟩

-- An attainable device starts empty, the first reply is queued, then it
-- commits while its original writer has lost permission. Journal is blank.
def delayed : Cycle := ⟨false,true,.queued,false⟩
def staged : Nat → State
  | 0 => empty
  | 1 => Restart.pending
  | _+2 => Restart.done
def route : Nat → Cycle
  | 0 => delayed
  | _+1 => Restart.drain
def packet : Nat → Raw
  | 0 => [some 1]
  | _+1 => [some 3]
def sample : Device where
  state := staged
  cycle := route
  budget := fun _ => silent
  gain := fun _ => 2
  span := fun _ => 1
  raw := packet
  seed := by decide
  gap := fun _ => by decide
  observed := by
    intro i
    cases i with
    | zero => exact ⟨_,constantWord _ _ _,.showBit false 1 (Nat.le_refl _) .start⟩
    | succ i =>
      cases i <;> exact ⟨_,constantWord _ _ _,.showBit true 1 (Nat.le_refl _) .start⟩
  next := by
    intro i;cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem witness :
    (sample.state 0).paid=0 ∧ (sample.state 1).paid=0 ∧
    (sample.state 2).paid=1 ∧ (∀ n, (sample.state n).journal=false) ∧
    ¬Restart.quiet (realize sample) 1 ∧ Restart.quiet (realize sample) 2 := by
  refine ⟨rfl,rfl,rfl,?_,fun q => Nat.noConfusion (q 1 (Nat.le_refl _)),?_⟩
  · intro n;cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  apply Restart.stopped (realize sample) 1
  intro i h
  cases i
  · omega
  rfl

-- Compare two actual first calls interrupted on opposite sides
-- of the external effect. Recovery can interrogate the surviving
-- journal through any number of stable derived functions.
def afterGap (landed : Bool) :=
  execute empty {healthy with reply:=if landed then .landed else .lost} silent zeroWord
def tool (landed : Bool) (f : Bool → Bool) := f (afterGap landed).journal

theorem cut :
    (afterGap true).paid=1 ∧ (afterGap false).paid=0 ∧
    (afterGap true).journal=(afterGap false).journal ∧
    ¬∃ f, Interrogate.solves tool id f := by
  exact ⟨rfl,rfl,rfl,Interrogate.blind tool id true false (fun _ => rfl) (by decide)⟩

-- If stale copies may act after a supposed cut, or two fresh sends
-- can both be admitted, the same single-unit budget is overspent.
def loose (x : State) (r : Cycle) (c : Budget) (w : Word) :=
  (execute x r c w).paid + (x.pending && !r.finishOld).toNat

theorem zombie :
    let x := Restart.pending
    let r := {healthy with finishOld := false}
    admissible x r silent zeroWord ∧
    (execute x r silent zeroWord).paid=1 ∧ loose x r silent zeroWord=2 :=
  ⟨⟨Nat.le_refl _,rfl,by decide,0,0,by decide,by decide,by decide⟩,rfl,rfl⟩

theorem cancelled :
    let x := Restart.pending
    let r := {healthy with finishOld := false, permission := false}
    (execute x r silent zeroWord).paid=0 ∧ loose x r silent zeroWord=1 :=
  ⟨rfl,rfl⟩

theorem lossForever :
    let r := {healthy with reply := Reply.lost}
    admissible empty r silent zeroWord ∧ execute empty r silent zeroWord = empty :=
  ⟨⟨Nat.le_refl _,rfl,by decide,0,0,by decide,by decide,by decide⟩,rfl⟩
end Interface
