import Interrogate
namespace SplitPlant
open ReadCut SampleClock

-- One logical key. "paid" is real history, not a client variable.
-- At most one physical action per dispatch; no delayed zombie can
-- reappear after a round drains or terminally cancels its old work.
structure State where
  paid : Nat
  pending : Bool
  journal : Bool
  deriving Repr, DecidableEq
def exposure (x : State) := x.paid+x.pending.toNat
def empty : State := ⟨0,false,false⟩
inductive Reply where
  | lost
  | landed
  | queued
  deriving Repr, DecidableEq
structure Cycle where
  finishOld : Bool
  permission : Bool
  reply : Reply
  journalAfter : Bool
  deriving Repr, DecidableEq

-- finishOld is the outcome of an actual barrier race, not a
-- prediction. False for pending work requires permanent cancellation.
def settled (x : State) (r : Cycle) :=
  x.paid+(x.pending && r.finishOld).toNat
def fact (x : State) (r : Cycle) := decide (settled x r ≠ 0)
def launch (r : Cycle) (request : Bool) := r.permission && request
def now (r : Cycle) (request : Bool) :=
  launch r request && decide (r.reply=Reply.landed)
def later (r : Cycle) (request : Bool) :=
  launch r request && decide (r.reply=Reply.queued)
def advance (x : State) (r : Cycle) (request : Bool) : State :=
  ⟨settled x r + (now r request).toNat,later r request,r.journalAfter⟩
def execute (x : State) (r : Cycle) (c : Budget) (w : Word) :=
  advance x r (redo c w)
def admissible (x : State) (r : Cycle) (c : Budget) (w : Word) :=
  cost c ≤ w.length ∧ timed c w.length (fact x r) w

theorem oldBound (x : State) (r : Cycle) :
    x.paid ≤ settled x r ∧ settled x r ≤ exposure x := by
  unfold settled exposure
  cases x.pending <;> cases r.finishOld <;> simp

theorem reader {x : State} {r : Cycle} {c : Budget} {w : Word}
    (h : admissible x r c w) : redo c w = !fact x r :=
  decode _ _ h.1 _ _ (included _ _ _ _ h.2)

theorem oneShot (r : Cycle) (k : Bool) :
    (now r k).toNat+(later r k).toNat ≤ 1 := by
  unfold now later
  cases r.reply <;> cases launch r k <;> decide

theorem safe {x : State} {r : Cycle} {c : Budget} {w : Word}
    (before : exposure x ≤ 1) (h : admissible x r c w) :
    exposure (execute x r c w) ≤ 1 := by
  have prior := (oldBound x r).2
  unfold execute exposure advance
  dsimp only
  by_cases e : settled x r=0
  · have j := oneShot r (redo c w)
    omega
  have k : redo c w=false := by rw [reader h];simp [fact,e]
  simp [k,now,later,launch];omega

theorem monotone (x : State) (r : Cycle) (c : Budget) (w : Word) :
    x.paid ≤ (execute x r c w).paid :=
  Nat.le_trans (oldBound x r).1 (Nat.le_add_right ..)

theorem retired {x : State} {r : Cycle} {c : Budget} {w : Word}
    (h : admissible x r c w) (done : x.paid=1) :
    launch r (redo c w)=false := by
  have v : settled x r≠0 := by have k := (oldBound x r).1;omega
  rw [reader h];simp [fact,v,launch]

theorem closed (x : State) (r : Cycle) (c : Budget) (w : Word)
    (h : r.permission=false) :
    (execute x r c w).paid=settled x r ∧ (execute x r c w).pending=false := by
  simp [execute,advance,now,later,launch,h]

theorem frozen (x : State) (r : Cycle) (c : Budget) (w : Word)
    (h : r.permission=false) (cut : r.finishOld=false) :
    (execute x r c w).paid=x.paid ∧ (execute x r c w).pending=false := by
  rw [(closed x r c w h).1,(closed x r c w h).2]
  simp [settled,cut]

-- Success is a primitive physical response, not a client receipt.
def hit (x : State) (r : Cycle) :=
  (x.pending=true ∧ r.finishOld=true) ∨ (r.permission=true ∧ r.reply=.landed)

theorem progress {x : State} {r : Cycle} {c : Budget} {w : Word}
    (h : admissible x r c w) :
    0<(execute x r c w).paid ↔ 0<x.paid ∨ hit x r := by
  unfold execute
  rw [reader h]
  by_cases g : 0<x.paid
  · have z := (oldBound x r).1
    exact iff_of_true (Nat.lt_of_lt_of_le g (Nat.le_trans z (Nat.le_add_right ..))) (.inl g)
  have zero : x.paid=0 := by omega
  simp only [advance,fact,settled,hit,now,launch,zero]
  cases x.pending <;> cases r.finishOld <;> cases r.permission <;> cases r.reply <;> decide

theorem logIrrelevant (x : State) (r : Cycle) (c : Budget) (w : Word)
    (j : Bool) : execute {x with journal:=j} r c w = execute x r c w := rfl

-- A false negative or two concurrent decisions can each create two units.
def healthy : Cycle := ⟨true,true,.landed,false⟩
def silent : Budget := ⟨0,0,0,0,0⟩
def zeroWord : Word := [some false]

theorem staleRead :
    let x : State := ⟨1,false,false⟩
    ¬admissible x healthy silent zeroWord ∧ (execute x healthy silent zeroWord).paid=2 := by
  dsimp only
  refine ⟨?_,rfl⟩
  intro h
  exact Bool.noConfusion (reader h)

theorem race :
    admissible empty healthy silent zeroWord ∧
    let x := execute empty healthy silent zeroWord
    (execute x healthy silent zeroWord).paid=2 := by
  exact ⟨⟨Nat.le_refl _,rfl,by decide,0,0,by decide,by decide,by decide⟩,rfl⟩
end SplitPlant
