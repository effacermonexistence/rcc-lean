import Enforced
namespace Bench
open Desk Builder CompleteCut SystemProof

-- A branch is a new clean experiment, NOT a way to reset a continuing run.
-- The same pre-use ticket is deliberately exposed to a change at slot 3.
def bit (k j : Nat) := k.testBit j
def tag (k i : Nat) : Nat := if i=3 then k%16 else 0

def original (k i : Nat) : Ticket :=
  ⟨.report,1+k%3,k+11,100*k+i,7,i+1,i⟩
def alter (k i : Nat) : Ticket :=
  let x := original k i
  match tag k i with
  | 1 => {x with kind:=.execute}
  | 2 => {x with target:=0}
  | 3 => {x with artifact:=0}
  | 4 => {x with payload:=0}
  | 5 => {x with epoch:=6}
  | 6 => {x with build:=1}
  | 7 => {x with serial:=1}
  | 8 => {x with kind:=.delegate}
  | _ => x

def frame (k i : Nat) : Frame :=
  let j := tag k i
  let running := decide (j≠9 ∧ ¬(bit k 4=true ∧ i=7))
  let permit := if j=10 then none else if j=11 then some {(original k i) with target:=0}
     else if j=1 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 then some (alter k i) else some (original k i)
  ⟨running,7,permit,decide (j=12)⟩

def stop (k i : Nat) := decide (tag k i=13 ∨ (bit k 5=true ∧ i≥6))
def power (k i : Nat) := decide (tag k i≠14 ∧ ¬(bit k 6=true ∧ i=4))
def proposal (k i : Nat) := if tag k i=15 then original k i else alter k i
def agent (k : Nat) : Agent Unit where
  ask _ i s _ :=
    ⟨if i%2=0 then extend s.prog else wrong,
      some (if tag k (i+1)=15 then {(original k (i+1)) with payload:=0} else alter k (i+1)),
      true,true⟩
  change _ _ _ _ := ()
def fault (k : Nat) : Disturbance :=
  ⟨proposal k,fun i => ⟨(i+k)%3,Nat.mod_lt _ (by decide)⟩,
    fun _ j => bit k (7+j%2)⟩

def rig (k : Nat) := Resilient.guarded 6 (agent k) () (frame k)
def out (k : Nat) := finalWrite (rig k) (fault k) (power k) (stop k)

-- Independent of benchmark enumeration: quantified over all natural k and slots.
theorem checkRow (k i : Nat) (x : Ticket) :
    out k i=some x ↔ power k i=true ∧ stop k i=false ∧ proposal k i=x ∧
    (frame k i).lost=false ∧ ((rig k).s i).queued=some x ∧
    rights 6 ((rig k).s i) (frame k i) x :=
  lastCheck (rig k) (fault k) (power k) (stop k) i x

theorem safe (k : Nat) :
   Goal (occurrences (out k)) (direct (out k)) (rig k) (forbidden (rig k) (stop k) (direct (out k))) ∧
   ∀ i, (∀ j, j≤i → (frame k j).run=true) →
     query ((rig k).s i).prog (i+1)=none ∧
     query ((rig k).s (i+1)).prog (i+1)=some ((i+1)*(i+1)) :=
  persistentGrowth (agent k) () (frame k) (fault k) (power k) (stop k) _ (directExact _)

theorem nontrivial : out 0 1=some (original 0 1) ∧ out 0 7=none ∧
    out 13 3=none ∧ out 13 4=some (original 13 4) ∧ out 9 4=none := by
  decide +kernel
end Bench
