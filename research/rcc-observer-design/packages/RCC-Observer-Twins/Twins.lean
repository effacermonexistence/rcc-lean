import Std
namespace TwinGame
-- Two color classes {0,1} and {2,3}. Alphabet and indices are 0..3.
-- Tests are the seven possible partial matchings of a 2 by 2 graph.
def tests : List Nat := [0,1,2,3]
def response (i w : Nat) :=
  if w<2 then w
  else if w=2 then
    if i=1 ∨ i=5 then 0 else if i=3 ∨ i=6 then 1 else 2
  else if i=2 ∨ i=6 then 0 else if i=4 ∨ i=5 then 1 else 3

def X : List Nat := [0,0,5,6]
def Y : List Nat := [1,2,3,4]

def difference (s : List Nat) (a b : Nat) :=
  (s.filter fun i => response i a != response i b).length
def spectrum (s : List Nat) :=
  [difference s 0 1,difference s 0 2,difference s 0 3,
   difference s 1 2,difference s 1 3,difference s 2 3]

def static (s : List Nat) :=
  [0,1].all fun a => [2,3].all fun b => decide (3≤difference s a b)
def critical (s : List Nat) :=
  static s && s.all (fun i => !(static (s.erase i)))

-- Direct finite minimax, not a call to the claimed formula.
-- l w: discrepancies against world w. One lie allowed, no erasures.
def leaf (l : Nat → Nat) :=
  (decide (1<l 0) && decide (1<l 1)) || (decide (1<l 2) && decide (1<l 3))

def next (l : Nat → Nat) (i r w : Nat) :=
  if response i w = r then l w else l w+1

def force : Nat → List Nat → (Nat → Nat) → Bool
  | 0,_,l => leaf l
  | m+1,s,l => leaf l || s.any fun i =>
      tests.all fun r => force m (s.erase i) (next l i r)

def solve (s : List Nat) (m : Nat) := force m s (fun _ => 0)

theorem sameDistances : spectrum X=[4,3,3,3,3,4] ∧ spectrum X=spectrum Y := by decide +kernel
theorem staticTie : critical X=true ∧ critical Y=true := by decide +kernel
theorem faster : solve X 2=false ∧ solve X 3=true := by decide +kernel
theorem slower : solve Y 3=false ∧ solve Y 4=true := by decide +kernel
theorem separation : spectrum X=spectrum Y ∧ critical X=critical Y ∧ solve X 3≠solve Y 3 :=
  ⟨sameDistances.2,staticTie.1.trans staticTie.2.symm,by rw [faster.2,slower.1];decide⟩
end TwinGame
#print axioms TwinGame.sameDistances
#print axioms TwinGame.staticTie
#print axioms TwinGame.faster
#print axioms TwinGame.slower
#print axioms TwinGame.separation
