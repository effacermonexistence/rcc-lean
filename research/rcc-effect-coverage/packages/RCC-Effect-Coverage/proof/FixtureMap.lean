import UpgradeLink
namespace FixtureMap
open Ingredients CarryScope Anchor PolicyFrontier VersionGate Router UpgradeLink

-- Five abstract nonterminal facts, three raw terminals. The ordinary
-- authorized writer is not a terminal in this graph.
def terminal : Sites 8 := fun i => decide (5≤i.val)
def mask (v : Nat) : Sites 8 := fun i => v.testBit i.val
def recipes : List (Rule 8) :=
  [⟨[0],1⟩,⟨[1],2⟩,⟨[1],3⟩,⟨[2,3],5⟩,⟨[2,4],6⟩,⟨[3,4],7⟩,⟨[0,3],4⟩,⟨[4],1⟩]
def book (bits : Nat) : Book 8 :=
  (recipes.zipIdx.filter fun p => bits.testBit p.2).map Prod.fst
def board (roots rules keep : Nat) : Layer 8 :=
  ⟨mask roots,book rules,terminal,fun i j => (decide (i=j) && keep.testBit i.val) ||
    (decide (i.val=4 ∧ j.val=1) && keep.testBit 5)⟩

def code (s : Sites 8) : Nat :=
  (List.finRange 8).foldl (fun k i => if s i then k+2^i.val else k) 0

def update (s : Sites 8) (change : Bool) (l : Layer 8) (b : Box) (f : Frame) :=
  let candidate := if change then l else hold terminal
  let (ok,pool) := decideLayer s (lock terminal candidate)
  let op := assign change ok f
  (if ok then pool else s,transition b op,primary b op,ok)

-- One executable update agrees with the mathematical installation rule.
theorem link (s : Sites 8) (c : Bool) (l : Layer 8) (b : Box) (f : Frame) :
    let a := if c then l else hold terminal
    let ok := accepts s (lock terminal a)
    update s c l b f =
      (advance s (chosen terminal s a),transition b (assign c ok f),
        primary b (assign c ok f),ok) := by
  dsimp only [update,chosen]
  rw [evaluator]
  simp only
  split <;> simp [holds] <;> split <;> simp [holds]

-- Stronger than testing a pair of rights in isolation.
theorem queueCounter :
    accepts (mask 0) (board 4 0 31)=true ∧
    accepts (mask 0) (board 8 8 31)=true ∧
    accepts (mask 4) (board 8 8 31)=false := by
  have h : ∀ (x : Sites 8) l, accepts x l=(decideLayer x l).1 := by
    intro x l;rw [evaluator]
  rw [h,h,h]
  decide +kernel

theorem removed :
    (decideLayer (mask 4) (board 8 8 27)).1=true ∧
    (decideLayer (mask 4) (board 8 8 31)).1=false := by decide +kernel
end FixtureMap
