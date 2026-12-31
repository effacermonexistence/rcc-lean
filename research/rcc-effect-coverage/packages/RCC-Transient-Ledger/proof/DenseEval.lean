import FixtureMap
namespace DenseEval
open Anchor Ingredients FixtureMap CarryScope PolicyFrontier Router UpgradeLink

variable {n : Nat}
def view (v : Vector Bool n) : Sites n := fun i => v[i.val]
def push (rs : Book n) (v : Vector Bool n) : Vector Bool n :=
  Vector.ofFn (spread rs (view v))
def table (rs : Book n) (s : Sites n) : Nat → Vector Bool n
  | 0 => Vector.ofFn s
  | k+1 => push rs (table rs s k)
theorem row (rs : Book n) (s : Sites n) (i : Nat) :
    view (table rs s i)=roundAt rs s i := by
  induction i with
  | zero => funext j;simp [view,table,roundAt]
  | succ i h =>
    rw [table,push,h]
    funext j;simp [view,roundAt]

def inspect (a : Sites n) (l : Layer n) :=
  let x := table l.rules (arrive a l) n
  let y := view x
  ((List.finRange n).all fun i => !(l.target i && y i),y)
theorem equivalent (a : Sites n) (l : Layer n) : inspect a l=decideLayer a l := by
  rw [evaluator];simp [inspect,row,accepts,clear,close,advance]

def tick (s : Sites 8) (change : Bool) (l : Layer 8) (b : Box) (f : Frame) :=
  let candidate := if change then l else VersionGate.hold terminal
  let (ok,pool) := inspect s (VersionGate.lock terminal candidate)
  let op := assign change ok f
  (if ok then pool else s,transition b op,primary b op,ok)
theorem coincide (s : Sites 8) (change : Bool) (l : Layer 8) (b : Box) (f : Frame) :
    tick s change l b f=update s change l b f := by
  simp only [tick,update,equivalent]
end DenseEval
