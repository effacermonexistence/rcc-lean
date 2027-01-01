import Alphabet

namespace Sweep
open IW
variable {W Q O : Type} [BEq O]

-- Direct recursive search over the actual deterministic sensors.
-- Empty output branches impose no condition.
def decideTree (questions : List Q) (outputs : List O)
    (read : W → Q → O) (move : W → Q → W) (target : W → Bool) :
    Nat → List W → Bool
  | 0, ws => ws.all target || ws.all (fun w => !(target w))
  | n+1, ws => ws.isEmpty || questions.any fun q =>
    outputs.all fun z =>
      let ys := (ws.filter fun x => read x q == z).map fun x => move x q
      decideTree questions outputs read move target n ys

def words (r : Nat) : Nat → List (List (Fin r))
  | 0 => [[]]
  | n+1 => (List.finRange r).flatMap fun q => (words r n).map (q :: ·)

def seeds (r d : Nat) : List (Shadow.Witness r) :=
  (words r d).flatMap fun p => [(p,false),(p,true)]

def initial (r d : Nat) : List (TwoReply.World r) :=
  (words r (d-1)).flatMap fun p =>
    TwoReply.World.active p none :: (List.finRange r).map (fun i => TwoReply.World.active p (some i))

def bitLab (r n : Nat) (xs : List (TwoReply.World r)) :=
  decideTree (List.finRange r) [false,true] (fun x q => TwoReply.test q x)
    (fun x q => TwoReply.move q x) TwoReply.value n xs
def triLab (r n : Nat) (xs : List (Shadow.Witness r)) :=
  decideTree (List.finRange r) [none,some false,some true] (fun x q => Shadow.answer q x)
    (fun x _ => Shadow.next x) Prod.snd n xs
def newLab (r n : Nat) (xs : List (Shadow.Witness r)) :=
  decideTree (List.finRange r) [false,true] Mutation.flag Mutation.update Prod.snd n xs

def masks (len : Nat) :=
  let all := 2^len-1
  if len≤12 then List.range (all+1)
  else 0 :: all :: (List.range len).map (fun i => all-2^i)

def emit (out : IO.FS.Handle) (family r d : Nat) (xs : List W) (test : List W → Bool) : IO Unit := do
  for m in masks xs.length do
    let sub := (xs.zipIdx.filter (fun p => m.testBit p.2)).map Prod.fst
    out.putStrLn s!"{family},{r},{d},{xs.length},{m},{(test sub).toNat}"

def main : IO Unit := do
  IO.FS.withFile "runs.csv" .write fun out => do
    for (r,d) in [(1,1),(1,3),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2)] do
      emit out 2 r d (initial r d) (bitLab r d)
      emit out 3 r d (seeds r d) (triLab r d)
      emit out 4 r d (seeds r d) (newLab r d)
end Sweep
def main := Sweep.main
