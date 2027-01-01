import Statistics
namespace Bench
open Arrow
def emit (out : IO.FS.Handle) (row : List Nat) :=
  out.putStrLn (String.intercalate "," (row.map toString))

def code (x : Cell) := match x with
  | .quiet => 0
  | .fire => 1
  | .cool => 2

def pred (n t : Nat) (on ref d : Bool) : Ring :=
  if t=0 then start n on ref d
  else if !on then fun _ => .quiet
  else if !ref then front n t
  else wave n d 0 t

def number (n : Nat) (x : Ring) :=
  (List.range n).foldl (fun w i => 3*w+code (x i)) 0

def main : IO Unit := do
  IO.FS.withFile "birth.csv" .write fun out => do
    for n in [3:17] do
      for on in [false,true] do
        for ref in [false,true] do
          for d in [false,true] do
            for t in [:2*n+1] do
              emit out [n,on.toNat,ref.toNat,d.toNat,t,number n (pred n t on ref d)]
  IO.FS.withFile "time.csv" .write fun out => do
    for n in [3:25] do
      for a in [1:n/2+1] do
        for b in [1:n/2+1] do
          if a+b<n then
            for e in [:3] do
              for h in [:3] do
                emit out [n,a,b,e,h,limit n a b (2*e+h)]
  IO.FS.withFile "clock.csv" .write fun out => do
    for n in [3:21] do
      for s in [:n/2+1] do
        for u in [:4] do
          for e in [:3] do
            emit out [n,s,u,e,if u<s ∧ 2*(s+u)<n then bill n s u e else 0,choose n u e]
  IO.FS.withFile "triad.csv" .write fun out => do
    for p in [5,3,4] do
      for j in List.finRange 3 do
        let i := Higher.triSite j
        for t in [:120] do
          let val (d) := code (Trains.row 60 (Trains.regular p) d t i)
          emit out [p,i,t,val true,val false]
  IO.FS.withFile "design.csv" .write fun out => do
    for q in [3,4,5] do
      for r in [:q] do
        emit out ([q,r,Panel.weight (Panel.outside q r) Panel.sample]++
          (Panel.sample.map (fun i => i.val)))
  IO.FS.withFile "fees.csv" .write fun out => do
    for k in [1:7] do
      for A in [:7] do
        for M in [A:10] do
          for b in [:7] do
            for h in [:4] do
              emit out [k,A,M,b,h,Depth.fee k A M b h]
  IO.FS.withFile "ring27.csv" .write fun out => do
    for b in [:9] do
      for h in [:10] do
        let d := 2*b+h+1
        let Q := if d≤8 then d+max (b/2+1) (b+1-(4-h)) else 0
        emit out [b,h,Q]
end Bench
def main := Bench.main
