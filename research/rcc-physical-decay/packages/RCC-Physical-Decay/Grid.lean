import FaultJoin
open Drain Arrival Tail
def csv (f : IO.FS.Handle) (xs : List Nat) : IO Unit :=
  f.putStrLn (String.intercalate "," (xs.map toString))

def testLaw (start cap drain port input : Nat) :=
  stockLaw start 5
    (fun t => if port=1 ∧ t%2=1 then 0 else if port=2 ∧ t%3=0 then 0 else cap)
    (fun _ => drain)
    (fun t => if input=1 ∧ t=2 then 3 else if input=2 ∧ t%2=0 then 1 else 0)

def windows : IO Unit := do
  IO.FS.withFile "windows.csv" .write fun f => do
    for e in [:6] do
      for c in [:4] do
        for b in [:3] do
          for p in [:3] do
            for i in [:3] do
              let law := testLaw e c b p i
              for s in [:6] do
                for w in [1:4] do
                  for l in [:3] do
                    let result := risk law s w l
                    let r := greedy law (s-l)
                    let actual := impact r.use (align s l) s w
                    if actual != result then throw (IO.userError "witness mismatch")
                    csv f [e,c,b,p,i,s,w,l,result,actual]

def faults : List Pair.Fault :=
  [.good,.jamA,.jamB,.powerA,.powerB,.freezeA,.freezeB]
def outlets : List Pair.Route := [.main,.backlog,.delegated]
def pathKind (i : Nat) : Pair.Tail := if i=0 then .both else if i=1 then .last else .neither
def boards : IO Unit := do
  IO.FS.withFile "boards.csv" .write fun f => do
    for m in [:8] do
      for x in [:3] do
        for y in [:3] do
          for a in [:5] do
            for b in [:5] do
              let s : Pair.Layout :=
                ⟨m.testBit 0,m.testBit 1,m.testBit 2,pathKind x,pathKind y,a,b⟩
              let tests := faults.flatMap fun u => outlets.map fun o =>
                (Pair.blocked s u o 3).toNat
              csv f ([m,x,y,a,b]++tests)

-- a/b = 2 * slot / (RC), R in ohms, C in microfarads.
-- The upper retention factor is the reciprocal cubic Taylor sum.
def curves : IO Unit := do
  IO.FS.withFile "curves.csv" .write fun f => do
    for r in [800,1000,1200] do
      for c in [800,1000,1200] do
        for v in [3800,4000,4200] do
          let e := (c*v^2+1999999)/2000000
          let a := 200000
          let b := r*c
          let p := 6*b^3
          let q := p+6*a*b^2+3*a^2*b+a^3
          let div := Nat.gcd p q
          let p := p/div
          let q := q/div
          for i in [:51] do
            csv f [r,c,v,e,p,q,i,(FaultJoin.test e p q i 100).toNat]

def main : IO Unit := do
  windows
  boards
  curves
