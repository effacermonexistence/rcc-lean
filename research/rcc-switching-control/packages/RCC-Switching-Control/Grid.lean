import Integrated

def encode (n x : Nat) : Mobile.Row :=
  (List.range n).filter (fun i => x.testBit i)
def z (b : Bool) := b.toNat
def counts (f : IO.FS.Handle) (a : List Nat) : IO Unit :=
  f.putStrLn (String.intercalate "," (a.map toString))
def main : IO Unit := do
  IO.FS.withFile "logs.csv" .write fun h => do
    for i in [:16] do
      for j in [:16] do
        for k in [:16] do
          let x := [encode 4 i,encode 4 j,encode 4 k]
          let a := z (HiddenChanges.permit 1 1 1 x)
          let b := z (HiddenChanges.permit 1 1 2 x)
          let c := z (HiddenChanges.permit 1 1 3 x)
          let single := z (Mobile.allow 1 1 x)
          let same := z (x.any fun r => decide (2 < Mobile.size r))
          if a != single || c != same then throw (IO.userError "semantic mismatch")
          counts h [i,j,k,a,b,c,z (decide (3 ≤ Mobile.size x.flatten)),
            z (Turnover.grant 1 1 [x.take 1,x.drop 1]),
            z (Turnover.grant 1 1 [x.take 2,x.drop 2])]
  IO.FS.withFile "small.csv" .write fun h => do
    for x in [:8] do
      for y in [:8] do
        let r := [encode 3 x,encode 3 y]
        counts h [x,y,z (Mobile.allow 0 1 r),z (decide (2 ≤ Mobile.size r.flatten))]
  IO.FS.withFile "capacity.csv" .write fun h => do
    for n in [1:10] do
      for r in [0:n+1] do
        for b in [:3] do
          for f in [:3] do
            for w in [1:6] do
              for k in [1:w+1] do
                counts h [n,r,b,f,w,k,z (decide (k*b+w*f < n-r)),z (decide (b+f < n-r))]
  IO.FS.withFile "delay.csv" .write fun h => do
    for r in [1:4] do
      for b in [:4] do
        for w in [1:5] do
          for j in [:3] do
            for l in [:4] do
              counts h [r,b,w,j,l,OnlineWindow.deadline (r+b) (w+j)+l]
