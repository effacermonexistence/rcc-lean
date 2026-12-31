import PriorQuorums
open QuorumLab
def row (h : IO.FS.Handle) (numbers : List Nat) : IO Unit :=
  h.putStrLn (String.intercalate "," (numbers.map toString))
def cuts : IO Unit := do
  IO.FS.withFile "cuts.csv" .write fun h => do
    for d in [:7] do
      for s in [:7] do
        for a in [:3] do
          for b in [:3] do
            for u in [:3] do
              for v in [:3] do
                row h [d,s,a,b,u,v,(decide (a+u<d)).toNat,
                  (decide (a+b+v<s)).toNat,(decision d s a b u v).toNat]
def retention : IO Unit := do
  IO.FS.withFile "retention.csv" .write fun h => do
    for code in [:256] do
      let expires := fun i => (code / 4^i)%4
      for a in [:2] do
        for b in [:2] do
          for fixed in [:2] do
            for mobile in [:2] do
              for horizon in [:4] do
                let present := Mobile.size (Retention.active [0,1,2,3] expires horizon)
                let need := a+b+Retention.price fixed mobile horizon
                row h [code,a,b,fixed,mobile,horizon,present,(decide (need<present)).toNat]
def ballots : IO Unit := do
  IO.FS.withFile "votes.csv" .write fun h => do
    for m in [:5] do
      for bits in [:16] do
        for faulty in [:4] do
          for vote in [:2] do
            row h [m,bits,faulty,vote,count bits faulty vote,(pass m bits faulty vote).toNat]
def changes : IO Unit := do
  IO.FS.withFile "changes.csv" .write fun h => do
    for mode in [:3] do
      for old in [:5] do
        for target in [:5] do
          for fault in [:4] do
            for vote in [:2] do
              row h [mode,old,target,fault,vote,(Incumbent.change mode old target fault vote).toNat]
def conflict : IO Unit := do
  IO.FS.withFile "rivals.csv" .write fun h => do
    for m in [:5] do
      for l in [:16] do
        for r in [:16] do
          for loss in [:5] do
            let names := List.range 4
            let lhs := names.filter (fun i => l.testBit i)
            let rhs := names.filter (fun i => r.testBit i)
            let common := lhs.filter (fun i => r.testBit i)
            let ok := decide (4≤lhs.length+m ∧ 4≤rhs.length+m ∧ common.length≤loss)
            row h [m,l,r,loss,ok.toNat]
def main : IO Unit := do
  cuts
  retention
  ballots
  changes
  conflict
