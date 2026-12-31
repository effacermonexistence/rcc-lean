import SplitLab
open ReadCut SplitPlant

def rowSplit (f : IO.FS.Handle) (xs : List Nat) :=
  f.putStrLn (String.intercalate "," (xs.map toString))
def sampleSplit (i : Nat) : Option Bool :=
  if i%3=2 then none else some (decide (i%3=1))
def streamSplit (n : Nat) : Word :=
  (List.range 7).map (fun k => sampleSplit (n/(3^k)))

def main : IO Unit := do
  IO.FS.withFile "prices.csv" .write fun f => do
    for d in [:3] do
      for v in [:2] do
        for a in [:2] do
          for b in [:2] do
            for e in [:2] do
              let c : Budget := ⟨d,v,a,b,e⟩
              for n in [:9] do
                for lag in [:3] do
                  for g in [:5] do
                    for h in [:3] do
                      rowSplit f [d,v,a,b,e,n,lag,g,h,
                        (decide (cost c + lag ≤ n)).toNat,
                        (decide (h<g ∧ cost c + lag ≤ n)).toNat,
                        (decide (2*h<g ∧ cost c + lag ≤ n)).toNat]
  IO.FS.withFile "words.csv" .write fun f => do
    for i in [:(3^7)] do
      let c : Budget := ⟨2,1,1,1,1⟩
      let w := streamSplit i
      rowSplit f [i,(redo c w).toNat]
  IO.FS.withFile "runs.csv" .write fun f => do
    for i in [:(24^3)] do
      let s := SplitLab.run i 3
      rowSplit f [i,s.paid,s.pending.toNat,s.journal.toNat,exposure s]
