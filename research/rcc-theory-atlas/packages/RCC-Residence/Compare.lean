import Adjoint
open Residence
def main : IO Unit := do
  IO.FS.withFile "runs.csv" .write fun f => do
    for code in [0:256] do
      let A : Mat := ⟨code%4,(code/4)%4,(code/16)%4,(code/64)%4⟩
      for den in [1:5] do
        for k in [1:7] do
          let b := check [A,tr A] (den*den) k
          f.putStrLn s!"{code},{den},{k},{b.toNat}"
