import Action
namespace Sweep
open Nine
open Nine.Regime
def emit (out : IO.FS.Handle) (row : List Int) :=
  out.putStrLn (String.intercalate "," (row.map toString))

def specs := (List.range 6).flatMap fun p =>
  (List.range 3).flatMap fun e =>
    (List.range 3).map fun s => Budget.mk (p+1) e s

def test (mask : Nat) (n : Nat) (v : Nine.RCC.Bits) :=
  if n=0 then mask.testBit 0 else xor (mask.testBit n) (v (n-1))

def main : IO Unit := do
  IO.FS.withFile "windows.csv" .write fun out => do
    for p in [1:9] do
      for e in [:4] do
        for s in [:4] do
          emit out [p,e,s,Bridge.needed p e s]
  IO.FS.withFile "regimes.csv" .write fun out => do
    for a in specs do
      for b in specs do
        let bound := max (max (price a a) (price b b)) (max (price a b) (price b a))
        emit out [a.period,a.errors,a.holes,b.period,b.errors,b.holes,bound]
  IO.FS.withFile "channels.csv" .write fun out => do
    for a in [:4] do
      for p in [1:5] do
        for q in [1:5] do
          for n in [1:6] do
            for f in [:4] do
              emit out [a,p,q,n,f,AtlasMotion.raw a p 1 f n,UCEQ.paired a p 1 f n,
                UCEQ.outer 1 a p n,UCEQ.middle 1 a p q n,
                AtlasMotion.lifted (UCEQ.E 1 a p n) 1 2 f]
  IO.FS.withFile "state.csv" .write fun out => do
    for code in [:256] do
      for j in [:8] do
        let v := Nine.RCC.blind (test code)
        let f := test code j (Nine.RCC.past j v)
        let x := code%4
        let z := (x,code%2)
        let a := Nine.DLCA.orbit Nine.DLCA.mild z j
        let b := Nine.DLCA.orbit Nine.DLCA.abrupt z j
        let cycle := AtlasCosmos.run (Nine.TDR.tick x) 0 j
        let x0 := code.testBit 0
        let x1 := code.testBit 1
        let out0 := if code.testBit 2 then !x0 else x0
        let aligned := x0==x1 && x1==out0
        emit out [code,j,(v j).toNat,f.toNat,a.1,a.2,b.1,b.2,cycle,aligned.toNat,
          (Nine.ISEI.rhythm (x+1) j).toNat]
  IO.FS.withFile "density.csv" .write fun out => do
    for code in [:4096] do
      let a := fun j => (code / (4^j))%4
      let g := [(a 0,a 1),(a 2,a 3),(a 4,a 5)]
      let coarse := Cosmology.coarse g
      let fine := Cosmology.fine g
      let arrivals := fun n => (a n : Int)-1
      emit out [code,AtlasCosmos.events fine,AtlasCosmos.squares coarse,
        2*AtlasCosmos.squares fine,Cosmology.loss g,TALEK.mass arrivals 5,
        AtlasCosmos.events (Cosmology.density 0 [a 0,a 1,a 2,a 3,a 4,a 5,0])]
end Sweep
def main := Sweep.main
