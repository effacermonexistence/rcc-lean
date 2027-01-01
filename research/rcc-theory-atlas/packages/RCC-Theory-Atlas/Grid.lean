import Atlas
namespace Sweep

def write (f : IO.FS.Handle) (xs : List Int) :=
  f.putStrLn (String.intercalate "," (xs.map toString))
def bit (n i : Nat) := decide (n/2^i%2=1)
def view (m i : Nat) :=
  ((bit m 0 && bit i 0),(bit m 1 && bit i 1))
def uniform (m n : Nat) := (List.range 8).all fun x =>
  (List.range 8).all fun y => view m x != view m y || bit n x == bit n y
def gate (n : Nat) (x : Bool) := bit n x.toNat
def engine (f g h : Nat) : AtlasCosmos.Engine Bool Bool Unit Unit Unit :=
  ⟨fun x _ => gate f x,fun x _ => gate g x,fun x _ => gate h x⟩
def item (n : Nat) : AtlasMind.ISEI.Profile :=
  ⟨n%3,(n/3)%3,(n/9)%3,(n/27)%3,(n/81)%3⟩

def main : IO Unit := do
  IO.FS.withFile "matrix.csv" .write fun f => do
    for m in [2:7] do
      for a in [:m] do
        for d in [:m] do
          for u in [:7] do
            for v in [:7] do
              let w := (m-d+u,m-a+v)
              let e := AtlasMind.DLCA.step a d u v w
              write f [m,a,d,u,v,w.1,w.2,e.1,e.2]
  IO.FS.withFile "switch.csv" .write fun f => do
    for code in [:4096] do
      let z := AtlasCoupling.run (fun t => AtlasDwell.mode (bit code t)) (2,3) 12
      write f [code,z.1,z.2,AtlasDwell.energy z]
  IO.FS.withFile "paths.csv" .write fun f => do
    for h in [1:7] do
      for n in [:49] do
        let z := AtlasCoupling.run (fun t => AtlasDwell.mode (!(bit (t/h) 0))) (2,3) n
        write f [h,n,z.1,z.2,4^n]
  IO.FS.withFile "views.csv" .write fun f => do
    for m in [:4] do
      for n in [:256] do
        write f [m,n,(uniform m n).toNat]
  IO.FS.withFile "purpose.csv" .write fun f => do
    for a in [:4] do
      for b in [:4] do
        for c in [:4] do
          let u := AtlasCosmos.cycleStep (engine a b c) () () ()
          write f [a,b,c,(u false).toNat,(u true).toNat]
  IO.FS.withFile "identity.csv" .write fun f => do
    for k in [:243] do
      write f [k,AtlasMind.ISEI.score (item k)]
  IO.FS.withFile "motion.csv" .write fun f => do
    for j in [2:19] do
      write f [j,AtlasMotion.raw 1 1 1 0 j,AtlasMotion.raw 1 2 1 0 j,
        AtlasMotion.trend j,AtlasGauge.record true (j-2),AtlasGauge.record false (j-2)]
  IO.FS.withFile "phase.csv" .write fun f => do
    for e in [1:8] do
      for d in [1:7] do
        for b in [:8] do
          for j in [:4] do
            write f [e,d,b,j,AtlasMotion.lifted e b d j]
  IO.FS.withFile "fit.csv" .write fun f => do
    for a in [1:6] do
      for v in [1:10] do
        for b in [2:6] do
          for n in [:8] do
            let s := AtlasFit.sample ⟨a,v,b⟩ n
            write f [a,v,b,n,s.1,s.2]
  IO.FS.withFile "ensemble.csv" .write fun f => do
    for n in [:7] do
      let s := AtlasMind.Talek.synced n
      let z := AtlasMind.Talek.opposite n
      write f [n,s.length,s.sum,z.length,z.sum,2^n]
  IO.FS.withFile "density.csv" .write fun f => do
    for k in [:1024] do
      let z := (List.range 5).map fun j => k/4^j%4
      write f [k,AtlasCosmos.events z,AtlasCosmos.squares z,AtlasCosmos.spread z]
end Sweep
def main : IO Unit := Sweep.main
