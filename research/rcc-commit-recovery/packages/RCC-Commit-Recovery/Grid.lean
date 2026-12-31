import Envelope
open OneSink RecoveryLab

def row (f : IO.FS.Handle) (xs : List Nat) :=
  f.putStrLn (String.intercalate "," (xs.map toString))
-- Four singleton positions mapped to tags 0..3. Empty maps to the
-- same tag as position 0. This is not a fifth loss position.
def label (code i : Nat) := (code/(4^(i%4)))%4
def positions (i : Nat) : Turnover.View := if i=4 then [[[]]] else [[[i]]]
def decoded (code : Nat) :=
  (List.range 5).all fun i => (List.range 5).all fun j =>
    label code i != label code j ||
    decide (2<Mobile.size (Tagged.surviving (List.range 4) (positions i) (positions j)))

def main : IO Unit := do
  IO.FS.withFile "tags.csv" .write fun f => do
    for code in [:256] do
      row f ([code]++(List.range 4).map (label code)++[(decoded code).toNat])
  IO.FS.withFile "sessions.csv" .write fun f => do
    for id in [:(6^5)] do
      let s := run id 5
      row f [id,s.effects false,s.effects true,(s.spent false).toNat,(s.spent true).toNat,
        (s.retired false).toNat,(s.retired true).toNat]
  IO.FS.withFile "channels.csv" .write fun f => do
    for n in [:9] do
      for a in [:4] do
        for b in [:4] do
          for h in [:4] do
            let price := FaultCuts.loss (Carousel.risk h)
            let slots := Mobile.size (List.range n)
            row f [n,a,b,h,(decide (a+b+price<slots)).toNat,(decide (a+b+price+price<slots)).toNat]
