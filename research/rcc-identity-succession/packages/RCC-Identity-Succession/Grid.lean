import Coordinates
open IS

namespace Run
variable {W O : Type} [BEq O] {r b : Nat}

def search (responses : List O)
    (signal : W → Fin r → O) (update : W → Fin r → W) (veto : W → Command b) :
    Nat → List W → Bool
  | 0, ws => (none :: (List.finRange b).map some).any fun a =>
      ws.all (fun x => decide (a≠veto x))
  | n+1, ws => ws.isEmpty || (List.finRange r).any fun q =>
    responses.all fun z =>
      let ys := (ws.filter fun w => signal w q == z).map fun w => update w q
      search responses signal update veto n ys

def words (r : Nat) : Nat → List (List (Fin r))
  | 0 => [[]]
  | n+1 => (List.finRange r).flatMap fun q => (words r n).map (q :: ·)
def commands (b : Nat) : List (Command b) := none :: (List.finRange b).map some
def contexts (r b D : Nat) : List (Rewrite.Context r b) :=
  (words r D).flatMap fun xs => (commands b).map (xs,·)
def start2 (r b d : Nat) : List (IS.W r (Star r b)) :=
  (words r d).flatMap fun xs => (.active xs,none) ::
    (List.finRange r).flatMap fun q =>
      (List.finRange b).map fun j => (.active xs,some (q,j))
def start3 (r b d : Nat) : List (IS.W r (Group r b)) :=
  (words r d).flatMap fun xs =>
    (List.finRange r).flatMap fun q => (commands b).map fun j => (.active xs,(q,j))

def star (hr : 0<r) (b D : Nat) :=
  let t := two hr b
  search [false,true] t.report Tile.update (fun w => t.veto w.2) D
def grouped (r : Nat) (hb : 0<b) (D : Nat) :=
  let t := three r hb
  search [none,some false,some true] t.report Tile.update (fun w => t.veto w.2) D
def changing (r b D : Nat) :=
  search [false,true] (@Rewrite.seen r b) Rewrite.pass Prod.snd D

def emit (out : IO.FS.Handle) (family r b D : Nat) (xs : List W) (judge : List W → Bool) : IO Unit := do
  let n := xs.length
  let full := 2^n-1
  let ms := if n≤10 then List.range (full+1)
    else 0 :: full :: (List.range n).map fun i => full-2^i
  for m in ms do
    let sub := (xs.zipIdx.filter (fun p => m.testBit p.2)).map Prod.fst
    out.putStrLn s!"{family},{r},{b},{D},{n},{m},{(judge sub).toNat}"

def coord (r : Nat) : Nat → List (Coordinates.Ctx r) → Bool
  | 0, ws => (List.range (2^r)).any fun k => ws.all (fun x => k.testBit x.2.1.val == x.2.2)
  | d+1, ws => ws.isEmpty || (List.finRange r).any fun q =>
    [true,false].all fun z =>
      coord r d ((ws.filter (fun w => Coordinates.read w q == z)).map (fun w => Tile.update w q))
def keys (r D : Nat) : List (Coordinates.Ctx r) :=
  (words r (D-1)).flatMap fun xs =>
    (List.finRange r).flatMap fun q => [(.active xs,q,false),(.active xs,q,true)]

def grid : IO Unit := do
  IO.FS.withFile "coordinate.csv" .write fun out => do
    for r in [1:4] do
      for D in [1:4] do
        emit out 5 r (2^(r-1)) D (keys r D) (coord r D)
  IO.FS.withFile "runs.csv" .write fun out => do
    for r in [1:4] do
      for b in [1:4] do
        for D in [1:4] do
          if hr : 0<r then
            if hb : 0<b then
              emit out 2 r b D (start2 r b (D-1)) (star hr b D)
              emit out 3 r b D (start3 r b (D-1)) (grouped r hb D)
              emit out 4 r b D (contexts r b D) (changing r b D)
  IO.FS.withFile "changes.csv" .write fun out => do
    for n in [0:11] do
      for code in [0:256] do
        let x := Core.pack (code.testBit 0) (code.testBit 1) n
        let before := Core.chain x n
        let after := Core.upgrade before
        let actual := (List.range 6).foldl (fun s i => Core.live.step s (code.testBit (i+2))) after
        out.putStrLn s!"{n},{code},{before.level},{after.level},{(Core.visible actual).toNat},{(Core.answers after before.level).getD 0}"
end Run
def main := Run.grid
