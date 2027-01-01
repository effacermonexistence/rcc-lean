import CutsAndRates
namespace Probe
def bit (mask i : Nat) := decide (mask/(2^i)%2=1)
abbrev two := [0,1]
def successor (table s a t : Nat) := bit table (4*s+2*a+t)
def allowed (rule s a : Nat) := !bit rule s || decide (s=a)

-- Two states, two actions, initial state 0. Enumerate I and remaining
-- credits before finding one move common to each observable cell.
-- When enabled, a duty is postponed precisely on edges into state 0.
-- The only possible rank on a useful such edge requires rank(1)>rank(0).
def localOK (table rule cap : Nat) (duty : Bool) (both u v s a : Nat) :=
  let money := fun j => if j=0 then u else v
  let keep := fun j => decide (j≤both)
  allowed rule s a &&
    two.any (fun t => successor table s a t) &&
    two.all (fun t => !successor table s a t ||
      (keep t && decide ((if s=0 ∧ t=1 then 1 else 0)+money t ≤ money s) &&
        (!duty || decide (t≠0 ∨ s>t)))) && decide (u≤cap)

def solves (table clear rule duty cap : Nat) : Bool :=
  two.any fun both => two.any fun u => two.any fun v =>
    two.all fun cell => two.any fun a => two.all fun s =>
      decide (s>both) || decide ((if clear=1 then s else 0) ≠ cell) ||
        localOK table rule cap (decide (duty=1)) both u v s a

def triple (x y z : Nat) :=
  (List.range 3).any fun i => bit x i && bit y i && bit z i
def pairs (x y z : Nat) := triple x y 7 && triple y z 7 && triple x z 7
def price (k r t m : Nat) : Bool :=
  -- k=9 denotes unbounded serial blocking, not a cap of nine.
  decide (k≠9 ∧ k+r+1≤t ∧ 2≤m)
def emit (f : IO.FS.Handle) (xs : List Nat) :=
  f.putStrLn (String.intercalate "," (xs.map toString))
end Probe

def main : IO Unit := do
  IO.FS.withFile "controllers.csv" .write fun file => do
    for tab in [:256] do
      for clear in [:2] do
        for law in [:4] do
          for duty in [:2] do
            for cap in [:2] do
              Probe.emit file [tab,clear,law,duty,cap,(Probe.solves tab clear law duty cap).toNat]
  IO.FS.withFile "menus.csv" .write fun file => do
    for a in [:8] do
      for b in [:8] do
        for c in [:8] do
          Probe.emit file [a,b,c,(Probe.pairs a b c).toNat,(Probe.triple a b c).toNat]
  IO.FS.withFile "deadlines.csv" .write fun file => do
    for k in [:10] do
      for r in [:4] do
        for t in [:10] do
          for m in [:4] do
            Probe.emit file [k,r,t,m,(Probe.price k r t m).toNat]
  IO.FS.withFile "rates.csv" .write fun file => do
    for n in [:65] do
      Probe.emit file [n,CutsAndRates.elapsed id n,CutsAndRates.elapsed (fun _ => 0) n]
