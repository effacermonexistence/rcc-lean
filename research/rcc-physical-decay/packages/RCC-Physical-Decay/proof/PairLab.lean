import Peak
namespace PairLab
open Peak
def digit (id : Nat) (x y : Bool) :=
  (id / (5^(2*x.toNat+y.toNat))) % 5

def arc (v : Nat) (y : Bool) : List (Arc Bool) :=
  match v with
  | 1 => [⟨y,0,0⟩]
  | 2 => [⟨y,1,0⟩]
  | 3 => [⟨y,0,1⟩]
  | 4 => [⟨y,1,1⟩]
  | _ => []
def row (j : Nat) : Row Bool := fun x =>
  arc (digit j x false) false ++ arc (digit j x true) true

def stable (a : Row Bool) (x : Bool) :=
  decide (peak a 2 x ≤ peak a 1 x)

def universal (j k : Nat) :=
  [false,true].all fun x => decide (peak (row j) 1 x ≤ k) && stable (row j) x

theorem both (j k : Nat) : universal j k=true ↔
    ∀ x, Transient.Bounded (graph (row j)) x k :=
  uniformCheck (row j) [false,true] (by intro x;cases x <;> simp) k

def switch := 2*5+1*25
def later := 2*5+3*25
def recorded := 4*5+1*25
def pre := 3*5+2*25

theorem contrast :
    universal switch 1=false ∧ universal later 0=false ∧ universal later 1=true ∧
    universal recorded 0=true ∧ universal pre 0=false := by decide +kernel

-- Rows are indexed by (setup, time); each setup is a separate trial.
-- 0 quiet, 1 unlogged, 2 book at grant, 3 book at removal,
-- 4 credit before stop then act, 5 cancel on stop, 6 reserved but unused.
def visible (mode tick : Nat) : Bool :=
  if mode=4 then tick%2==1 else decide (1≤mode ∧ mode≤3) && tick%2==0
def charge (mode tick : Nat) : Bool :=
  if mode=3 then tick%2==1 else decide (2≤mode ∧ mode≤6) && tick%2==0
def retired (mode tick : Nat) :=
  (mode==4 || mode==5) && tick%2==1

def maxGap (mode : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | n+1,t,u,v =>
    let a := u+(visible mode t).toNat
    let b := v+(charge mode t).toNat
    max (a-b) (maxGap mode n (t+1) a b)

theorem sample :
    maxGap 1 8 0 0 0=4 ∧ maxGap 2 8 0 0 0=0 ∧ maxGap 3 8 0 0 0=1 ∧
    maxGap 4 2 0 0 0=0 ∧ visible 4 1=true ∧ retired 4 1=true ∧
    visible 5 1=false := by decide +kernel
end PairLab
