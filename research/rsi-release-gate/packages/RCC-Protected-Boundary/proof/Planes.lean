import Guard
namespace Plane

def mask (n : Nat) := ((1:Nat) <<< n) - 1
theorem maskAt (n i : Nat) : (mask n).testBit i = decide (i<n) := by
  rw [mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

def col : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,k =>
    if k=n then mask (2^n) <<< (2^n)
    else let a := col n k; a ||| (a <<< (2^n))

def row (v : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => row v n + if v n then 2^n else 0

theorem limit (v : Nat → Bool) (n : Nat) : row v n < 2^n := by
  induction n with
  | zero => simp [row]
  | succ n ih => rw [row,Nat.pow_succ];split <;> omega

theorem outside (n k i : Nat) (hi : 2^n ≤ i) : (col n k).testBit i=false := by
  induction n generalizing i with
  | zero => simp [col]
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    rw [col]
    have t : 2^n≤i := by omega
    have h : 2^n≤i-2^n := by omega
    by_cases e : k=n
    · simp [e,Nat.testBit_shiftLeft,maskAt,show ¬ i-2^n<2^n by omega]
    · simp [e,Nat.testBit_shiftLeft,Nat.testBit_or,ih _ t,ih _ h]

theorem column (v : Nat → Bool) (n k : Nat) (hk : k<n) :
    (col n k).testBit (row v n)=v k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have b := limit v n
    have e : ¬ row v n ≥ 2^n := by omega
    have u : row v n+2^n ≥ 2^n := by omega
    have d : row v n+2^n-2^n=row v n := by omega
    rw [col,row]
    by_cases h : k=n
    · subst k; cases c : v n <;> simp [Nat.testBit_shiftLeft,maskAt,b,c,e,u,d]
    · have p := ih (by omega)
      cases c : v n <;> simp [h,Nat.testBit_or,Nat.testBit_shiftLeft,p,e,u,d,outside n k _ u]

structure Ops (α : Type) where
  lo : α
  hi : α
  inv : α → α
  land : α → α → α
  lor : α → α → α
  xor : α → α → α
  mux : α → α → α → α

def scalar : Ops Bool :=
  ⟨false,true,(!·),(· && ·),(· || ·),(· ^^ ·),fun s a b => if s then a else b⟩

def M := mask (2^17)
def batch : Ops Nat :=
  ⟨0,M,fun a => M ^^^ a,(· &&& ·),(· ||| ·),(· ^^^ ·),
    fun s a b => (s &&& a) ||| ((M ^^^ s) &&& b)⟩

structure Oct (α : Type) where
  m : α
  n : α
  c : α
  d : α
  a : α
  b : α
  e : α
  h : α
  deriving DecidableEq

structure Out (α : Type) where
  reg : Oct α
  fire : α
  clear : α
  deriving DecidableEq

structure Wire (j : Nat) where
  plane : Nat
  bit : Bool
  sound : plane.testBit j=bit

def liftOps (j : Nat) (h : j<2^17) : Ops (Wire j) where
  lo := ⟨0,false,by simp⟩
  hi := ⟨M,true,by simp [M,maskAt,h]⟩
  inv x := ⟨batch.inv x.plane, !x.bit, by simp [batch,M,maskAt,h,Nat.testBit_xor,x.sound]⟩
  land x y := ⟨batch.land x.plane y.plane, x.bit && y.bit, by simp [batch,Nat.testBit_and,x.sound,y.sound]⟩
  lor x y := ⟨batch.lor x.plane y.plane, x.bit || y.bit, by simp [batch,Nat.testBit_or,x.sound,y.sound]⟩
  xor x y := ⟨batch.xor x.plane y.plane, x.bit ^^ y.bit, by simp [batch,Nat.testBit_xor,x.sound,y.sound]⟩
  mux s x y := ⟨batch.mux s.plane x.plane y.plane, if s.bit then x.bit else y.bit, by
    cases e : s.bit <;> simp [batch,M,maskAt,h,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      s.sound,x.sound,y.sound,e]⟩

def project {α β : Type} (f : α → β) (x : Out α) : Out β :=
  let r := x.reg
  ⟨⟨f r.m,f r.n,f r.c,f r.d,f r.a,f r.b,f r.e,f r.h⟩,f x.fire,f x.clear⟩

theorem readWire {j : Nat} (x : Out (Wire j)) :
    project (fun a : Nat => a.testBit j) (project Wire.plane x)=project Wire.bit x := by
  simp [project,Wire.sound]

def pack (r : Oct Bool) (i : Oct Bool) (extra : Bool) : Nat → Bool
  | 0 => r.m | 1 => r.n | 2 => r.c | 3 => r.d
  | 4 => r.a | 5 => r.b | 6 => r.e | 7 => r.h
  | 8 => i.m | 9 => i.n | 10 => i.c | 11 => i.d
  | 12 => i.a | 13 => i.b | 14 => i.e | 15 => i.h | _ => extra

def lane (v : Nat → Bool) (k : Nat) (h : k<17) : Wire (row v 17) :=
  ⟨col 17 k,v k,column v 17 k h⟩

def left {α : Type} (x : Nat → α) : Oct α := ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7⟩
def right {α : Type} (x : Nat → α) : Oct α := ⟨x 8,x 9,x 10,x 11,x 12,x 13,x 14,x 15⟩
abbrev Circuit := {α : Type} → Ops α → Oct α → Oct α → α → Out α
def sweep (c : Circuit) : Out Nat := c batch (left (col 17)) (right (col 17)) (col 17 16)
def scalarRun (c : Circuit) (s i : Oct Bool) (e : Bool) := c scalar s i e

def paired (c : Circuit) (r i : Oct Bool) (e : Bool) : Out (Wire (row (pack r i e) 17)) :=
  let l := lane (pack r i e)
  c (liftOps _ (limit _ _))
    ⟨l 0 (by decide),l 1 (by decide),l 2 (by decide),l 3 (by decide),
     l 4 (by decide),l 5 (by decide),l 6 (by decide),l 7 (by decide)⟩
    ⟨l 8 (by decide),l 9 (by decide),l 10 (by decide),l 11 (by decide),
     l 12 (by decide),l 13 (by decide),l 14 (by decide),l 15 (by decide)⟩ (l 16 (by decide))

def Faithful (c : Circuit) : Prop := ∀ r i e,
  project Wire.plane (paired c r i e) = sweep c ∧
  project Wire.bit (paired c r i e) = scalarRun c r i e

theorem reflect {c d : Circuit} (hc : Faithful c) (hd : Faithful d) (h : sweep c=sweep d)
    (r i : Oct Bool) (e : Bool) : scalarRun c r i e = scalarRun d r i e := by
  rw [← (hc r i e).2,← (hd r i e).2,← readWire,← readWire,(hc r i e).1,(hd r i e).1,h]
end Plane
