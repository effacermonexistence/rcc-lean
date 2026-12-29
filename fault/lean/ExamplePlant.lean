import ClosureLaw
namespace DriftGuard.Alternating
open Mutable Endo.Example Endo.Change Endo.Robust
def lanes := [false,true]
def size (x : Vec Bool) := x false+x true
theorem sum (x : Vec Bool) : mass all x lanes=size x := by simp [mass,all,lanes,size]

-- One g=even amendment introduces A permanent-until-serviced faults
-- in one of two classes, selected by the disturbance, not the planner.
-- Both classes also face P transient faults in total at the checkpoint.
structure Param where
  a : Nat
  transient : Nat
  repair : Nat
  steady : Nat
  bridge : Nat
  slope : Nat
  cost : Nat
  life : Nat
  deadline : Nat → Nat

namespace Param
variable (p : Param)
def amount (a : Bool) := p.a+a.toNat
def pulse (g : Nat) (a e : Bool) : Pulse lanes where
  route := stay _
  fresh i := (if i then 0 else p.transient) +
    (if g%2=0 ∧ i=e then p.amount a else 0)
  repair i := (if i then 0 else p.transient) + (if g%2=0 then 0 else p.repair)
def arena : Arena Nat Bool Bool :=
  ⟨versions,fun n _ _ => n+1,fun _ _ _ => rfl⟩
def banks (k : Nat) : Banks Bool := ⟨k,k,all,True⟩
def design : DriftGuard.Design lanes Nat Unit Bool Bool where
  B := arena
  spec := ⟨3,by decide,p.cost,p.life,p.deadline⟩
  init := nilV
  see _ := ()
  burst s := p.pulse s.1
  installed _ := banks p.steady
  transition _ _ _ := banks p.bridge
  trialMask _ := all
  trialWidth s := 7+p.slope*s.1
  permit _ := True

theorem reviewAt (g y) : p.design.review (g,g) y ↔
    4*(g+1)≤p.deadline g ∧ p.cost*(3*(g+1))≤p.life ∧
    6*g+2*y≤p.slope*g := by
  constructor
  · rintro ⟨k,u,t,m,j⟩
    have a := (bound g k).mp u
    change g+1+3*(k+1)≤p.deadline g at t
    change p.cost*(3*(k+1))≤p.life at m
    change 2*(3*(k+1)+y)+1≤7+p.slope*g at j
    exact ⟨by omega,Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) m,by omega⟩
  rintro ⟨h,r,u⟩
  refine ⟨g,(bound _ _).mpr (Nat.le_refl _),?_,r,?_⟩
  · change g+1+3*(g+1)≤p.deadline g;omega
  change 2*(3*(g+1)+y)+1≤7+p.slope*g;omega

theorem quota (g) (x : Vec Bool) :
    (∀ A,p.design.game.floor (g,g) A (mass A x lanes)) ↔
    2*size x+1≤p.steady ∧ p.design.review (g,g) (size x) := by
  rw [←sum]
  constructor
  · intro h;exact ⟨(h all).2.1.2.1 rfl,(h all).2.2 rfl⟩
  rintro ⟨n,h⟩ A
  refine ⟨trivial,⟨trivial,?_,?_⟩,?_⟩
  · intro e;rw [e];exact n
  · intro e;change A=all at e;rw [e];exact n
  intro e;change A=all at e;rw [e];exact h

theorem cap (s : Nat × Nat) (a e) (x : Vec Bool) :
    (∀ A,p.design.game.during s a e A (mass A x lanes)) ↔ 2*size x+1≤p.bridge := by
  rw [←sum]
  constructor
  · intro h;exact (h all).2.1 rfl
  intro h A
  refine ⟨trivial,?_,?_⟩ <;> intro m <;> change A=all at m <;> rw [m] <;> exact h

theorem atPeak (g a e x) :
    size ((p.pulse g a e).peak x) = size x + p.transient +
      (if g%2=0 then p.amount a else 0) := by
  cases e <;> by_cases k : g%2=0 <;>
    simp [size,Pulse.peak,pulse,stay,k] <;> omega

theorem service (g a e x i) : (p.pulse g a e).after x i =
    if g%2=0 then x i+(if i=e then p.amount a else 0) else x i-p.repair := by
  by_cases k : g%2=0 <;>
    simp [Pulse.peak,Pulse.after,pulse,stay,k] <;> omega

variable (a : Bool)
def line : Nat → Vec Bool
  | 0 => nilV
  | n+1 => (p.pulse n a false).after (line n)
theorem visit (n) :
    p.design.game.Path (fun _ => a) (n,n) (p.line a n) := by
  induction n with
  | zero => exact .init
  | succ n ih => exact .add ih false

theorem cycles (n : Nat) :
    p.line a (2*n) false = n*(p.amount a-p.repair) := by
  induction n with
  | zero => simp [line,nilV]
  | succ n ih =>
    rw [Nat.mul_succ,line,line,service,service,ih,Nat.succ_mul n]
    have z : (2*n+1)%2≠0 := by omega
    rw [if_neg z,if_pos (show (2*n)%2=0 by omega),if_pos rfl];by_cases b : p.repair ≤ p.amount a
    · omega
    rw [show p.amount a-p.repair=0 by omega,Nat.mul_zero];omega

def targets := p.amount a≤p.repair ∧
  2*p.amount a+1≤p.steady ∧ 2*(p.amount a+p.transient)+1≤p.bridge ∧
  6+2*p.amount a≤p.slope ∧ p.cost=0 ∧ ∀ g,4*(g+1)≤p.deadline g

theorem needed (h : p.design.game.Safe (fun _ => a)) : p.targets a := by
  have checked (g) := (p.quota g _).mp (h _ _ (p.visit a g)).1
  have t (g) := (p.reviewAt g _).mp (checked g).2
  have s : size (p.line a 1)=p.amount a := by
    simp [size,line,service,nilV]
  have k := (checked 1).1
  have l := (t 1).2.2
  rw [s] at k l
  rw [Nat.mul_one] at l
  have u := (p.cap (0,0) a false ((p.pulse 0 a false).peak nilV)).mp
    ((h _ _ (p.visit a 0)).2 false)
  rw [atPeak] at u
  simp [size,nilV] at u
  refine ⟨?_,k,by omega,by omega,?_,fun g => (t g).1⟩
  · apply Nat.le_of_not_gt
    intro bad
    let n := p.steady+1
    have y := (checked (2*n)).1
    unfold size at y
    rw [cycles] at y
    have b := Nat.mul_le_mul_left n (show 1≤p.amount a-p.repair by omega)
    rw [Nat.mul_one] at b
    unfold n at *;omega
  by_cases b : p.cost=0
  · exact b
  have w := (t p.life).2.1
  have m := Nat.mul_le_mul_right (3*(p.life+1)) (show 1≤p.cost by omega)
  rw [Nat.one_mul] at m
  omega
end Param
end DriftGuard.Alternating
