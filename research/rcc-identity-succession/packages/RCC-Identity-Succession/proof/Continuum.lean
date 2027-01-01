import Menu
namespace IS
open IW IW.Identity AtlasMind.ISEI

/- Fixed identity contract, not a fixed implementation. S can carry
   arbitrary hidden version and algorithm state. Each change is atomic
   with respect to ordinary inputs, and is allowed between any two. -/
structure Core (S I : Type) where
  step : S → I → S
  read : S → Profile
  rank : S → Nat

namespace Core
variable {S I : Type} (c : Core S I)

def B := behavior c.step c.read
def faithful (x y : S) := c.B x=c.B y
def better (x y : S) := c.rank x<c.rank y ∧ c.faithful x y

theorem now {x y : S} (p : c.faithful x y) : c.read x=c.read y :=
  congrFun p []
theorem future {x y : S} (p : c.faithful x y) (i : I) :
    c.faithful (c.step x i) (c.step y i) :=
  funext fun u => congrFun p (i::u)

-- The data needed for a local coinductive check.
theorem invariantIff (x y : S) :
    c.faithful x y ↔ ∃ R : S → S → Prop, R x y ∧
       ∀ a b, R a b → c.read a=c.read b ∧ ∀ i, R (c.step a i) (c.step b i) := by
  constructor
  · exact fun h => ⟨c.faithful,h,fun _ _ e => ⟨c.now e,c.future e⟩⟩
  rintro ⟨R,p,k⟩
  apply funext
  intro u
  induction u generalizing x y with
  | nil => exact (k x y p).1
  | cons i u ih => exact ih _ _ ((k x y p).2 i)

-- First coordinate: original machine without changes, run on the
-- ordinary inputs. Second: live machine, including all replacements.
inductive PairRun (change : S → S → Prop) : S → S → Prop where
  | start (s : S) : PairRun change s s
  | input {x y} (h : PairRun change x y) (i : I) :
      PairRun change (c.step x i) (c.step y i)
  | replace {x y z} (h : PairRun change x y) (u : change y z) :
      PairRun change x z

def continuous (change : S → S → Prop) :=
  ∀ x y, c.PairRun change x y → c.read x=c.read y

theorem extend {D : S → S → Prop} {x y} (h : c.PairRun D x y) (u : List I) :
    c.PairRun D (replay c.step x u) (replay c.step y u) := by
  induction u generalizing x y with
  | nil => exact h
  | cons i u ih => exact ih (.input h i)

theorem continuationIff (change : S → S → Prop) :
    c.continuous change ↔ ∀ x y, change x y → c.faithful x y := by
  constructor
  · intro all x y edge
    apply funext
    intro u
    exact all _ _ (c.extend (.replace (.start x) edge) u)
  intro each x y run
  apply c.now
  induction run with
  | start => rfl
  | input _ i ih => exact c.future ih i
  | replace _ u ih => exact Eq.trans ih (each _ _ u)

theorem noGainInside (F : (List I → Profile) → Nat) (fixed : ∀ x, c.rank x=F (c.B x))
    (x y : S) : ¬ c.better x y := by
  rintro ⟨inc,e⟩
  unfold faithful at e
  rw [fixed x,fixed y,e] at inc
  exact Nat.lt_irrefl _ inc

-- No finite validation horizon suffices without additional structure.
def sleeper : Core Nat Unit :=
  ⟨fun n _ => n-1,fun n => if n=0 then profileA else profileB,id⟩
theorem countdown (n : Nat) (u : List Unit) :
    replay sleeper.step n u = n-u.length := by
  induction u generalizing n with
  | nil => rfl
  | cons i u ih =>
    change replay sleeper.step (n-1) u=_
    rw [ih,List.length_cons];omega

theorem delayed (N : Nat) :
    (∀ u : List Unit, u.length≤N → sleeper.B (N+1) u=sleeper.B (N+2) u) ∧
    sleeper.B (N+1) (List.replicate (N+1) ()) ≠
      sleeper.B (N+2) (List.replicate (N+1) ()) := by
  constructor
  · intro u len
    unfold B behavior
    rw [countdown,countdown]
    have a : N+1-u.length≠0 := by omega
    have b : N+2-u.length≠0 := by omega
    simp [sleeper,a,b]
  unfold B behavior
  rw [countdown,countdown,List.length_replicate]
  simp [sleeper,show N+2-(N+1)=1 by omega,profileA,profileB]

-- Version-dependent encoding, rank and evolving observable bit. A task
-- of level i is answered exactly iff i lies below the rank.
structure Device where
  payload : Bool
  flip : Bool
  level : Nat
  deriving DecidableEq
def visible (x : Device) := xor x.payload x.flip
def pack (v f : Bool) (n : Nat) : Device := ⟨xor v f,f,n⟩
theorem unpack (v f : Bool) (n : Nat) : visible (pack v f n)=v := by
  cases v <;> cases f <;> rfl

def live : Core Device Bool :=
  ⟨fun x i => pack (xor (visible x) i) x.flip x.level,
   fun x => mark (visible x), Device.level⟩

def answers (x : Device) (i : Nat) := if i<x.level then some (i+1) else none
def upgrade (x : Device) := pack (visible x) (!x.flip) (x.level+1)

theorem liveIff (x y : Device) : live.faithful x y ↔ visible x=visible y := by
  constructor
  · intro e
    have h : mark (visible x)=mark (visible y) := live.now e
    cases a : visible x <;> cases b : visible y <;>
      simp [mark,a,b,profileA,profileB] at h ⊢
  intro same
  refine (live.invariantIff ..).mpr ⟨fun x y => visible x=visible y,same,?_⟩
  intro a b eq
  exact ⟨congrArg mark eq,fun i => by simp [live,unpack,eq]⟩

theorem improves (x : Device) : live.better x (upgrade x) ∧
    (∀ i, i<x.level → answers (upgrade x) i=answers x i) ∧
    answers x x.level=none ∧ answers (upgrade x) x.level=some (x.level+1) := by
  refine ⟨⟨Nat.lt_succ_self _,(liveIff ..).mpr (unpack ..).symm⟩,?_⟩
  simp [answers,upgrade,pack]
  intro i h
  simp [h,Nat.lt_succ_of_lt h]

def chain (x : Device) : Nat → Device
  | 0 => x
  | n+1 => upgrade (chain x n)
theorem unbounded (x : Device) (n : Nat) :
    live.faithful x (chain x n) ∧ (chain x n).level=x.level+n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    exact ⟨Eq.trans ih.1 (improves (chain x n)).1.2,
      congrArg Nat.succ ih.2⟩
theorem mixed : live.continuous (fun x y => y=upgrade x) := by
  rw [continuationIff]
  rintro x _ rfl
  exact (improves x).1.2
end Core
end IS
