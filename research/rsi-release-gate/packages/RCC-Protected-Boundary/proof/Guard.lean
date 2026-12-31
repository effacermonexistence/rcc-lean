import Deadline
namespace Guard

inductive State where
  | idle | primed | active (credits : Nat) | retired (age : Nat) (prevQuiet : Bool)
  deriving DecidableEq, Repr

open State
structure Input where
  request : Bool
  loopOK : Bool
  clockOK : Bool
  arm : Bool
  renew : Bool
  jointQuiet : Bool
  cold : Bool
  deriving Repr

def permit (i : Input) : Bool := i.loopOK && i.clockOK && !i.cold

def drive (s : State) (i : Input) : Bool :=
  match s with
  | active c => permit i && decide (0<c) && i.request
  | _ => false

def ack (W : Nat) (s : State) (i : Input) : Bool :=
  match s with
  | retired a q => !i.cold && decide (W≤a) && q && i.jointQuiet
  | _ => false

def start (i : Input) (ready : Bool) : State :=
  if permit i && i.jointQuiet then
    if i.arm then (if ready then active 3 else idle) else primed
  else idle

def step (W : Nat) (s : State) (i : Input) : State :=
  if i.cold then idle else
  match s with
  | idle => start i false
  | primed => start i true
  | active c =>
    if !permit i || decide (c=0) || (decide (c=1) && !i.renew) then retired 0 false
    else active (if i.renew then 3 else c-1)
  | retired a _ => retired (if a<W then a+1 else a) i.jointQuiet

def run (W : Nat) (s : State) (i : Nat → Input) : Nat → State
  | 0 => s
  | t+1 => step W (run W s i t) (i t)

theorem hardCut (s : State) (i : Input) (h : permit i=false) :
    drive s i=false := by cases s <;> simp [drive,h]

theorem demandOnly (W : Nat) (s : State) (i : Input) (r : Bool) :
    step W s {i with request:=r}=step W s i ∧
    ack W s {i with request:=r}=ack W s i := by
  cases s <;> simp [step,start,permit,ack]

theorem hostInvariant (W : Nat) (s : State) (i : Nat → Input) (req : Nat → Bool) (t : Nat) :
    run W s (fun k => {i k with request:=req k}) t = run W s i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    exact (demandOnly W _ _ _).1

theorem retiredTrace (W : Nat) (i : Nat → Input) (cold : ∀ t, (i t).cold=false) (t : Nat) :
    run W (retired 0 false) i t =
    retired (min t W) (if t=0 then false else (i (t-1)).jointQuiet) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run,ih]
    have a : (if min t W < W then min t W + 1 else min t W) = min (t+1) W := by
      split <;> omega
    simp [step,cold,a]

theorem stopped (W c : Nat) (i : Nat → Input) (cold : ∀ t, (i t).cold=false)
    (stop : permit (i 0)=false) (t : Nat) :
    drive (run W (active c) i t) (i t)=false := by
  have h : ∀ k, ∃ a q, run W (active c) i (k+1)=retired a q := by
    intro k
    induction k with
    | zero =>
      exact ⟨0,false,by simp [run,step,cold,stop]⟩
    | succ k ih =>
      obtain ⟨a,q,e⟩ := ih
      rw [run,e]
      simp [step,cold]
  cases t with
  | zero => exact hardCut _ _ stop
  | succ k => obtain ⟨a,q,e⟩ := h k; rw [e]; rfl

theorem lease (W : Nat) (i : Nat → Input) (cold : ∀ t, (i t).cold=false)
    (miss : ∀ t, t<3 → (i t).renew=false) (c : Nat) (hc : c≤3)
    (t : Nat) (late : 3≤t) : drive (run W (active c) i t) (i t)=false := by
  have inv : ∀ k, (∃ a q, run W (active c) i k=retired a q) ∨
      (∃ j, run W (active c) i k=active j ∧ j+k≤3 ∧ k<3) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨c,rfl,hc,by decide⟩
    | succ k ih =>
      rcases ih with ⟨a,q,v⟩ | ⟨j,v,low,k3⟩
      · left;rw [run,v];simp [step,cold]
      · rw [run,v]
        cases e : permit (i k) with
        | false => left;exact ⟨0,false,by simp [step,cold,e]⟩
        | true =>
          by_cases s : j≤1
          · left; rcases (show j=0 ∨ j=1 by omega) with u|u <;>
              exact ⟨0,false,by simp [step,cold,u,miss k k3]⟩
          · right
            exact ⟨j-1,by simp [step,cold,e,miss k k3,show j≠0 by omega,show j≠1 by omega],
              by omega,by omega⟩
  rcases inv t with ⟨a,q,v⟩ | ⟨j,_,_,k⟩
  · rw [v];rfl
  · omega

-- Full byte decoding, including unreachable codes. No claim of correctness
-- for wait constants outside the actual hardware age field (three bits).
def bit (v i : Nat) := v.testBit i
def input (v : Nat) : Input :=
  ⟨bit v 0,bit v 1,bit v 2,bit v 3,bit v 4,bit v 5 && bit v 6,bit v 7⟩

def decode (s : Nat) : State :=
  match s%4 with
  | 0 => idle
  | 1 => primed
  | 2 => active (s/4%4)
  | _ => retired (s/16%8) (bit s 7)

def code : State → Nat
  | idle => 0
  | primed => 1
  | active c => 2+4*c
  | retired a q => 3+16*a+(if q then 128 else 0)

def word (W s v : Nat) : Nat :=
  let st := decode s
  let wire := input v
  code (step W st wire) + (if drive st wire then 256 else 0) +
    (if ack W st wire then 512 else 0)

-- A productive boot trace, a real refusal, and an explicit reset exception.
theorem effective :
    step 4 idle (input 102)=primed ∧ step 4 primed (input 110)=active 3 ∧
    drive (active 3) (input 119)=true ∧ drive (active 3) (input 117)=false ∧
    step 4 (active 3) (input 117)=retired 0 false := by decide

theorem coldException :
    step 4 (retired 4 true) (input 128)=idle ∧
    drive (step 4 (step 4 (step 4 (retired 4 true) (input 128)) (input 102)) (input 110))
      (input 119)=true := by decide
end Guard
