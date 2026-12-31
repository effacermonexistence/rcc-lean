import Net
import Triplet
namespace Plane
open Guard
structure Lines where
  i : Oct Bool
  x : Bool

def toInput (h : Bool) (l : Lines) := wire h l.i l.x
def tick (c : Circuit) (r : Oct Bool) (l : Lines) := scalarRun c r l.i l.x

def machine (c : Circuit) (init : Oct Bool) (l : Nat → Lines) : Nat → Oct Bool
 | 0 => init
 | n+1 => (tick c (machine c init l n) (l n)).reg

def stream (c : Circuit) (init : Oct Bool) (l : Nat → Lines) (t : Nat) :=
  tick c (machine c init l t) (l t)

def Equivalent (c : Circuit) (w h : Bool) : Prop :=
  ∀ init l t,
    let r := run (delay w) (view init) (fun n => toInput h (l n)) t
    let u := toInput h (l t)
    view (machine c init l t) = r ∧
    (stream c init l t).fire = drive r u ∧
    (stream c init l t).clear = ack (delay w) r u

theorem sequence {c : Circuit} {w h : Bool} (one : Matches c w h) : Equivalent c w h := by
  intro init l t
  have st : ∀ n, view (machine c init l n)=
      run (delay w) (view init) (fun j => toInput h (l j)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [machine,run,←ih]
      unfold tick
      rw [one]
      exact (refMeaning w h _ _ _).1
  refine ⟨st t,?_⟩
  dsimp only
  rw [←st t]
  unfold stream tick
  rw [one]
  exact (refMeaning w h _ _ _).2

theorem allFour :
    Equivalent pair4 false false ∧ Equivalent pair5 true false ∧
    Equivalent tri4 false true ∧ Equivalent tri5 true true :=
  ⟨sequence pair4One,sequence pair5One,sequence tri4One,sequence tri5One⟩

-- Carry the actual retired suffix into the synthesized three-channel instance.
def retiredWord : Oct Bool := ⟨true,true,false,false,false,false,false,false⟩
def feedback (base : Nat → Input) (z : Window.Feed) (t : Nat) : Lines :=
  let i := base t
  ⟨⟨i.request,i.loopOK,i.clockOK,i.arm,i.renew,z t 0,z t 1,false⟩,z t 2⟩

theorem wireLink (base : Nat → Input) (z : Window.Feed) :
    (fun t => toInput true (feedback base z t))=Triplet.bus base z := by
  funext t
  simp [toInput,feedback,wire,quiet,Triplet.bus,Triplet.gateEquation,scalar,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

def circuitAck (w : Bool) (base : Nat → Input) : Window.Policy :=
  fun t z => (stream (if w then tri5 else tri4) retiredWord (feedback base z) t).clear

theorem tripletLink (w : Bool) (base : Nat → Input) :
    circuitAck w base=Triplet.controller (delay w) base := by
  funext t z
  have e : Equivalent (if w then tri5 else tri4) w true := by
    cases w
    · exact allFour.2.2.1
    · exact allFour.2.2.2
  have q := (e retiredWord (feedback base z) t).2.2
  rw [wireLink base z] at q
  have y := congrFun (wireLink base z) t
  rw [y] at q
  exact q

theorem synthesizedOptimal (base : Nat → Input) :
    Window.Causal 3 (circuitAck true base) ∧
    Window.Sound 3 4 1 1 Window.mixed (circuitAck true base) ∧
    Window.Responsive 3 4 1 1 Window.mixed 5 (circuitAck true base) ∧
    ¬ Window.Sound 3 4 1 1 Window.mixed (circuitAck false base) := by
  rw [tripletLink true base,tripletLink false base]
  exact ⟨Triplet.pastOnly 5 base,Triplet.safe base,Triplet.responsive base,Triplet.notSound base⟩
end Plane
