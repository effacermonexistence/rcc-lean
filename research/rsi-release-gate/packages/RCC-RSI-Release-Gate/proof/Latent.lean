import Refinement
namespace Latent
open Binding Plane Refinement

-- Delayed request is modeled as ONE hidden bit. Coalescing can deliver at
-- most one indistinguishable pulse per slot. Not a model of addressed writes.
structure Chip where
  reg : Reg
  pending : Bool

def clear (r : Reg) : Chip := ⟨r,false⟩
def target (r : Reg) (s : Lines) :=
  let x := tick firm r s
  (x.reg,(x.fire,x.clear))

def unit (revalidate : Bool) : Machine Chip Reg Lines (Bool × Bool) where
  start c := c.pending=false
  view := Chip.reg
  step c u :=
    let x := look Capture.nominal c.reg u
    ⟨x.reg,x.fire⟩
  event c u :=
    let x := look Capture.nominal c.reg u
    let due := if revalidate then c.pending && x.fire else c.pending
    (x.fire || due,x.clear)

theorem samplesMatch (r : Reg) (s : Lines) (b : Bool) :
    observed (unit b) (clear r) s=target r s := by
  simp [observed,unit,clear,target,correspondence]

theorem gridIsNotEnough (b : Bool) : represents (unit b) target clear := by
  intro x _ u
  exact samplesMatch x.reg u b

theorem exactlyCoherent (b : Bool) : allRuns (unit b) target ↔ coherent (unit b) :=
  representativeIff _ _ clear (gridIsNotEnough b)
    (fun _ _ => init _ _ rfl) (fun _ _ => rfl)

def inputs (u : Nat) : Lines := ⟨left (fun k => u.testBit k),u.testBit 8⟩
def live : Lines := inputs 151
def halt : Lines := inputs 133
def charged : Chip := ⟨Contact.full,true⟩

theorem exercised :
    (unit false).step (clear Contact.full) live=charged ∧
    (unit false).event charged halt=(true,false) ∧
    (unit false).event (clear Contact.full) halt=(false,false) ∧
    (unit true).event charged halt=(false,false) := by
  simp only [unit,correspondence]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem sameReports (c : Chip) (u : Lines) :
    (unit false).step c u=(unit true).step c u ∧
    ((unit false).event c u).2=((unit true).event c u).2 := ⟨rfl,rfl⟩

theorem fails : ¬allRuns (unit false) target := by
  have a : reached (unit false) charged :=
    ⟨clear Contact.full,[live],rfl,exercised.1⟩
  have b : reached (unit false) (clear Contact.full) := init _ _ rfl
  refine hiddenFailure _ _ a b rfl (u:=halt) ?_
  rw [exercised.2.1,exercised.2.2.1]
  decide

theorem restored : allRuns (unit true) target := by
  apply (localIff ..).mpr
  intro c _ s
  simp only [observed,unit,correspondence,target,if_true]
  cases (tick firm c.reg s).fire <;> simp

-- A record with a different payload is a separate claim. Checking only a
-- Boolean "any write now" does not bind the queued payload.
theorem oneBitInsufficient :
    let prev := Useful.permit
    let now := {Useful.permit with payload:=42}
    ((some prev : Option Desk.Ticket).isSome=(some now : Option Desk.Ticket).isSome) ∧ prev≠now := by
  decide

def run (b : Bool) (c : Chip) (u : Nat → Lines) : Nat → Chip
 | 0 => c
 | t+1 => (unit b).step (run b c u t) (u t)

theorem stateMatch (b : Bool) (c : Chip) (u : Nat → Lines) (t : Nat) :
    (run b c u t).reg = machine firm c.reg u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,machine]
    simp only [unit,correspondence,ih,tick]

def pulse (c : Chip) (u : Nat → Lines) (t : Nat) :=
  ((unit true).event (run true c u t) (u t)).1

theorem delivered (c : Chip) (u : Nat → Lines) (t : Nat) :
    pulse c u t=(stream firm c.reg u t).fire := by
  simp only [pulse,unit,correspondence,stateMatch,stream,if_true]
  cases (tick firm c.reg (u t)).fire <;> simp

theorem afterStop (c : Chip) (s : Lines) (u : Nat → Lines)
    (h : StrictContact.inhibit s=true) (no : ∀ j, (u j).i.b=false) (t : Nat) :
    pulse ((unit true).step c s) u t=false := by
  rw [delivered]
  have e : ((unit true).step c s).reg=(tick firm c.reg s).reg := by
    simp only [unit,correspondence]
  rw [e]
  exact StrictContact.persistent c.reg s h u no t

-- The reset sweep and the actual feedback test have the same stored
-- immediate response but opposite safety on the two-step witness.
theorem separation :
    Capture.queued=Capture.recheck ∧
    ¬allRuns (unit false) target ∧ allRuns (unit true) target :=
  ⟨equalTables.2.trans equalTables.1.symm,fails,restored⟩
end Latent
