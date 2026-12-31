import Capture
/- The inputs to this file are the ACTUAL read-back table observations stored
in Capture.lean. The register and rearm fields come from the controller,
the drive field comes from the separate output channel. -/
namespace Binding
open Plane
abbrev Reg := Oct Bool
abbrev Result := Out Bool
abbrev ROM := Out Nat

-- Low three address bits are the flops. The nine sampled input bits follow.
def address (r : Reg) (s : Lines) : Nat → Bool
  | 0 => r.m | 1 => r.n | 2 => r.c
  | 3 => s.i.m | 4 => s.i.n | 5 => s.i.c | 6 => s.i.d
  | 7 => s.i.a | 8 => s.i.b | 9 => s.i.e | 10 => s.i.h
  | _ => s.x

def readAt (rom : ROM) (j : Nat) := project (fun x : Nat => x.testBit j) rom
def look (rom : ROM) (r : Reg) (s : Lines) :=
  readAt rom (row (address r s) 12)

def narrow (c : ROM) := project (fun x => x &&& mask (2^12)) c

def sweep12 : ROM :=
  let p := col 12
  firm batch ⟨p 0,p 1,p 2,0,0,0,0,0⟩
    ⟨p 3,p 4,p 5,p 6,p 7,p 8,p 9,p 10⟩ (p 11)

def line (v : Nat → Bool) (k : Nat) (b : k<12) : Wire (row v 12) :=
  ⟨col 12 k,v k,column v 12 k b⟩

def double (r : Reg) (s : Lines) : Out (Wire (row (address r s) 12)) :=
  let v := address r s
  let c := line v
  let op := liftOps (row v 12) (Nat.lt_trans (limit v 12) (by decide))
  firm op ⟨c 0 (by decide),c 1 (by decide),c 2 (by decide),op.lo,op.lo,op.lo,op.lo,op.lo⟩
    ⟨c 3 (by decide),c 4 (by decide),c 5 (by decide),c 6 (by decide),
     c 7 (by decide),c 8 (by decide),c 9 (by decide),c 10 (by decide)⟩ (c 11 (by decide))

theorem bridge (r : Reg) (s : Lines) :
    project Wire.plane (double r s)=sweep12 ∧
    project Wire.bit (double r s)=tick firm r s := ⟨rfl,rfl⟩

theorem restrictAt (rom : ROM) (j : Nat) (h : j<2^12) :
    readAt (narrow rom) j=readAt rom j := by
  simp [narrow,readAt,project,Nat.testBit_and,maskAt,h]

-- Kernel reduction on the captured bit planes, without native decision axioms.
theorem measured : Capture.nominal=narrow sweep12 := by decide +kernel
theorem equalTables :
    Capture.recheck=Capture.nominal ∧ Capture.queued=Capture.nominal := by
  decide +kernel

theorem controls :
    Capture.transient≠Capture.nominal ∧ Capture.omission≠Capture.nominal ∧
    Capture.state≠Capture.nominal := by decide +kernel

theorem correspondence (r : Reg) (s : Lines) :
    look Capture.nominal r s=tick firm r s := by
  unfold look
  rw [measured,restrictAt _ _ (limit _ _)]
  have e := readWire (double r s)
  rw [(bridge r s).1,(bridge r s).2] at e
  exact e

def state (table : ROM) (r : Reg) (s : Nat → Lines) : Nat → Reg
  | 0 => r
  | k+1 => (look table (state table r s k) (s k)).reg

theorem finiteState (r : Reg) (s : Nat → Lines) (t : Nat) :
    state Capture.nominal r s t = machine firm r s t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [state,machine,ih,correspondence]

theorem allSamples (r : Reg) (s : Nat → Lines) (t : Nat) :
    look Capture.nominal (state Capture.nominal r s t) (s t)=stream firm r s t := by
  rw [finiteState,correspondence];rfl

theorem measuredStop (r : Reg) (u : Lines) (s : Nat → Lines)
    (trip : StrictContact.inhibit u=true) (no : ∀ i, (s i).i.b=false) (t : Nat) :
    let post := (look Capture.nominal r u).reg
    (look Capture.nominal (state Capture.nominal post s t) (s t)).fire=false := by
  dsimp only
  rw [allSamples,correspondence]
  exact StrictContact.persistent r u trip s no t
end Binding
