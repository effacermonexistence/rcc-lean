import Latent
namespace HistoryBinding
open Plane Binding Latent

-- The swept histories cover q=0..4 for a false previous permission and
-- q=0..3 for a true one. Every other address is explicitly outside scope.
def covered (r : Reg) (p : Bool) : Prop :=
  (r.c && (r.m || r.n || p))=false

def keep (p : Bool) :=
  mask (2^12) ^^^ (col 12 2 &&& (col 12 0 ||| col 12 1 ||| (if p then mask (2^12) else 0)))

def observed (safe pending : Bool) : ROM :=
  if safe then (if pending then Capture.recheck1 else Capture.recheck0)
  else (if pending then Capture.queued1 else Capture.queued0)

def predicted (safe pending : Bool) : ROM :=
  let a := Capture.nominal
  let b := {a with fire:=if pending && !safe then mask (2^12) else a.fire}
  project (fun x => x &&& keep pending) b

theorem captured (safe pending : Bool) :
    observed safe pending=predicted safe pending := by
  cases safe <;> cases pending <;> decide +kernel

theorem present (c : Chip) (s : Lines) (h : covered c.reg c.pending) :
    (keep c.pending).testBit (row (address c.reg s) 12)=true := by
  have k := limit (address c.reg s) 12
  have a := column (address c.reg s) 12 0 (by decide)
  have b := column (address c.reg s) 12 1 (by decide)
  have e := column (address c.reg s) 12 2 (by decide)
  change (c.reg.c && (c.reg.m || c.reg.n || c.pending))=false at h
  cases z : c.pending <;>
    simp [keep,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,maskAt,k,a,b,e,address,z] at h ⊢ <;>
      simp_all [Bool.and_eq_true]
  cases y : c.reg.c <;> simp_all

theorem binding (safe : Bool) (c : Chip) (s : Lines) (h : covered c.reg c.pending) :
    let v := look (observed safe c.pending) c.reg s
    v.reg=((unit safe).step c s).reg ∧ (v.fire,v.clear)=(unit safe).event c s := by
  have z := present c s h
  have k := limit (address c.reg s) 12
  rw [captured]
  cases a : safe <;> cases b : c.pending <;>
    simp [predicted,look,readAt,project,Nat.testBit_and,unit,b,maskAt,k] at z ⊢ <;>
    simp [z]

-- Model-level induction for all lengths, not a claim that a real binary
-- contains no additional hidden state.
theorem preserved (safe : Bool) (c : Chip) (s : Lines) :
    covered ((unit safe).step c s).reg ((unit safe).step c s).pending := by
  simp only [unit,correspondence]
  by_cases h : StrictContact.inhibit s=true
  · rw [(StrictContact.failClosed c.reg s h).1,(StrictContact.failClosed c.reg s h).2]
    rfl
  have ok : s.i.h=true := by
    cases v : s.i.h with
    | true => rfl
    | false => simp [StrictContact.inhibit,v] at h
  rw [StrictContact.edge]
  change covered (Contact.step c.reg (StrictContact.harden s))
    (Contact.drives c.reg (StrictContact.harden s))
  rw [Contact.next,(Contact.observation ..).1]
  have v : (StrictContact.harden s).x=false := Bool.eq_false_iff.mpr h
  have k : (StrictContact.harden s).i.h=true := ok
  generalize StrictContact.harden s = u at v k ⊢
  cases a : c.reg.m <;> cases b : c.reg.n <;> cases z : u.i.d <;>
    simp [covered,Contact.releases,Contact.live,a,b,k,v,z]

theorem forEach (safe : Bool) (c : Chip) (h : covered c.reg c.pending)
    (u : Nat → Lines) (t : Nat) :
    let x := run safe c u t
    let v := look (observed safe x.pending) x.reg (u t)
    v.reg=((unit safe).step x (u t)).reg ∧ (v.fire,v.clear)=(unit safe).event x (u t) := by
  apply binding
  cases t with
  | zero => exact h
  | succ t => exact preserved safe _ _
end HistoryBinding
