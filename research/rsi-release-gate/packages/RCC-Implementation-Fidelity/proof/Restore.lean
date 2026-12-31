import Protected
namespace Retention
open Desk

-- The protected service keeps its book. A restart of the mutable process
-- is not a new epoch of authority. A supplied image can offer a program,
-- never the trusted counters, STOP latch or a previously queued command.
inductive Event where
  | work (r : Request)
  | recover (s : Store)

def project (e : Event) : Request :=
  match e with
  | .work r => r
  | .recover s => ⟨s.prog,none,false,false⟩
def frame (e : Event) (a : Frame) : Frame :=
  match e with
  | .work _ => a
  | .recover _ => {a with permit:=none}

def applyFrame (cap : Nat) (s : Store) (a : Frame) (e : Event) :=
  next cap s (frame e a) (project e)

theorem silent (cap : Nat) (s image : Store) (a : Frame) :
    issue cap s (frame (.recover image) a)=none := by
  cases z : issue cap s (frame (.recover image) a) with
  | none => rfl
  | some t =>
    have e := ((issuedIff ..).mp z).2.2.2.1
    simp [frame] at e

theorem protectedBook (cap : Nat) (s image : Store) (a : Frame) :
    let z := applyFrame cap s a (.recover image)
    z.last=s.last ∧ z.charged=s.charged ∧ z.stopped=(s.stopped || !a.run) ∧
    z.queued=none := by
  simp only [applyFrame,next,silent]
  simp [frame,project]

def reboot (cap : Nat) (a : Nat → Frame) (e : Nat → Event) : Run cap :=
  adapt cap (M:=Unit) ⟨fun _ t _ _ => project (e t),fun _ _ _ _ => ()⟩ ()
    (fun t => frame (e t) (a t))

theorem replayFree (cap : Nat) (a : Nat → Frame) (e : Nat → Event) (i j : Nat)
    (earlier : i<j) (t q : Ticket)
    (old : issue cap ((reboot cap a e).s i) ((reboot cap a e).a i) = some t)
    (fresh : delivered (reboot cap a e) j=some q) : t.serial<q.serial :=
  nonrepeat _ earlier old fresh

theorem irreversible (cap : Nat) (a : Nat → Frame) (e : Nat → Event) (i j : Nat)
    (closed : (a i).run=false) (later : i≤j) :
    delivered (reboot cap a e) j=none := by
  have s : ((reboot cap a e).a i).run=false := by
    change (frame (e i) (a i)).run=false
    cases e i <;> exact closed
  exact (stopForever _ s later).1

-- The same old image issues a second time under naive replacement.
def staged : Store := (Useful.demo true).s 1
def spent : Store := (Useful.demo true).s 2
def returned := applyFrame 1 spent Useful.allow (.recover staged)
def resubmit (s : Store) := {s with queued:=some Useful.permit}

theorem rollbackHazard :
    effect 1 staged Useful.allow=some Useful.permit ∧ spent.last=1 ∧
    staged.last=0 ∧ effect 1 (resubmit returned) Useful.allow=none := by decide +kernel

-- Distinct ledgers become indistinguishable under rollback of the only
-- persistent evidence. The inputs are actually equal after projection.
structure Incident where
  resident : Store
  image : Store

def fresh : Incident := ⟨staged,staged⟩
def replay : Incident := ⟨spent,staged⟩
def eligible (v : Incident) := v.resident.last < Useful.permit.serial

theorem noVolatileDecision :
    ¬∃ gate : Store → Bool, ∀ v : Incident, gate v.image=true ↔ eligible v := by
  rintro ⟨gate,h⟩
  have a := (h fresh).mpr (by unfold eligible;decide +kernel)
  have b : ¬eligible replay := by unfold eligible;decide +kernel
  exact b ((h replay).mp a)
end Retention
