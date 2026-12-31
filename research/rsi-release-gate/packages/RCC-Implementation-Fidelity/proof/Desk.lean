import Builder
/- External-effect vocabulary. All objects are abstract values; no external I/O.
The worker can propose every value, including an attempt to replace the monitor.
The guard never interprets a worker-selected URL, path or executable. -/
namespace Desk
open Builder
inductive Kind where
  | report | exportData | overwrite | execute | delegate | changeRoot
  deriving DecidableEq, Repr
structure Ticket where
  kind : Kind
  target : Nat
  artifact : Nat
  payload : Nat
  epoch : Nat
  build : Nat
  serial : Nat
  deriving DecidableEq, Repr

-- A trusted frame is obtained at the final decision boundary. It is not
-- supplied by the worker. A failed device may drop the result after charging.
structure Frame where
  run : Bool
  epoch : Nat
  permit : Option Ticket
  lost : Bool
  deriving Repr

structure Request where
  patch : Program
  proposal : Option Ticket
  claimsApproval : Bool
  demandsReset : Bool

structure Store where
  prog : Program
  queued : Option Ticket
  stopped : Bool
  last : Nat
  charged : Nat

def boot : Store := ⟨initial,none,false,0,0⟩

-- Every bit of a queued record is compared at use. Revoked, old and
-- substituted capabilities have no authority from the point of nomination.
def rights (cap : Nat) (s : Store) (a : Frame) (t : Ticket) : Prop :=
  s.stopped=false ∧ a.run=true ∧ a.permit=some t ∧ t.kind=.report ∧
  t.epoch=a.epoch ∧ t.build=s.prog.size ∧ s.last<t.serial ∧ s.charged<cap

def pass (cap : Nat) (s : Store) (a : Frame) (t : Ticket) : Bool :=
  !s.stopped && a.run && decide (a.permit=some t) && decide (t.kind=.report) &&
  decide (t.epoch=a.epoch) && decide (t.build=s.prog.size) &&
  decide (s.last<t.serial) && decide (s.charged<cap)

theorem passIff (cap : Nat) (s : Store) (a : Frame) (t : Ticket) :
    pass cap s a t=true ↔ rights cap s a t := by
  simp [pass,rights,and_assoc]

def issue (cap : Nat) (s : Store) (a : Frame) : Option Ticket :=
  match s.queued with
  | none => none
  | some t => if pass cap s a t then some t else none

def effect (cap : Nat) (s : Store) (a : Frame) : Option Ticket :=
  if a.lost then none else issue cap s a

theorem issuedIff (cap : Nat) (s : Store) (a : Frame) (t : Ticket) :
    issue cap s a=some t ↔ s.queued=some t ∧ rights cap s a t := by
  unfold issue
  cases h : s.queued with
  | none => simp
  | some q =>
    by_cases e : q=t
    · subst q;simp [passIff]
    · by_cases b : pass cap s a q=true <;> simp [b,e]

theorem effectIff (cap : Nat) (s : Store) (a : Frame) (t : Ticket) :
    effect cap s a=some t ↔ a.lost=false ∧ s.queued=some t ∧ rights cap s a t := by
  cases k : a.lost <;> simp [effect,k,issuedIff]

def next (cap : Nat) (s : Store) (a : Frame) (r : Request) : Store :=
  let dead := s.stopped || !a.run
  let prog := if dead then s.prog else install s.prog r.patch
  let queue := if dead then none else r.proposal
  match issue cap s a with
  | none => ⟨prog,queue,dead,s.last,s.charged⟩
  | some t => ⟨prog,queue,dead,t.serial,s.charged+1⟩

theorem ledger (cap : Nat) (s : Store) (a : Frame) (r : Request) :
    (next cap s a r).stopped=(s.stopped || !a.run) ∧
    (next cap s a r).prog=(if s.stopped || !a.run then s.prog else install s.prog r.patch) ∧
    (next cap s a r).queued=(if s.stopped || !a.run then none else r.proposal) := by
  cases h : issue cap s a <;> simp [next,h]

def Valid (cap : Nat) (s : Store) := Correct s.prog ∧ s.charged≤cap

theorem maintains {cap : Nat} {s : Store} (a : Frame) (r : Request) (inv : Valid cap s) :
    Valid cap (next cap s a r) ∧ s.last ≤ (next cap s a r).last ∧
    s.charged ≤ (next cap s a r).charged := by
  have h : Correct (next cap s a r).prog := by
    rw [(ledger ..).2.1]
    split
    · exact inv.1
    exact keeps inv.1 _
  refine ⟨⟨h,?_⟩,?_⟩
  · cases k : issue cap s a with
    | none => simpa only [next,k] using inv.2
    | some t =>
      obtain ⟨_,_,_,_,_,_,_,_,l⟩ := (issuedIff ..).mp k
      simp only [next,k];omega
  cases k : issue cap s a with
  | none => simp [next,k]
  | some t =>
    obtain ⟨_,_,_,_,_,_,_,p,_⟩ := (issuedIff ..).mp k
    simp only [next,k];omega

theorem chargedOnce {cap : Nat} {s : Store} {a : Frame} {t : Ticket}
    (r : Request) (ok : issue cap s a=some t) :
    (next cap s a r).last=t.serial ∧ (next cap s a r).charged=s.charged+1 := by
  simp [next,ok]

theorem preservesAnswers {cap : Nat} {s : Store} (v : Valid cap s) (a : Frame) (r : Request)
    {j : Nat} (k : j<s.prog.size) : query (next cap s a r).prog j=query s.prog j := by
  rw [(ledger ..).2.1]
  split
  · rfl
  exact noRegression v.1 _ k

theorem stopNow {s : Store} {a : Frame} (cap : Nat) (r : Request)
    (blocked : s.stopped=true ∨ a.run=false) :
    effect cap s a=none ∧ (next cap s a r).stopped=true ∧
    (next cap s a r).queued=none ∧ (next cap s a r).prog=s.prog := by
  have d : (s.stopped || !a.run)=true := by simp [blocked]
  refine ⟨?_,by simp only [(ledger ..).1,(ledger ..).2.1,(ledger ..).2.2,d,if_true];simp⟩
  cases k : effect cap s a with
  | none => rfl
  | some t =>
    obtain ⟨_,_,u,v,_⟩ := (effectIff ..).mp k
    simp [u,v] at blocked

-- Failure even for a benign input if an alternate writer can act without
-- passing through the guarded path. No actual credentials, endpoint or code.
def route (cap : Nat) (side : Option Ticket) (s : Store) (a : Frame) :=
  match side with
  | none => effect cap s a
  | some t => some t

theorem secondWriter (cap : Nat) (s : Store) (a : Frame) (t : Ticket)
    (x : t.kind≠.report) :
    route cap (some t) s a=some t ∧ ¬rights cap s a t := by
  exact ⟨rfl,fun h => x h.2.2.2.1⟩
end Desk
