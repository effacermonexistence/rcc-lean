import Useful
/- Per-trace authority safety is not secrecy. We compare full *logical*
slot traces including absence. No physical timing or resource side channel
is included. The fixed release mode has a separate public schedule contract. -/
namespace Privacy
open Builder Desk Useful

theorem authorizationNotSecrecy :
    Contract (demo false) (outside false) ∧ Contract (demo true) (outside true) ∧
    (demo false).a=(demo true).a ∧ outside false 1≠outside true 1 := by
  refine ⟨(LastMile.endToEnd (pairValid (demo false)) (fun _ => true) 0).1,
    usefulAndSafe.1,rfl,?_⟩
  rw [output,output];decide

-- If a secret can choose between two observably distinct authorized outputs,
-- a universal noninterference claim over arbitrary choices is impossible.
theorem choiceIff {A O : Type} (showSlot : A → O) :
    (∀ choose : Bool → A, showSlot (choose true)=showSlot (choose false)) ↔
    (∀ a b, showSlot a=showSlot b) := by
  constructor
  · intro h a b
    exact h (fun k => if k then a else b)
  exact fun h c => h (c true) (c false)

structure Slot where
  frame : Frame
  key : Nat
  revision : Nat

def value (p : Program) (k : Nat) :=
  match query p k with
  | some answer => answer
  | none => k*k

-- This relies on the verified program invariant for any supplied answer.
-- A missing answer uses a public fallback, not the decision to suppress a slot.
theorem canonical {p : Program} (h : Correct p) (k : Nat) : value p k=k*k := by
  by_cases q : k<p.size
  · simp [value,query,q,h k q]
  simp [value,query,q]

def publicRecord (s : Slot) (t answer : Nat) : Ticket :=
  ⟨.report,3,s.key,answer,s.frame.epoch,s.revision,t+1⟩

def openAt (p : Nat → Slot) : Nat → Bool
  | 0 => (p 0).frame.run
  | t+1 => openAt p t && (p (t+1)).frame.run

-- The revision is the trusted interface revision, not the private mutable
-- worker version. Only the trusted public schedule determines whether to send.
def release (limit : Nat) (plan : Nat → Slot) (p : Program) (t : Nat) : Option Ticket :=
  let s := plan t
  let msg := publicRecord s t (value p s.key)
  if openAt plan t && decide (t<limit) && !s.frame.lost &&
    decide (s.frame.permit=some msg) then some msg else none

def publish {k : Nat} (limit : Nat) (plan : Nat → Slot) (z : Run k) (t : Nat) :=
  release limit plan (z.s t).prog t

theorem exactRelease {k : Nat} (z : Run k) (limit : Nat) (plan : Nat → Slot)
    (t : Nat) (ticket : Ticket) :
    publish limit plan z t=some ticket ↔
    openAt plan t=true ∧ t<limit ∧ (plan t).frame.lost=false ∧
    (plan t).frame.permit=some ticket ∧
    ticket=publicRecord (plan t) t ((plan t).key*(plan t).key) := by
  unfold publish release
  simp only [canonical (invariant z t).1]
  by_cases h : ticket=publicRecord (plan t) t ((plan t).key*(plan t).key)
  · subst ticket;simp [and_assoc]
  split
  · simp [Ne.symm h,h]
  · simp [h]

theorem noninterference {a b : Nat} (x : Run a) (y : Run b)
    (limit : Nat) (plan : Nat → Slot) :
    publish limit plan x=publish limit plan y := by
  funext t
  simp only [publish,release,canonical (invariant x t).1,canonical (invariant y t).1]

theorem revoked {a : Nat} (z : Run a) (limit : Nat) (p : Nat → Slot)
    {i j : Nat} (h : (p i).frame.run=false) (e : i≤j) :
    publish limit p z j=none := by
  have f : openAt p i=false := by
    cases i with
    | zero => exact h
    | succ k => simp [openAt,h]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  have off : openAt p (i+d)=false := by
    clear e
    induction d with
    | zero => exact f
    | succ d ih => rw [Nat.add_succ,openAt,ih];rfl
  simp [publish,release,off]

def exampleTicket : Ticket := ⟨.report,3,7,49,12,2,1⟩
def examplePlan : Nat → Slot := fun _ => ⟨⟨true,12,some exampleTicket,false⟩,7,2⟩

theorem publicUse {k : Nat} (z : Run k) : publish 1 examplePlan z 0=some exampleTicket := by
  apply (exactRelease ..).mpr
  decide
end Privacy
