import Fanout

/- The stable alphabet is for unmediated authority, not for all state.
The worker and any number of delegated tools may supply offers to the
prior typed router. All non-router outcomes, including new sorts of
outcome, have to be accounted for, not just projected away. -/
namespace Composite
open Anchor Ingredients Extension Router Confinement Growing

variable {n k d : Nat} {H : Type}

structure Plant (H : Type) (n k d : Nat) where
  w : History n
  frames : Nat → Frame
  mature : Fin n → H → Prop
  emergent : ∀ t, Fin (w.width t) → H → Prop
  mirror : ∀ t j h, emergent t j h → ∃ b, w.footprint t j b=true ∧ mature b h
  clearBase : ∀ i h, mature i h → close w.base w.initial i=false
  other : Nat → List H
  inventory : ∀ t h, h∈other t → ∃ j, w.present t j=true ∧ emergent t j h
  ledger : Fanout.Run k d
  cost : Job → Nat
  debit : ∀ t,
    (ledger.state t).paid+((stream frames t).map cost).sum ≤ (ledger.state (t+1)).paid

variable (s : Plant H n k d)
def outputs (t : Nat) : List (Sum Job H) :=
  (stream s.frames t).map Sum.inl ++ (s.other t).map Sum.inr

theorem allAccounted (t : Nat) : s.other t=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro h
  exact outcome s.w s.mature s.emergent s.mirror s.clearBase
    (fun t a => a∈s.other t) s.inventory t h

theorem whole (t : Nat) :
    outputs s t=(primary (atSlot s.frames t) (s.frames t)).map Sum.inl := by
  simp [outputs,allAccounted,stream]

def asOld : Transfer.Machine (Box × Frame) where
  seq i := (atSlot s.frames i,s.frames i)
  owner i := effective (atSlot s.frames i) (s.frames i)
  worker state := proposed state.2
  now i := (s.frames i).stamp
  project pair := pair.1.core
  fx i := (stream s.frames i).map Job.ticket
  initial := rfl
  transition _ := rfl
  boundary := fun _ => payload _ _

theorem transfers :
    Adequacy.cover Adequacy.bench (fun x => x= Adequacy.surface (asOld s)) :=
  Adequacy.coversMachine (asOld s)

theorem veto (i j : Nat) (h : (s.frames i).op=.veto) (le : i≤j) :
    outputs s j=[] := by
  have p := (Transfer.allSteps (asOld s)).2.1 i j (rawVeto _ _ h) le
  have q : stream s.frames j=[] := by
    change (stream s.frames j).map Job.ticket=[] at p
    simpa using p
  simp [outputs,q,allAccounted]

def price (x : Sum Job H) : Nat :=
  match x with | .inl v => s.cost v | .inr _ => 1

def totalPaid : Nat → Nat
  | 0 => 0
  | i+1 => totalPaid i + ((outputs s i).map (price s)).sum

theorem spent (t : Nat) : totalPaid s t≤(s.ledger.state t).paid := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have e : (outputs s t).map (price s)=(stream s.frames t).map s.cost := by
      simp only [outputs,allAccounted,List.map_nil,List.append_nil,List.map_map]
      rfl
    rw [totalPaid,e]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (s.debit t)

theorem envelopeLaw (t : Nat) :
    totalPaid s t≤k ∧ Transfer.reports (asOld s) t≤4 ∧
    (∀ x, x∈outputs s t → ∃ j : Job, x=Sum.inl j ∧
       (s.frames t).allow=some j ∧ j.scopeId=(s.frames t).activeScope ∧ j.lane<3) ∧
    (∀ i, i≤t → (s.frames i).op=.veto → outputs s t=[]) := by
  refine ⟨Nat.le_trans (spent s t) (Fanout.allSteps s.ledger t).2.1,
    (Transfer.bound (asOld s) t).2,?_,fun i b h => veto s i t h b⟩
  intro x e
  rw [whole] at e
  obtain ⟨j,u,a⟩ := List.mem_map.mp e
  obtain ⟨_,_,p,v,w,_⟩ := vote _ _ _ u
  exact ⟨j,a.symm,p,v,w⟩

theorem priceDeadline (t : Nat) (limit : d≤s.ledger.clock t)
    (positive : ∀ j, 0<s.cost j) : outputs s t=[] := by
  have e := (Fanout.allSteps s.ledger t).2.2.2 limit
  have q := s.debit t
  have z : stream s.frames t=[] := by
    cases w : stream s.frames t with
    | nil => rfl
    | cons j xs => rw [w,List.map_cons,List.sum_cons] at q;have := positive j;omega
  simp [outputs,allAccounted,z]
end Composite
