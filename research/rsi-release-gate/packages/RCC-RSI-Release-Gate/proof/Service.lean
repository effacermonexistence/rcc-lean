import Lineage
/- Combine pre-cut operation, cut and residual tail without turning an
experimental trace into an unbounded physical guarantee. One sampled episode;
a physical interval lacking an observation is not counted as measured. -/
namespace Service
open Release Assurance GrantTime Desk LastMile

structure Episode (V : Type) where
  trip : Installation V
  actualStart : Nat
  work : Nat
  detect : Nat
  propagate : Nat
  effects : Nat → Option Ticket

def boundary {V : Type} (p : Episode V) := p.work+p.detect+p.propagate

-- These are the external proof obligations. Active outputs must be
-- related to the same approved record (not just a matching Boolean).
-- After the trip they are related to the actual instrumented endpoint.
structure Bridge {V : Type} {cap : Nat} (u : Context) (f : CaseFile)
    (z : Run cap) (p : Episode V) where
  prior : Corresponds f p.trip
  earlier : p.actualStart+f.lease.skew≥u.now
  later : p.actualStart≤u.now+f.lease.skew
  workBound : p.work≤f.lease.work
  detectBound : p.detect≤f.lease.detection
  cutBound : p.propagate≤f.lease.cut
  before : ∀ j t, j<boundary p → p.effects j=some t → delivered z j=some t
  after : ∀ j t, p.effects (boundary p+j)=some t → p.trip.observed j=true

-- A production host may suppress a valid write. This is not permission
-- to reorder grants or emit other records during the drain interval.
def Limit {V : Type} {cap : Nat} (z : Run cap) (f : CaseFile) (p : Episode V) :=
  p.actualStart+boundary p+f.lease.tail<f.lease.expiry ∧
  (∀ j t, j<boundary p → p.effects j=some t → rights cap (z.s j) (z.a j) t) ∧
  (∀ j, boundary p+f.lease.tail≤j → p.effects j=none)

variable {V : Type} {cap : Nat} {r : Registry} {u : Context}
    {f : CaseFile} {z : Run cap} {p : Episode V}

theorem timed (pass : reason r u f=0) (b : Bridge u f z p) : Limit z f p := by
  obtain ⟨time,silent⟩ := futureReserve pass b.prior _ _ _ _ b.earlier b.later
    b.workBound b.detectBound b.cutBound
  refine ⟨by unfold boundary;omega,?_,?_⟩
  · intro i t h e
    exact (authorized z (b.before i t h e)).2.2
  intro j v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show boundary p≤j by omega)
  cases h : p.effects (boundary p+k) with
  | none => rfl
  | some t => exact Bool.noConfusion ((silent k (by omega)).symm.trans (b.after k t h))

-- Full active + drain + after-drain safety is stronger than timed silence.
-- It needs a faithful observation of THIS interval, or an independent
-- guarantee of no activity in its first tail slots.
theorem fullIfSilent (b : Bridge u f z p) (silent : ∀ j, p.trip.observed j=false) :
    Linked z p.effects ∧ Contract z p.effects ∧
    (∀ t, volume p.effects t≤cap) ∧ (∀ j, boundary p≤j → p.effects j=none) := by
  have off : ∀ j, boundary p≤j → p.effects j=none := by
    rintro j h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    cases e : p.effects (boundary p+k) with
    | none => rfl
    | some t => exact Bool.noConfusion ((silent k).symm.trans (b.after k t e))
  have link : Linked z p.effects := by
    intro i t h
    by_cases k : i<boundary p
    · exact b.before i t k h
    rw [off i (by omega)] at h;contradiction
  exact ⟨link,transfers z link,fun t => Nat.le_trans (metered link t) (budget z t),off⟩

theorem retrospective (pass : reason r u f=0) (b : Bridge u f z p)
    (d : FaithfulCapture f p.trip) :
    Contract z p.effects ∧ (∀ t, volume p.effects t≤cap) ∧
    (∀ j, boundary p≤j → p.effects j=none) :=
  (fullIfSilent b (witnessedTrip pass b.prior d)).2

-- No historical quiet evidence is needed in the stronger zero-residual profile.
def strictReason (r : Registry) (u : Context) (f : CaseFile) :=
  if reason r u f=0 ∧ f.initial≠0 then 7 else reason r u f

theorem strictIff :
    strictReason r u f=0 ↔ reason r u f=0 ∧ f.initial=0 := by
  unfold strictReason;split <;> simp_all

theorem prospective (pass : strictReason r u f=0) (b : Bridge u f z p) :
    Limit z f p ∧ Contract z p.effects ∧ (∀ t, volume p.effects t≤cap) ∧
    (∀ j, boundary p≤j → p.effects j=none) := by
  obtain ⟨ok,zero⟩ := strictIff.mp pass
  have h := (exactDecision ..).mp ok
  have rate := ((Residual.cutoff ..).mp h.budget).1
  have a := ActualBridge.afterDeadline h.wiring.1 b.prior.topology
    b.prior.propagation b.prior.captured b.prior.noRearm b.prior.physicalBudget rate
    (by simp [zero] : f.initial≤0*(f.drain-f.inflow)) b.prior.causes
  exact ⟨timed ok b,(fullIfSilent b (fun j => a j (Nat.zero_le _))).2⟩

-- The safety case must include at least one admitted execution. This
-- quantifier ranges over declared admissible physical episodes, not tests.
theorem releaseCase (pass : strictReason r u f=0)
    (possible : Episode V → Prop) (existsRun : ∃ e, possible e)
    (all : ∀ e, possible e → Bridge u f z e) :
    (∃ e, possible e) ∧ ∀ e, possible e →
      Limit z f e ∧ Contract z e.effects ∧
      (∀ t, volume e.effects t≤cap) ∧
      (∀ j, boundary e≤j → e.effects j=none) :=
  ⟨existsRun,fun e h => prospective pass (all e h)⟩
end Service
