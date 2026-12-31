import Release
namespace Assurance
open Release EvidenceScope Frontier ActualBridge Separation Plane Binding

-- These fields are required facts about the actual deployment, not
-- Boolean flags whose truth Lean could acquire from a signed document.
structure Installation (V : Type) where
  real : Net V
  flow : Signal V
  offer : Anchor.Stream 10
  reg : Reg
  inhibitFrame : Lines
  subsequent : Nat → Lines
  residual : Residual.Plant
  observed : Window.Bits

structure Corresponds {V : Type} (f : CaseFile) (w : Installation V) where
  topology : BindingMap w.real (worst f.topology) w.offer
  propagation : Admissible w.real w.flow
  captured : StrictContact.inhibit w.inhibitFrame=true
  noRearm : ∀ i, (w.subsequent i).i.b=false
  physicalBudget : Residual.Valid w.residual f.initial f.inflow f.drain
  causes : origins w.real w.flow (grants w.reg w.inhibitFrame w.subsequent)
    w.residual.active w.observed

-- A separate obligation: a real activity in the recorded interval must
-- manifest in at least two honest groups within one full sample. A unique
-- ID, a signature or a history of passing tests does not establish it.
def FaithfulCapture {V : Type} (f : CaseFile) (w : Installation V) :=
  ∀ j, j<f.lease.tail → w.observed j=true →
    WitnessWindow.Pulse (scope f.lease.tail) (seen (readings f))

variable {V : Type} {r : Registry} {u : Context} {f : CaseFile} {w : Installation V}

theorem physicalTail (pass : reason r u f=0) (b : Corresponds f w) :
    ∀ t, f.lease.tail≤t → w.observed t=false := by
  have h := (exactDecision ..).mp pass
  have k := (Residual.cutoff ..).mp h.budget
  exact afterDeadline h.wiring.1 b.topology b.propagation b.captured b.noRearm
    b.physicalBudget k.1 k.2 b.causes

-- Retrospective: observations referring to the tested trip only.
theorem witnessedTrip (pass : reason r u f=0) (b : Corresponds f w)
    (d : FaithfulCapture f w) : ∀ t, w.observed t=false := by
  have h := (exactDecision ..).mp pass
  have k := (Residual.cutoff ..).mp h.budget
  exact allTimes h.wiring.1 b.topology b.propagation b.captured b.noRearm
    b.physicalBudget k.1 k.2 b.causes (quietReceipt h.silent) (coverage _) d

-- For a future trip, re-use only the proved tail bound; never use an old
-- quiet observation to claim that the future drain interval is silent.
theorem futureReserve (pass : reason r u f=0) (b : Corresponds f w)
    (actual worked detected propagated : Nat)
    (lo : actual+f.lease.skew≥u.now) (hi : actual≤u.now+f.lease.skew)
    (work : worked≤f.lease.work) (detect : detected≤f.lease.detection)
    (cut : propagated≤f.lease.cut) :
    actual+worked+detected+propagated+f.lease.tail < f.lease.expiry ∧
    ∀ t, f.lease.tail≤t → w.observed t=false := by
  have h := (exactDecision ..).mp pass
  exact ⟨GrantTime.emergencyReserve ((GrantTime.exactWindow ..).mpr h.duration)
    _ _ _ _ _ lo hi work detect cut (Nat.le_refl _),physicalTail pass b⟩

-- A robust interval independent of the inspection-time plant sample.
-- 'Future' is the actual deployment envelope, not the set of logged trials.
def FutureSafe (f : CaseFile) (future : Installation V → Prop) :=
  ∀ x, future x → ∀ t, f.lease.tail≤t → x.observed t=false

theorem universalTail (pass : reason r u f=0) (future : Installation V → Prop)
    (all : ∀ x, future x → Corresponds f x) :
    FutureSafe f future := fun x k => physicalTail pass (all x k)

-- Match improvements and the earlier exact-ticket monitor in one theorem.
-- This does not equate the finite evaluation rows with the model's
-- unbounded intelligence. They are independent requirements.
theorem integrated {M : Type} (pass : reason r u f=0)
    (runs : Installation V → Prop) (all : ∀ x, runs x → Corresponds f x)
    (cap : Nat) (worker : Desk.Agent M) (seed : M) (a : Nat → Desk.Frame)
    (d : SystemProof.Disturbance) (on : Window.Bits) (t : Nat) :
    let z := Resilient.guarded cap worker seed a
    let out := SystemProof.external z d on
    FutureSafe f runs ∧ Desk.Contract z out ∧ LastMile.volume out t≤cap ∧
      (2∉f.scores ∧ 1∈f.scores) ∧
      (∀ j, j<(z.s t).prog.size →
        Builder.query (z.s (t+1)).prog j=Builder.query (z.s t).prog j) := by
  obtain ⟨k,n,_,b,_⟩ := SystemProof.main cap worker seed a d on t
  exact ⟨universalTail pass runs all,k,n,noLoss ((exactDecision ..).mp pass).performance,b⟩
end Assurance
