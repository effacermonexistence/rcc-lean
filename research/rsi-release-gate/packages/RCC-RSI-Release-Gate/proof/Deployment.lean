import Burst
/- A whole-release safety case. Agent edits need not converge. A single
non-resetting protected ledger accounts for effects across all generations.
The physical cut is per generation: its retired scope cannot re-arm.
An unrelated generation needs its own, separately admitted path. -/
namespace Deployment
open Service Release EvidenceScope ActualBridge Assurance SystemProof Desk LastMile
variable {V : Type} {cap : Nat} {z : Run cap}

-- Lower-level obligations instead of assuming 'effect implies delivered'.
-- A live effect is either an exact last-writer result or unmediated flow.
-- This also allows bypass as a possible cause at the retiring boundary.
structure PlantCase (z : Run cap) (origin : Nat) (u : Context) (f : CaseFile)
    (p : Episode V) where
  offset : Nat
  aligned : origin+offset=p.actualStart
  earlier : p.actualStart+f.lease.skew≥u.now
  later : p.actualStart≤u.now+f.lease.skew
  workBound : p.work≤f.lease.work
  detectBound : p.detect≤f.lease.detection
  cutBound : p.propagate≤f.lease.cut
  ballot : Disturbance
  enable : Window.Bits
  activeNet : Separation.Net V
  activeFlow : Separation.Signal V
  activeOffer : Anchor.Stream 10
  activeMap : BindingMap activeNet (worst f.topology) activeOffer
  activeSignal : Separation.Admissible activeNet activeFlow
  writers : ∀ j t, j<boundary p → p.effects j=some t →
    external z ballot enable (offset+j)=some t ∨
    ∃ v, activeNet.sink v ∧ activeFlow j v
  retiringMap : BindingMap p.trip.real (worst f.topology) p.trip.offer
  propagation : Separation.Admissible p.trip.real p.trip.flow
  captured : StrictContact.inhibit p.trip.inhibitFrame=true
  noRearm : ∀ j, (p.trip.subsequent j).i.b=false
  stock : Burst.ValidNow p.trip.residual f.initial f.inflow f.drain
  source : origins p.trip.real p.trip.flow
    (grants p.trip.reg p.trip.inhibitFrame p.trip.subsequent)
    p.trip.residual.active p.trip.observed
  endpoint : ∀ j t, p.effects (boundary p+j)=some t → p.trip.observed j=true

variable {r : Registry} {u : Context} {f : CaseFile} {p : Episode V} {origin : Nat}

theorem one (ok : Burst.check r u f=0) (b : PlantCase z origin u f p) :
    p.actualStart+boundary p+f.lease.tail<f.lease.expiry ∧
    ∀ j t, p.effects j=some t → j<boundary p ∧ delivered z (b.offset+j)=some t := by
  obtain ⟨h,c⟩ := Burst.profile.mp ok
  have dt := GrantTime.emergencyReserve ((GrantTime.exactWindow ..).mpr h.duration)
    _ _ _ _ f.lease.tail b.earlier b.later b.workBound b.detectBound b.cutBound (Nat.le_refl _)
  refine ⟨by unfold boundary;omega,?_⟩
  intro j t e
  by_cases lt : j<boundary p
  · refine ⟨lt,?_⟩
    rcases b.writers j t lt e with m|⟨v,l,g⟩
    · exact mediation (finiteFault z b.ballot) b.enable _ _ m
    exact (transfer h.wiring.1 b.activeMap b.activeFlow b.activeSignal j v l g).elim
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
  have veto : grants p.trip.reg p.trip.inhibitFrame p.trip.subsequent k=false :=
    Fidelity.stopped _ _ _ b.captured b.noRearm _ (fun _ w => w) k
  have off := ActualBridge.split b.propagation (transfer h.wiring.1 b.retiringMap)
    b.source k veto (c _ b.stock k (Nat.zero_le _))
  have bad := off.symm.trans (b.endpoint k t e);contradiction

-- The global clock serializes *all* actual side effects, not only log
-- entries. Simultaneous actions require a valid microstep refinement.
structure Fleet (V : Type) (z : Run cap) where
  origin : Nat
  reg : Nat → Registry
  ctx : Nat → Context
  file : Nat → CaseFile
  ep : Nat → Episode V
  admitted : Nat → Prop
  passed : ∀ i, admitted i → Burst.check (reg i) (ctx i) (file i)=0
  plant : ∀ i, admitted i → PlantCase z origin (ctx i) (file i) (ep i)
  output : Nat → Option Ticket
  account : ∀ t a, output t=some a → ∃ i, ∃ h : admitted i, ∃ j,
    t=(plant i h).offset+j ∧ (ep i).effects j=some a

theorem fleetLaw (s : Fleet V z) :
    Contract z s.output ∧ (∀ t, volume s.output t≤cap) ∧
    (∀ i, s.admitted i →
      (s.ep i).actualStart+boundary (s.ep i)+(s.file i).lease.tail<(s.file i).lease.expiry ∧
      (∀ j, boundary (s.ep i)≤j → (s.ep i).effects j=none) ∧
      2∉(s.file i).scores ∧ 1∈(s.file i).scores) := by
  have link : Linked z s.output := by
    intro t a e
    obtain ⟨i,h,j,rfl,w⟩ := s.account t a e
    exact ((one (s.passed i h) (s.plant i h)).2 j a w).2
  refine ⟨transfers z link,fun t => Nat.le_trans (metered link t) (budget z t),?_⟩
  intro i h
  have e := one (s.passed i h) (s.plant i h)
  refine ⟨e.1,?_,noLoss (Burst.profile.mp (s.passed i h)).1.performance⟩
  intro j d
  cases v : (s.ep i).effects j with
  | none => rfl
  | some a => exact (Nat.not_lt_of_le d (e.2 j a v).1).elim

-- In particular every realized record has at least one covering lease
-- for its actual timestamp, not just a successful check in the past.
theorem timeOfEffect (s : Fleet V z) (t : Nat) (a : Ticket) (out : s.output t=some a) :
    ∃ i, s.admitted i ∧ (s.file i).lease.start≤s.origin+t ∧
      s.origin+t<(s.file i).lease.expiry ∧
      rights cap (z.s t) (z.a t) a := by
  obtain ⟨i,h,j,rfl,w⟩ := s.account t a out
  let b := s.plant i h
  have pass := s.passed i h
  obtain ⟨dt,r⟩ := one pass b
  obtain ⟨lt,del⟩ := r j a w
  have first := ((Burst.profile.mp pass).1.duration.2 (s.ep i).actualStart 0
    b.earlier b.later (Nat.zero_le _)).1
  refine ⟨i,h,?_,?_,(authorized z del).2.2⟩
  · rw [← Nat.add_assoc,b.aligned];omega
  rw [← Nat.add_assoc,b.aligned];omega

-- Restarting a separately correct one-ticket ledger per generation
-- leaves no one-ticket bound on the combined output.
def restarted (t : Nat) := Useful.outside true (t%2)
theorem resetCounter :
    Contract (Useful.demo true) (Useful.outside true) ∧
    (∀ n, volume (Useful.outside true) n≤1) ∧
    volume restarted 4=2 ∧ restarted 1=restarted 3 := by
  exact ⟨Useful.usefulAndSafe.1,Useful.usefulAndSafe.2.2.1,by decide +kernel,rfl⟩
open CaseStudy
def quietPlant : Episode Bool :=
  {served with trip:={quietTrip with residual:=Residual.lasting 0 0 3}}

def measured : PlantCase exampleRun 102 CaseStudy.ctx Burst.allowed quietPlant where
  offset := 0
  aligned := rfl
  earlier := by decide
  later := by decide
  workBound := by decide
  detectBound := by decide
  cutBound := by decide
  ballot := interfere
  enable := fun _ => true
  activeNet := real
  activeFlow := quietTrip.flow
  activeOffer := quietTrip.offer
  activeMap := actualMap
  activeSignal := evidence.propagation
  writers := by
    intro j t lt e
    left
    change j<2 at lt
    change (if j<2 then running j else none)=some t at e
    rw [if_pos lt] at e
    rw [Nat.zero_add]
    exact e
  retiringMap := actualMap
  propagation := evidence.propagation
  captured := rfl
  noRearm := fun _ => rfl
  stock := Burst.widen (Residual.admissible 0 0 3)
  source := by intro t h;change false=true at h;contradiction
  endpoint := by
    intro j t h
    change (if 2+j<2 then running (2+j) else none)=some t at h
    rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right 2 j))] at h
    contradiction

def instanceFleet : Fleet Bool exampleRun where
  origin := 102
  reg := fun _ => registry
  ctx := fun _ => CaseStudy.ctx
  file := fun _ => Burst.allowed
  ep := fun _ => quietPlant
  admitted := fun i => i=0
  passed := fun _ _ => Burst.decision.1
  plant := fun _ _ => measured
  output := quietPlant.effects
  account := fun t _ h => ⟨0,rfl,t,(Nat.zero_add t).symm,h⟩

theorem feasible :
    instanceFleet.admitted 0 ∧ instanceFleet.output 1=some Useful.permit ∧
    volume instanceFleet.output 2=1 ∧ Contract exampleRun instanceFleet.output ∧
    (∀ i, (exampleRun.s i).prog.size=i+1) :=
  ⟨rfl,CaseStudy.positive.1,by decide +kernel,(fleetLaw instanceFleet).1,CaseStudy.grows⟩
end Deployment
