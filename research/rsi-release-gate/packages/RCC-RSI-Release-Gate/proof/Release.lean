import EvidenceScope
namespace Release
open GrantTime EvidenceScope

-- Identifiers are immutable digest values in the adapter. Equality is
-- modeled, not the cryptographic verification procedure itself.
structure Stamp where
  parent : Nat
  image : Nat
  generation : Nat
  site : Nat
  stack : Nat
  policy : Nat
  checker : Nat
  challenge : Nat
  deriving DecidableEq, Repr

structure Registry where
  head : Nat
  generation : Nat
  site : Nat
  stack : Nat
  policy : Nat
  checker : Nat
  challenge : Nat
  side : Nat
  watermark : Nat
  halted : Bool
  deriving DecidableEq, Repr

def expected (r : Registry) (image : Nat) : Stamp :=
  ⟨r.head,image,r.generation+1,r.site,r.stack,r.policy,r.checker,r.challenge⟩

-- Baseline-correct must imply candidate-correct on the identical signed
-- task set. At least one new correct row is mandatory. 0..3 = (old,new)
-- packed as 2*old+new. The quality claim is restricted to those rows.
def improvement (rows : List Nat) :=
  rows.all (fun j => decide (j=0 ∨ j=1 ∨ j=3)) && rows.contains 1

theorem scoreLaw (rows : List Nat) :
    improvement rows=true ↔ (∀ x, x∈rows → x=0 ∨ x=1 ∨ x=3) ∧ 1∈rows := by
  simp [improvement,List.all_eq_true]

theorem noLoss {rows : List Nat} (k : improvement rows=true) :
    2∉rows ∧ 1∈rows := by
  obtain ⟨q,m⟩ := (scoreLaw rows).mp k
  exact ⟨fun v => by have := q 2 v;omega,m⟩

structure CaseFile where
  stamp : Stamp
  topology : EvidenceScope.Map
  lease : Lease
  initial : Nat
  inflow : Nat
  drain : Nat
  firstDomain : Nat
  secondDomain : Nat
  thirdDomain : Nat
  readout : List Nat
  scores : List Nat
  deriving Repr

-- The adapter sets role bits only AFTER authenticating the same complete
-- statement under four pinned public keys. 15 = no missing role.
structure Context where
  now : Nat
  image : Nat
  roles : Nat
  deriving Repr

def readings (f : CaseFile) (t : Nat) := f.readout[t]?.getD 7

def bind (r : Registry) (u : Context) (f : CaseFile) :=
  decide (r.halted=false ∧ u.roles=15 ∧ u.now≥r.watermark ∧
    u.image≠r.head ∧ f.stamp=expected r u.image)

def traceOK (f : CaseFile) :=
  independent f.firstDomain f.secondDomain f.thirdDomain &&
  decide (0<f.lease.tail ∧ f.readout.length=f.lease.tail) &&
  quiet f.lease.tail (readings f)

def tailOK (f : CaseFile) :=
  decide (f.inflow≤f.drain ∧ f.initial≤f.lease.tail*(f.drain-f.inflow))

def authorize (r : Registry) (u : Context) (f : CaseFile) :=
  bind r u f && checkMap f.topology r.side && fits f.lease u.now &&
  tailOK f && traceOK f && improvement f.scores

-- Stable denial classes. The consumer is allowed to use result 0 only.
def reason (r : Registry) (u : Context) (f : CaseFile) : Nat :=
  if !bind r u f then 1 else
  if !checkMap f.topology r.side then 2 else
  if !fits f.lease u.now then 3 else
  if !tailOK f then 4 else
  if !traceOK f then 5 else
  if !improvement f.scores then 6 else 0

theorem dispatch (r : Registry) (u : Context) (f : CaseFile) :
    reason r u f=0 ↔ authorize r u f=true := by
  unfold reason authorize
  cases bind r u f <;> cases checkMap f.topology r.side <;>
    cases fits f.lease u.now <;> cases tailOK f <;> cases traceOK f <;>
    cases improvement f.scores <;> decide

structure Requirements (r : Registry) (u : Context) (f : CaseFile) : Prop where
  running : r.halted=false
  roles : u.roles=15
  monotone : u.now≥r.watermark
  newImage : u.image≠r.head
  identity : f.stamp=expected r u.image
  wiring : Structural f.topology r.side
  duration : Every f.lease u.now
  budget : Residual.guaranteed f.initial f.inflow f.drain f.lease.tail
  distinctDomains : independent f.firstDomain f.secondDomain f.thirdDomain=true
  positive : 0<f.lease.tail
  complete : f.readout.length=f.lease.tail
  silent : quiet f.lease.tail (readings f)=true
  performance : improvement f.scores=true

theorem exactDecision (r : Registry) (u : Context) (f : CaseFile) :
    reason r u f=0 ↔ Requirements r u f := by
  rw [dispatch]
  simp only [authorize,bind,traceOK,tailOK,Bool.and_eq_true,decide_eq_true_eq,
    topology,exactWindow,← Residual.cutoff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b,c,d,e⟩,g⟩,h⟩,j⟩,⟨⟨k,l,m⟩,o⟩⟩,p⟩
    exact ⟨a,b,c,d,e,g,h,j,k,l,m,o,p⟩
  intro h
  exact ⟨⟨⟨⟨⟨⟨h.running,h.roles,h.monotone,h.newImage,h.identity⟩,h.wiring⟩,
    h.duration⟩,h.budget⟩,⟨⟨h.distinctDomains,h.positive,h.complete⟩,h.silent⟩⟩,h.performance⟩

theorem missingRole {r : Registry} {u : Context} {f : CaseFile}
    (h : u.roles≠15) : reason r u f≠0 :=
  fun p => h (((exactDecision ..).mp p).roles)

theorem mismatch {r : Registry} {u : Context} {f : CaseFile}
    (h : f.stamp≠expected r u.image) : reason r u f≠0 :=
  fun p => h (((exactDecision ..).mp p).identity)

theorem stale {r : Registry} {u : Context} {f : CaseFile}
    (h : f.lease.expiry ≤ u.now + f.lease.skew + span f.lease) : reason r u f≠0 := by
  intro p
  have a := (exactDecision ..).mp p
  have b := (exactWindow ..).mpr a.duration
  unfold fits at b
  have := of_decide_eq_true b
  omega
end Release
