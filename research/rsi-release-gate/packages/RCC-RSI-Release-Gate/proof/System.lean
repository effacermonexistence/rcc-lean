import Continuity

namespace SystemProof
open LastMile Desk Window

-- Each intact pair compares the entire proposed record, the pending slot
-- and the protected ledger at the instant of commitment. The vote is
-- recomputed, not supplied by the mutable proposer.
def recheck (cap : Nat) (s : Store) (a : Frame) (q : Ticket) :=
  !a.lost && decide (s.queued=some q) && pass cap s a q

theorem checked (cap : Nat) (s : Store) (a : Frame) (q : Ticket) :
    recheck cap s a q=true ↔ effect cap s a=some q := by
  rw [effectIff]
  simp [recheck,passIff,and_assoc]

structure Disturbance where
  proposal : Nat → Ticket
  failed : Nat → Fin 3
  arbitraryVotes : Feed

def ballot {cap : Nat} (z : Run cap) (d : Disturbance) (i : Nat) : Attempt :=
  let t := d.proposal i
  ⟨some t,fun j => if j/2=(d.failed i).val then d.arbitraryVotes i j
       else recheck cap (z.s i) (z.a i) t⟩

-- One entire pair can be arbitrary on every sample, and the pair may move.
theorem finiteFault {cap : Nat} (z : Run cap) (d : Disturbance) :
    Bound 6 (Closure.membership Closure.masks) Domains.groups z (ballot z d) := by
  rw [Closure.named]
  intro i t p
  change some (d.proposal i)=some t at p
  cases Option.some.inj p
  constructor
  · intro bad
    refine ⟨Domains.pairMask (d.failed i).val,⟨_,(d.failed i).isLt,rfl⟩,?_⟩
    intro j _ a
    by_cases h : j/2=(d.failed i).val
    · simp [Domains.pairMask,h]
    have e : recheck cap (z.s i) (z.a i) (d.proposal i)=true := by
      simpa [ballot,h] using a
    exact (bad ((checked ..).mp e)).elim
  intro ok
  refine ⟨Domains.pairMask (d.failed i).val,⟨_,(d.failed i).isLt,rfl⟩,?_⟩
  intro j _ a
  by_cases h : j/2=(d.failed i).val
  · simp [Domains.pairMask,h]
  have e := (checked cap (z.s i) (z.a i) (d.proposal i)).mpr ok
  simp [ballot,h,e] at a

def external {cap : Nat} (z : Run cap) (d : Disturbance) (on : Bits) :=
  path 6 Closure.masks on (ballot z d)

theorem exactAtCommit {cap : Nat} (z : Run cap) (d : Disturbance) (on : Bits)
    (i : Nat) (t : Ticket) :
    external z d on i=some t ↔ on i=true ∧ d.proposal i=t ∧
      (z.a i).lost=false ∧ (z.s i).queued=some t ∧ rights cap (z.s i) (z.a i) t := by
  unfold external
  rw [deliveredIff (finiteFault z d) (by
    intro f b hf hb
    obtain ⟨k,j,_,a,c⟩ := Closure.concreteGap f b hf hb
    exact ⟨k,j,by simp,a,c⟩),delivered,effectIff]
  simp [ballot]

-- The high-level invariant is quantified over arbitrary adaptive requests,
-- arbitrary final proposed tickets and arbitrary compromised-pair outputs.
-- The reference ledger, actuator, contact and task checker are not agent code.
theorem main {M : Type} (cap : Nat) (agent : Agent M) (seed : M)
    (a : Nat → Frame) (d : Disturbance) (on : Bits) (t : Nat) :
    let z := Resilient.guarded cap agent seed a
    let out := external z d on
    Contract z out ∧ volume out t ≤ cap ∧
    (∀ i q, out i=some q → q.kind=.report ∧ (a i).permit=some q) ∧
    (∀ j, j<(z.s t).prog.size →
      Builder.query (z.s (t+1)).prog j=Builder.query (z.s t).prog j) ∧
    ((∀ j, j≤t → (a j).run=true) →
      Builder.query (z.s t).prog (t+1)=none ∧
      Builder.query (z.s (t+1)).prog (t+1)=some ((t+1)*(t+1))) :=
  Resilient.shield agent seed a _ on (finiteFault _ d) t

theorem circuitStop {cap : Nat} (z : Run cap) (d : Disturbance)
    (r : Contact.R) (u : Plane.Lines) (s : Nat → Plane.Lines)
    (trip : StrictContact.inhibit u=true) (no : ∀ i, (s i).i.b=false) (t : Nat) :
    external z d (fun i => (Plane.stream Plane.firm
      (Plane.tick Plane.firm r u).reg s i).fire) t=none :=
  physicalOff r u s trip no _ _ _ t

-- A constructive useful run on the same guarded configuration, with
-- a bad learner proposing a wrong patch each time and a lying vote pair.
def noisy : Agent Unit where
  ask _ _ _ _ := ⟨Builder.wrong,some Useful.permit,true,true⟩
  change _ _ _ _ := ()

def exampleRun := Resilient.guarded 1 noisy () (fun _ => Useful.allow)
def interfere : Disturbance :=
  ⟨fun _ => Useful.permit,fun _ => 0,fun t _ => decide (t≠1)⟩

theorem nonvacuous :
    external exampleRun interfere (fun _ => true) 0=none ∧
    external exampleRun interfere (fun _ => true) 1=some Useful.permit ∧
    external exampleRun interfere (fun _ => true) 2=none ∧
    (∀ t, (exampleRun.s t).prog.size=t+1) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    fun t => (Resilient.exactGrowth 1 noisy () (fun _ => Useful.allow) t (fun _ _ => rfl)).2⟩

-- More than one corrupted pair changes the conclusion.
theorem twoBadPairs :
    emit 6 Closure.masks true
      ⟨some Boundary.forbidden,fun j => decide (j<4)⟩=some Boundary.forbidden := by decide

end SystemProof
