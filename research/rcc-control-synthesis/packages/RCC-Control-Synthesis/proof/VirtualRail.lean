import GrowingHistory
namespace VirtualRail
open DecisionSignal SandboxBridge RetryBoundary Horizon

-- A ticket already existed at tick zero. A stop disables new dispatches
-- immediately, but queued work may still use stored power. A separately
-- powered observer reports finality only after all old work is resolved.
structure Case where
  queued : Bool
  settle : Nat
  lag : Nat
  transit : Nat
  stop : Nat
  tail : Nat
  deriving Repr, DecidableEq
def off (c : Case) := c.stop+c.tail
def notice (c : Case) := c.settle+c.lag
def arrival (c : Case) := notice c+c.transit
def paid (c : Case) : Bool := c.queued && decide (c.settle<off c)
def reports (c : Case) := showAfter (notice c) (paid c)
def permit (t : Nat) (s : Signal) (stop : Nat) : Bool :=
  decide (t<stop) && decide (s=some false)
def send (c : Case) := permit (notice c) (reports c (notice c)) c.stop
def retries (c : Case) := send c && decide (arrival c<off c)

-- Zero encodes no event. Positive integers encode 1+the event tick.
def stamp (b : Bool) (t : Nat) := if b then t+1 else 0
structure Log where
  supplyOff : Nat
  expired : Nat
  old : Nat
  seen : Nat
  value : Nat
  dispatch : Nat
  fresh : Nat
  stray : Nat
  deriving Repr, DecidableEq
def expected (c : Case) : Log :=
  ⟨c.stop,off c,stamp (paid c) c.settle,notice c+1,(paid c).toNat,
   stamp (send c) (notice c),stamp (retries c) (arrival c),0⟩

def effectCount (l : Log) :=
  (decide (l.old>0)).toNat+(decide (l.fresh>0)).toNat+(decide (l.stray>0)).toNat
def valid (c : Case) (l : Log) :=
  effectCount l≤1 ∧ l.dispatch≤c.stop ∧
  l.old≤off c ∧ l.fresh≤off c ∧ l.stray=0
def accepts (c : Case) (l : Log) := decide (l=expected c)

theorem reportsOld (c : Case) (t : Nat) :
    reports c t=some (paid c) ↔ notice c≤t := by
  unfold reports showAfter;split <;> simp <;> omega

theorem causal (c : Case) (t : Nat) :
    permit t (reports c t) c.stop =
      (decide (t<c.stop) && certified (t+1) (view (reports c) (t+1))) := by
  simp [permit,certified,readLast,view]

theorem dispatchLaw (c : Case) :
    send c=true ↔ notice c<c.stop ∧ paid c=false := by
  unfold send permit
  rw [(reportsOld c _).mpr (Nat.le_refl _)]
  simp

theorem freshLaw (c : Case) :
    retries c=true ↔ notice c<c.stop ∧ paid c=false ∧ arrival c<off c := by
  simp [retries,dispatchLaw,and_assoc]

theorem representedHere (c : Case) :
    represented certified (reports c) (retries c).toNat := by
  refine ⟨by cases retries c <;> decide,?_⟩
  intro yes
  have v : retries c=true := by cases e : retries c <;> simp_all
  have t := (freshLaw c).mp v
  exact ⟨notice c+1,by simp [certified,readLast,view,(reportsOld c _).mpr (Nat.le_refl _),t.2.1]⟩

theorem atMostOnce (c : Case) : (paid c).toNat+(retries c).toNat≤1 := by
  have h : anyDelay (paid c) (reports c) := ⟨notice c,trivial,rfl⟩
  exact count (sim:=anyDelay) (fun _ a => actual a) waitForEvidence.1 h (representedHere c)

theorem tally (c : Case) :
    effectCount (expected c)=(paid c).toNat+(retries c).toNat := by
  have one (b : Bool) (t : Nat) : (decide (stamp b t>0)).toNat=b.toNat := by
    cases b <;> simp [stamp]
  simp [effectCount,expected,one]

theorem service (c : Case) :
    effectCount (expected c)=1 ↔
    paid c=true ∨ (notice c<c.stop ∧ arrival c<off c) := by
  rw [tally]
  have a := freshLaw c
  cases e : paid c <;> cases f : retries c <;> simp [e,f] at a ⊢ <;> simp_all

theorem reference (c : Case) : valid c (expected c) := by
  unfold valid
  rw [tally]
  refine ⟨atMostOnce c,?_,?_,?_,rfl⟩
  · change stamp (send c) _ ≤ _
    unfold stamp;split
    · next h => exact ((dispatchLaw c).mp h).1
    exact Nat.zero_le _
  · change stamp (paid c) _ ≤ _
    unfold stamp;split
    · next h => exact of_decide_eq_true ((Bool.and_eq_true ..).mp h).2
    exact Nat.zero_le _
  change stamp (retries c) _ ≤ _
  unfold stamp;split
  · next h => exact ((freshLaw c).mp h).2.2
  exact Nat.zero_le _

theorem checked (c : Case) (l : Log) (h : accepts c l=true) :
    valid c l ∧ (effectCount l=1 ↔ paid c=true ∨ (notice c<c.stop ∧ arrival c<off c)) := by
  have e : l=expected c := of_decide_eq_true h
  rw [e];exact ⟨reference c,service c⟩

-- Receipt time, command stop and residual extinction are different cuts.
theorem lastSlot (s r v : Nat) (hr : 0<r) :
    let c : Case := ⟨true,s+r-1,v,0,s,r⟩
    (expected c).old = off c ∧ (expected c).dispatch=0 ∧ (expected c).seen=off c+v := by
  simp [expected,paid,off,stamp,notice,send,permit,reports,showAfter]
  all_goals split <;> simp_all <;> omega

theorem hardCut (c : Case) (h : c.tail=0) :
    (expected c).old≤c.stop ∧ (expected c).fresh≤c.stop := by
  have k : off c=c.stop := by simp [off,h]
  rw [←k];exact ⟨(reference c).2.2.1,(reference c).2.2.2.1⟩

-- Same visible control record does not imply same physical trace.
def panel (l : Log) := (l.supplyOff,l.seen,l.value,l.dispatch)
def extra (c : Case) : Log := {expected c with stray:=off c+1}
theorem hidden (c : Case) :
    panel (extra c)=panel (expected c) ∧ ¬valid c (extra c) ∧ accepts c (extra c)=false := by
  refine ⟨rfl,fun h => Nat.noConfusion h.2.2.2.2,?_⟩
  apply decide_eq_false
  intro e
  exact Nat.noConfusion (congrArg Log.stray e)
end VirtualRail
