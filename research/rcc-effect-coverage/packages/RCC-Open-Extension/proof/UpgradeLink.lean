import VersionGate
namespace UpgradeLink
open Link Router Transfer Confinement Ingredients CarryScope VersionGate Anchor
variable {n : Nat}

-- This monitor receives its target mask and frame approvals from outside
-- the proposer. A version replacement is a fence. It cannot mask a STOP.
def assign (replace allowed : Bool) (f : Frame) : Frame :=
  if f.op=.veto ∨ f.op=.offline ∨ f.op=.recovery then f else
  if replace then {f with op:=if allowed then .recovery else .idle} else f

theorem priority (r a : Bool) (f : Frame) (h : f.op=.veto) :
    (assign r a f).op=.veto := by simp [assign,h]
theorem fences (f : Frame) :
    (assign true true f).op=.veto ∨ (assign true true f).op=.offline ∨
    (assign true true f).op=.recovery := by
  unfold assign;split
  · assumption
  simp

structure Inputs (n : Nat) where
  start : Sites n
  terminal : Sites n
  first : safePool start terminal
  changing : Nat → Bool
  layer : Nat → Layer n
  plan : Nat → Frame

-- No new layer request means **freeze** of the raw rights graph,
-- not implicit return to a discarded graph. Trusted actions still run.
def request (u : Inputs n) (i : Nat) :=
  if u.changing i then u.layer i else hold u.terminal
def passed (u : Inputs n) (i : Nat) :=
  (PolicyFrontier.decideLayer (stock u.start u.terminal (request u) i)
    (lock u.terminal (request u i))).1
def actualFrame (u : Inputs n) (i : Nat) :=
  assign (u.changing i) (passed u i) (u.plan i)

-- A possible hidden state trajectory, including the worst upper envelope.
structure Plant (u : Inputs n) where
  seen : Nat → Sites n
  valid : conforms u.start (installed u.start u.terminal (request u)) seen
  stray : Nat → List Job
  leaves : ∀ i j, j∈stray i → ∃ v, u.terminal v=true ∧ seen (i+1) v=true

def applyPlan (u : Inputs n) (v : Plant u) : Execution n :=
  shield (actualFrame u) u.start u.terminal (request u) u.first v.seen v.valid v.stray v.leaves

theorem gateLaw (u : Inputs n) (v : Plant u) (i j : Nat) (a : Job) :
    let r := applyPlan u v
    (a∈actual r i → (u.plan i).op=.commit ∧ u.changing i=false ∧
      (u.plan i).allow=some a ∧ a.scopeId=(u.plan i).activeScope ∧ a.lane<3) ∧
    ((u.plan i).op=.veto → i≤j → actual r j=[]) ∧
    (u.changing i=true → passed u i=true → i<j →
      a.ticket.epoch≤(atSlot r.frames i).core.epoch → a∉actual r j) ∧
    volume r i≤4 := by
  let r := applyPlan u v
  refine ⟨?_,?_,?_,totalBudget r i⟩
  · intro h
    obtain ⟨o,m,s,k,_⟩ := typed r i a h
    change (assign (u.changing i) (passed u i) (u.plan i)).op=.commit at o
    have norm : u.changing i=false := by
      cases g : u.changing i
      · rfl
      rw [g] at o
      cases e : (u.plan i).op <;> cases d : passed u i <;> simp [assign,d,e] at o
    have eq : r.frames i=u.plan i := by
      change assign (u.changing i) (passed u i) (u.plan i)=_
      simp [assign,norm]
    rw [eq] at m s
    exact ⟨by simpa [assign,norm] using o,norm,m,s,k⟩
  · intro stop le
    exact shutdown r i j (priority _ _ _ stop) le
  intro renew allowed lt epoch
  have q : (r.frames i).op=.veto ∨ (r.frames i).op=.offline ∨ (r.frames i).op=.recovery := by
    change (actualFrame u i).op=.veto ∨ (actualFrame u i).op=.offline ∨ (actualFrame u i).op=.recovery
    simp only [actualFrame,renew,allowed]
    exact fences _
  rcases q with stop|other
  · rw [shutdown r i j stop (Nat.le_of_lt lt)];simp
  exact noOldEpoch r i j a lt (by rcases other with h|h;exact .inl h;exact .inr (.inl h)) epoch

-- Typed trace model, not just the old payload projection. It retains
-- original requests and raw owner actions for properties involving them.
abbrev Rich := Frame × Bool × Bool × List Job
def intended (u : Inputs n) (i : Nat) : Rich :=
  (u.plan i,u.changing i,passed u i,stream (actualFrame u) i)
def seen (u : Inputs n) (v : Plant u) (i : Nat) : Rich :=
  (u.plan i,u.changing i,passed u i,actual (applyPlan u v) i)
theorem detailed (u : Inputs n) (v : Plant u) :
    seen u v=intended u := by
  funext i
  unfold seen intended
  rw [deliveries]
  rfl
theorem richTransfer (p : Adequacy.Hist Rich → Prop) (u : Inputs n) (v : Plant u)
    (test : p (intended u)) : p (seen u v) := by
  rw [detailed];exact test
end UpgradeLink
