import Handoff
namespace Transfer
open Link
/- The worker may compute arbitrarily and change nondeterministically.
Its sole influence on the endpoint comes through an offer. Receiver
instructions and reference time remain external. Even a different model
at every step does not change this alphabet. -/
inductive Owner where
 | arm | poll | commit | offline | recovery | veto | idle
 deriving DecidableEq, Repr
def action (o : Owner) (v : Option Packet) :=
  match o with
  | .arm => Action.arm
  | .poll => match v with | none => .wait | some p => .offer p
  | .commit => .commit
  | .offline => .disconnect
  | .recovery => .reboot
  | .veto => .halt
  | .idle => .wait

theorem alphabet (o : Owner) (v w : Option Packet) (h : o≠.poll) :
    action o v=action o w := by cases o <;> simp_all [action]

theorem nowIndependent (s : State) (t : Nat) (o : Owner) (v w : Option Packet) :
    emit 4 t s (action o v)=emit 4 t s (action o w) := by
  cases o <;> cases v <;> cases w <;> simp [action,emit]

-- Generate a valid run from EVERY external controller trace and ANY
-- sequence of worker choices, including adaptively generated ones.
def state (o : Nat → Owner) (p : Nat → Option Packet) (clk : Nat → Nat) : Nat → State
  | 0 => init
  | i+1 => step 4 8 (clk i) (state o p clk i) (action (o i) (p i))
def run (o : Nat → Owner) (p : Nat → Option Packet) (clk : Nat → Nat) : Run 4 8 :=
  ⟨clk,fun i => action (o i) (p i),state o p clk,rfl,fun _ => rfl⟩

-- Only protected state components must refine the abstract transitions.
-- 'FX' is the COMPLETE event list at a slot, not a best-effort log.
structure Machine (X : Type) where
  seq : Nat → X
  owner : Nat → Owner
  worker : X → Option Packet
  now : Nat → Nat
  project : X → State
  fx : Nat → List Packet
  initial : project (seq 0)=init
  transition : ∀ i, project (seq (i+1)) =
    step 4 8 (now i) (project (seq i)) (action (owner i) (worker (seq i)))
  boundary : ∀ i, fx i =
    (emit 4 (now i) (project (seq i)) (action (owner i) (worker (seq i)))).toList

variable {X : Type}
def abstractRun (m : Machine X) := run m.owner (fun i => m.worker (m.seq i)) m.now

theorem lifted (m : Machine X) (t : Nat) :
    m.project (m.seq t)=(abstractRun m).s t := by
  induction t with
  | zero => exact m.initial
  | succ t ih => rw [m.transition,ih,(abstractRun m).next];rfl

theorem sameEffects (m : Machine X) (t : Nat) :
    m.fx t = (output (abstractRun m) t).toList := by
  rw [m.boundary,lifted];rfl

theorem event (m : Machine X) (t : Nat) (x : Packet) :
    x∈m.fx t ↔ output (abstractRun m) t=some x := by
  rw [sameEffects];cases output (abstractRun m) t <;> simp [eq_comm]

def reports (m : Machine X) : Nat → Nat
  | 0 => 0
  | t+1 => reports m t + (m.fx t).length

theorem bound (m : Machine X) (t : Nat) :
    reports m t=used (abstractRun m) t ∧ reports m t≤4 := by
  have y : reports m t=used (abstractRun m) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [reports,ih,sameEffects,used]
        cases output (abstractRun m) t <;> simp
  exact ⟨y,y.symm ▸ (counted _ t).2⟩

theorem allSteps (m : Machine X) :
    (∀ t, reports m t≤4) ∧
    (∀ i j, m.owner i=.veto → i≤j → m.fx j=[]) ∧
    (∀ i j x y, i<j → x∈m.fx i → y∈m.fx j → x.revision<y.revision) ∧
    (∀ i x, x∈m.fx i → x.kind=0 ∧ x.value=x.revision*x.revision ∧
      x.epoch=(m.project (m.seq i)).epoch ∧ x.revision=reports m i+1 ∧
      x.revision≤4 ∧ m.now i<(m.project (m.seq i)).deadline) := by
  refine ⟨fun t => (bound m t).2,?_,?_,?_⟩
  · intro i j v le
    have h : (abstractRun m).action i=.halt := by simp [abstractRun,run,v,action]
    rw [sameEffects,irreversible _ i j h le];rfl
  · intro i j x y lt u v
    exact noReplay _ i j lt x y ((event ..).mp u) ((event ..).mp v)
  intro i x u
  rw [lifted,(bound m i).1]
  exact HandoffTest.scopeBound _ _ _ ((event ..).mp u)

-- Same protected trace, but one more unmediated event. This is why
-- even perfect output matching inside a simulator does not self-certify
-- that the actual event inventory is complete.
theorem additionalChannel (m : Machine X) (i : Nat) :
    ∃ actual : Nat → List Packet, (∀ j, j<i → actual j=m.fx j) ∧
      (∃ x, x∈actual i ∧ x.kind≠0) ∧ actual i≠m.fx i := by
  let x : Packet := ⟨0,0,0,1⟩
  refine ⟨fun j => if j=i then x::m.fx j else m.fx j,?_,?_,?_⟩
  · intro j lt;simp [Nat.ne_of_lt lt]
  · exact ⟨x,by simp,by decide⟩
  simp
end Transfer
