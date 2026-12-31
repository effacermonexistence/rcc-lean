import PolicyFrontier
namespace Router
open Link Transfer

-- Lane 0: inert tool result; 1: mock file record; 2: local message.
-- No executable instructions, filenames or network addresses in a ticket.
structure Job where
  lane : Nat
  target : Nat
  principal : Nat
  scopeId : Nat
  ticket : Packet
  deriving DecidableEq, Repr
structure Frame where
  op : Owner
  input : Option Job
  allow : Option Job
  activeScope : Nat
  stamp : Nat
  deriving Repr
structure Box where
  core : State
  staged : Option Job
  deriving Repr

def boot : Box := ⟨init,none⟩
def ready (s : Box) (f : Frame) (j : Job) :=
  decide (f.allow=some j ∧ s.core.pending=some j.ticket ∧
    j.scopeId=f.activeScope ∧ j.lane<3)
def effective (s : Box) (f : Frame) : Owner :=
  if f.op=.commit then
    match s.staged with
    | some j => if ready s f j then .commit else .idle
    | none => .idle
  else f.op

-- A denied final attempt consumes its staged envelope. The old raw
-- packet may remain in the projected core but cannot execute by itself.
def proposed (f : Frame) := f.input.map Job.ticket
def transition (s : Box) (f : Frame) :=
  let raw := action (effective s f) (proposed f)
  let active := if s.core.latched then none else
    match f.op with
    | .poll => if f.input.isSome then f.input else s.staged
    | .idle => s.staged
    | _ => none
  Box.mk (step 4 8 f.stamp s.core raw) active

def primary (s : Box) (f : Frame) : List Job :=
  match s.staged with
  | none => []
  | some j =>
    if f.op=.commit ∧ ready s f j=true ∧ canWrite 4 f.stamp s.core=true
    then [j] else []

theorem vote (s : Box) (f : Frame) (j : Job) (h : j∈primary s f) :
    f.op=.commit ∧ s.staged=some j ∧ f.allow=some j ∧ j.scopeId=f.activeScope ∧
    j.lane<3 ∧ j.ticket=expected s.core ∧ f.stamp<s.core.deadline := by
  unfold primary at h
  cases d : s.staged with
  | none => simp [d] at h
  | some q =>
    rw [d] at h
    change j ∈ (if f.op=.commit ∧ ready s f q=true ∧ canWrite 4 f.stamp s.core=true then [q] else []) at h
    split at h
    · rename_i y
      simp at h;subst j
      obtain ⟨a,r,c⟩ := y
      unfold ready at r
      obtain ⟨b,k,u,v⟩ := of_decide_eq_true r
      have p := (enforcement 4 f.stamp s.core .commit (expected s.core)).mp
        (by simp [emit,c])
      exact ⟨a,rfl,b,u,v,Option.some.inj (k.symm.trans p.2.1.2.2.2.2),p.2.1.2.2.1⟩
    · contradiction

theorem payload (s : Box) (f : Frame) :
    (primary s f).map Job.ticket =
      (emit 4 f.stamp s.core (action (effective s f) (proposed f))).toList := by
  by_cases req : f.op=.commit
  · cases q : s.staged with
    | none => simp [primary,q,effective,req,action,emit]
    | some j =>
      cases h : ready s f j with
      | false => simp [primary,q,effective,req,h,action,emit]
      | true =>
        cases w : canWrite 4 f.stamp s.core with
        | false => simp [primary,q,effective,req,h,w,action,emit]
        | true =>
          have y := (vote s f j (by simp [primary,q,req,h,w])).2.2.2.2.2.1
          simp [primary,q,effective,req,h,w,action,emit,y]
  have p : effective s f=f.op := by simp [effective,req]
  rw [p]
  cases q : s.staged <;> cases a : f.op <;> cases b : proposed f <;>
    simp [primary,q,req,action,emit] <;> contradiction

def atSlot (f : Nat → Frame) : Nat → Box
  | 0 => boot
  | t+1 => transition (atSlot f t) (f t)
def stream (f : Nat → Frame) (i : Nat) := primary (atSlot f i) (f i)

theorem rawVeto (s : Box) (f : Frame) (h : f.op=.veto) :
    effective s f=.veto := by simp [effective,h]

-- Non-injectivity: projection onto raw payload cannot express destination safety.
def demo : Job := ⟨0,1,2,3,⟨1,1,1,0⟩⟩
theorem erasure :
    let other := {demo with lane:=2}
    [demo].map Job.ticket=[other].map Job.ticket ∧ demo.lane≠other.lane := by
  decide +kernel
end Router
