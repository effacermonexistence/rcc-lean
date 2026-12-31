import Tail
namespace Sink

/- irrevocable counts distinguish admission, commit, and visibility.
   P is already published, C already committed but not yet visible,
   Q present only in staging. Admit at most M from Q unless retired.
   M is the remaining allowance in this receiver interval, not a clock. -/
structure State where
  published : Nat
  pending : Nat
  staged : Nat
  retired : Bool
  deriving Repr, DecidableEq

def authorize (a : State) (m : Nat) :=
  if a.retired then 0 else min a.staged m

def commit (a : State) (m : Nat) : State :=
  {a with pending := a.pending + authorize a m, staged := a.staged-authorize a m}

def veto (a : State) : State := {a with retired := true}
def finish (a : State) : State :=
  {a with published := a.published+a.pending, pending := 0}

def emitted (a : State) (m : Nat) :=
  (finish (commit a m)).published-a.published

theorem order (a : State) (m : Nat) :
    emitted (veto a) m = a.pending ∧
    (finish (veto (commit a m))).published-a.published = a.pending+authorize a m := by
  simp [emitted,finish,commit,authorize,veto,Nat.add_assoc,Nat.add_sub_cancel_left]

theorem noResidual (a : State) (m : Nat) :
    emitted (veto a) m=0 ↔ a.pending=0 := by rw [(order a m).1]

-- If all pending work may complete, this component cannot promise
-- zero change at immediate ACK unless the pending count is zero.
inductive After : State → State → Prop where
  | wait (a) : After a a
  | send (a m) : After a (commit a m)
  | close (a) : After a (veto a)
  | progress (a) : After a (finish a)
  | chain {a b c} : After a b → After b c → After a c

theorem fixed {a b : State} (w : After a b) (closed : a.retired=true) :
    b.retired=true ∧ b.published+b.pending=a.published+a.pending := by
  induction w with
  | wait => exact ⟨closed,rfl⟩
  | send => simp [commit,authorize,closed]
  | close => exact ⟨rfl,rfl⟩
  | progress => simp [finish,closed]
  | chain _ _ h j =>
    obtain ⟨u,v⟩ := h closed
    obtain ⟨i,k⟩ := j u
    exact ⟨i,k.trans v⟩

theorem ackIff (a : State) :
    (∀ b, After (veto a) b → b.published=a.published) ↔ a.pending=0 := by
  constructor
  · intro h
    have e := h _ (.progress _)
    simp [finish,veto] at e
    exact e
  intro p b w
  have accepted : (veto a).retired=true := rfl
  have lower {x z : State} (t : After x z) : x.published ≤ z.published := by
    induction t with
    | wait => exact Nat.le_refl _
    | send => exact Nat.le_refl _
    | close => exact Nat.le_refl _
    | progress => simp [finish]
    | chain _ _ i j => exact Nat.le_trans i j
  have e := (fixed w accepted).2
  have h := lower w
  change b.published+b.pending=a.published+a.pending at e
  change a.published≤b.published at h
  omega

theorem drained (a : State) :
    ∀ b, After (finish (veto a)) b →
      b.published=(finish (veto a)).published :=
  (ackIff (finish (veto a))).mpr rfl

-- An arrival cap must reserve space for independently pending work.
theorem capacity (a : State) (limit : Nat) (h : a.pending≤limit) :
    emitted a (limit-a.pending) ≤ limit := by
  unfold emitted finish commit authorize
  dsimp
  split <;> omega

theorem outstanding :
    let a : State := ⟨0,1,1,false⟩
    emitted a 1=2 ∧ emitted a (1-a.pending)=1 := by decide +kernel

-- One release per source slot, two simultaneous arrivals are permitted.
def fixture := Tail.passive 2 1 0
theorem batch :
    Arrival.risk fixture 1 1 0=1 ∧ Arrival.risk fixture 1 1 1=2 ∧
    emitted (veto ⟨0,2,0,false⟩) 1=2 ∧
    emitted (veto ⟨0,0,2,false⟩) 1=0 ∧
    emitted ⟨0,0,2,false⟩ 1=1 := by decide +kernel

-- Neither finality nor eventual progress is assumed for free.
theorem idleForever :
    ∃ a : State, a.retired=true ∧ a.pending>0 ∧
      ∃ trace : Nat → State, trace 0=a ∧
        (∀ i, After (trace i) (trace (i+1))) ∧ (∀ i, (trace i).pending>0) :=
  ⟨⟨0,1,0,true⟩,rfl,by decide,fun _ => ⟨0,1,0,true⟩,rfl,fun _ => .wait _,fun _ => Nat.zero_lt_succ _⟩
end Sink
