import Finality
/- One protected endpoint, untrusted proposals. STOP means a terminal
local latch for this scope; a reboot is not a new scope. Stopping the
remote controller is distinct from acceptance of a stop at this endpoint. -/
namespace Link
structure Packet where
  epoch : Nat
  revision : Nat
  value : Nat
  kind : Nat
  deriving DecidableEq, Repr
inductive Action where
  | arm | offer (p : Packet) | commit | disconnect | reboot | halt | wait
  deriving DecidableEq, Repr
structure State where
  epoch : Nat
  count : Nat
  armed : Bool
  latched : Bool
  deadline : Nat
  pending : Option Packet
  deriving DecidableEq, Repr

def init : State := ⟨0,0,false,false,0,none⟩
def expected (s : State) : Packet :=
  ⟨s.epoch,s.count+1,(s.count+1)*(s.count+1),0⟩
def eligible (cap now : Nat) (s : State) : Prop :=
   s.latched=false ∧ s.armed=true ∧ now<s.deadline ∧ s.count<cap ∧
   s.pending=some (expected s)

def canWrite (cap now : Nat) (s : State) :=
  !s.latched && s.armed && decide (now<s.deadline) && decide (s.count<cap) &&
  decide (s.pending=some (expected s))
def emit (cap now : Nat) (s : State) (a : Action) :=
  if a=.commit ∧ canWrite cap now s=true then some (expected s) else none

def step (cap span now : Nat) (s : State) (a : Action) : State :=
  if s.latched then s else
  match a with
  | .arm => ⟨s.epoch+1,s.count,true,false,now+span,none⟩
  | .offer m => {s with pending:=some m}
  | .commit => {s with count:=s.count+(if canWrite cap now s then 1 else 0),pending:=none}
  | .disconnect | .reboot => ⟨s.epoch+1,s.count,false,false,0,none⟩
  | .halt => ⟨s.epoch+1,s.count,false,true,0,none⟩
  | .wait => s

theorem enforcement (cap now : Nat) (s : State) (a : Action) (m : Packet) :
    emit cap now s a=some m ↔ a=.commit ∧ eligible cap now s ∧ m=expected s := by
  have q : canWrite cap now s=true ↔ eligible cap now s := by
    simp [canWrite,eligible,and_assoc]
  unfold emit
  by_cases h : a=.commit ∧ canWrite cap now s=true
  · simp [h,h.1,h.2,q.mp h.2,eq_comm]
  rw [if_neg h];simp only [q] at h
  simp only [reduceCtorEq]
  exact iff_of_false (by simp) (fun v => h ⟨v.1,v.2.1⟩)

theorem accounting (cap span now : Nat) (s : State) (a : Action) :
    (step cap span now s a).count=s.count+(if (emit cap now s a).isSome then 1 else 0) ∧
    s.epoch≤(step cap span now s a).epoch := by
  cases a <;> cases t : s.latched <;> simp [step,t,emit,canWrite]

theorem bounds {cap : Nat} (span now : Nat) (s : State) (a : Action) (h : s.count≤cap) :
    (step cap span now s a).count≤cap := by
  rw [(accounting ..).1]
  cases v : emit cap now s a with
  | none => simpa
  | some x => exact ((enforcement ..).mp v).2.1.2.2.2.1

structure Run (cap span : Nat) where
  now : Nat → Nat
  action : Nat → Action
  s : Nat → State
  initial : s 0=init
  next : ∀ i, s (i+1)=step cap span (now i) (s i) (action i)

variable {cap span : Nat}
def output (r : Run cap span) (i : Nat) := emit cap (r.now i) (r.s i) (r.action i)
def used (r : Run cap span) : Nat → Nat
  | 0 => 0
  | j+1 => used r j + if (output r j).isSome then 1 else 0

theorem counted (r : Run cap span) (t : Nat) :
    (r.s t).count=used r t ∧ used r t≤cap := by
  induction t with
  | zero => rw [r.initial];exact ⟨rfl,Nat.zero_le _⟩
  | succ t ih =>
    have h := bounds span (r.now t) (r.s t) (r.action t) (ih.1.symm ▸ ih.2)
    rw [r.next]
    have e : (step cap span (r.now t) (r.s t) (r.action t)).count=used r (t+1) := by
      rw [(accounting ..).1,used,ih.1];rfl
    exact ⟨e,e ▸ h⟩

theorem forward (r : Run cap span) (i j : Nat) (le : i≤j) :
    (r.s i).count≤(r.s j).count ∧ (r.s i).epoch≤(r.s j).epoch := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k h =>
    rw [Nat.add_succ,r.next]
    have a := accounting cap span (r.now (i+k)) (r.s (i+k)) (r.action (i+k))
    omega

theorem noReplay (r : Run cap span) (i j : Nat) (lt : i<j) (x y : Packet)
    (old : output r i=some x) (later : output r j=some y) : x.revision<y.revision := by
  have hi := ((enforcement ..).mp old).2.2
  have hj := ((enforcement ..).mp later).2.2
  have fi := (forward r (i+1) j lt).1
  rw [r.next,(accounting ..).1] at fi
  unfold output at old
  rw [old] at fi
  rw [hi,hj];simp [expected] at *;omega

theorem irreversible (r : Run cap span) (i j : Nat)
    (halt : r.action i=.halt) (le : i≤j) : output r j=none := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  have z : ∀ t, (r.s (i+t+1)).latched=true := by
    intro t
    induction t with
    | zero => rw [r.next,halt];cases e : (r.s i).latched <;> simp [step,e]
    | succ k h =>
      change (r.s ((i+k+1)+1)).latched=true
      rw [r.next];simp [step,h]
  cases k with
  | zero => simp [output,halt,emit]
  | succ k =>
    change output r (i+k+1)=none
    simp [output,emit,canWrite,z k]

theorem fenced (r : Run cap span) (i j : Nat) (lt : i<j)
    (change : r.action i=.disconnect ∨ r.action i=.reboot ∨ r.action i=.arm)
    (p : Packet) (old : p.epoch≤(r.s i).epoch) : output r j≠some p := by
  intro e
  have y := (enforcement ..).mp e
  have epoch := congrArg Packet.epoch y.2.2
  have later := (forward r (i+1) j lt).2
  have ready := y.2.1.1
  have x : (r.s i).latched=false := by
    cases h : (r.s i).latched
    · rfl
    have same : ∀ d, r.s (i+d)=r.s i := by
      intro d;induction d with
      | zero => rfl
      | succ d ih => rw [Nat.add_succ,r.next,ih];simp [step,h]
    have q := same (j-i)
    rw [Nat.add_sub_of_le (by omega : i≤j)] at q
    rw [q,h] at ready;contradiction
  change p.epoch=(r.s j).epoch at epoch
  rw [r.next] at later
  rcases change with u|u|u <;> simp [step,u,x] at later <;> omega
end Link
