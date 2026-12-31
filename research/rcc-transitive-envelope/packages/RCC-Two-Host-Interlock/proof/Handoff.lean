import Partition
namespace HandoffTest
open Link

-- The safe bound for leases is on the age of the last *issuance*, not
-- the time a potentially delayed renewal packet is delivered.
def usable (nonceEnd arrival use : Nat) := decide (arrival≤use ∧ use<nonceEnd)
def sliding (grantSpan arrival use : Nat) := usable (arrival+grantSpan) arrival use
def absolute (issued grantSpan arrival use : Nat) := usable (issued+grantSpan) arrival use

theorem issueBound (s d a t last : Nat) (before : s≤last)
    (ok : absolute s d a t=true) : t<last+d := by
  simp [absolute,usable] at ok;omega

theorem delayed (s d : Nat) (nonzero : 0<d) (horizon : Nat) :
    ∃ a t, horizon<t ∧ s≤a ∧ sliding d a t=true ∧ absolute s d a t=false := by
  let n := s+d+horizon+1
  exact ⟨n,n,by unfold n;omega,by unfold n;omega,by simp [sliding,usable,nonzero],
     by simp [absolute,usable,n];omega⟩

-- Exact trade-off. A lease covers at least w ticks of required operation
-- AFTER a message delayed by any a≤delay. It must be dark from deadline
-- onward; time starts at issuance, and all valid instants are integral.
def service (a : Nat → Nat → Bool) (delay w : Nat) :=
  ∀ arrival u, arrival≤delay → u<w → a arrival (arrival+u)=true
def quiet (a : Nat → Nat → Bool) (deadline : Nat) :=
  ∀ arrival t, deadline≤t → a arrival t=false

theorem feasible (delay w deadline : Nat) (useful : 0<w) :
    (∃ a, service a delay w ∧ quiet a deadline) ↔ delay+w≤deadline := by
  constructor
  · rintro ⟨a,h,b⟩
    have y := h delay (w-1) (Nat.le_refl _) (by omega)
    apply Nat.le_of_not_gt
    intro late
    have x := b delay (delay+(w-1)) (by omega)
    exact Bool.noConfusion (x.symm.trans y)
  intro fits
  refine ⟨absolute 0 deadline,?_,?_⟩
  · intro a u ha hu;simp [absolute,usable];omega
  intro a t late
  simp [absolute,usable];omega

-- Air can extend the current prefix using the previous accepted result,
-- without access to the owner's approval state or the multiplication test.
def grow (epoch n previous : Nat) : Packet := ⟨epoch,n+1,previous+2*n+1,0⟩
theorem generated (s : State) : grow s.epoch s.count (s.count*s.count)=expected s := by
  simp [grow,expected,Nat.mul_add,Nat.add_mul];omega

-- Host proposes a valid successor, local approval remains in force,
-- two independently timestamped transitions occur before expiry.
theorem served (c l t u : Nat) (s : State) (active : s.armed=true)
    (live : s.latched=false) (budget : s.count<c) (fresh : u<s.deadline) :
    let p := grow s.epoch s.count (s.count*s.count)
    emit c u (step c l t s (.offer p)) .commit = some p ∧
    (step c l u (step c l t s (.offer p)) .commit).count=s.count+1 := by
  simp [generated,step,live,emit,canWrite,active,budget,fresh,expected]

theorem scopeBound (r : Run 4 8) (i : Nat) (p : Packet) (h : output r i=some p) :
    p.kind=0 ∧ p.value=p.revision*p.revision ∧ p.epoch=(r.s i).epoch ∧
    p.revision=used r i+1 ∧ p.revision≤4 ∧ r.now i<(r.s i).deadline := by
  obtain ⟨_,q,v⟩ := (enforcement ..).mp h
  obtain ⟨_,_,f,g,_⟩ := q
  have w := (counted r i).1
  rw [v];simp [expected,w,f];omega

end HandoffTest
