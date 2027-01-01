import TwinEffect
import PriorQuorums
/- The effect count below is eventual: include work already in flight
   that really will commit in that world. A retry is an extra guaranteed
   unit here, not a request to an idempotent endpoint. -/
namespace Repair
variable {X R : Type}
abbrev Sees (X R : Type) := X → R → Prop

def exactOnce (obs : Sees X R) (old : X → Nat) (retry : R → Bool) :=
  ∀ x r, obs x r → old x + (retry r).toNat = 1
def clear (obs : Sees X R) (old : X → Nat) :=
  ∀ x y r, obs x r → obs y r → old x=old y
def need (obs : Sees X R) (old : X → Nat) (r : R) :=
  ∃ x, obs x r ∧ old x=0

theorem criterion (obs : Sees X R) (old : X → Nat) :
    (∃ retry, exactOnce obs old retry) ↔
    (∀ x r, obs x r → old x≤1) ∧ clear obs old := by
  classical
  constructor
  · rintro ⟨policy,h⟩
    refine ⟨fun x r e => ?_,?_⟩
    · have k := h x r e; omega
    intro x y r e f
    have a := h x r e;have b := h y r f;omega
  rintro ⟨bound,unique⟩
  refine ⟨fun r => decide (need obs old r),?_⟩
  intro x r e
  have a := bound x r e
  by_cases h : need obs old r
  · have yes := h
    obtain ⟨y,f,k⟩ := yes
    have z := unique x y r e f
    simp [h,z,k]
  have one : old x=1 := by
    have u : old x≠0 := fun k => h ⟨x,e,k⟩
    omega
  simp [h,one]

-- The required retry bit is unique on all actually occurring inputs.
theorem unique {obs : Sees X R} {old : X → Nat} {p q : R → Bool}
    (a : exactOnce obs old p) (b : exactOnce obs old q) (x : X) (r : R)
    (e : obs x r) : p r=q r := by
  have u := a x r e;have v := b x r e
  cases h : p r <;> cases g : q r <;> simp [h,g] at u v ⊢ <;> omega

-- Safety without service: retry only if *all* consistent explanations
-- require a new effect. This is not the same as a possibly outstanding debt.
def mustRetry (obs : Sees X R) (old : X → Nat) (r : R) :=
  ∀ x, obs x r → old x=0

theorem greatest (obs : Sees X R) (old : X → Nat)
    (limit : ∀ x r, obs x r → old x≤1) (act : R → Bool) :
    (∀ x r, obs x r → old x+(act r).toNat≤1) ↔
    ∀ r, act r=true → mustRetry obs old r := by
  constructor
  · intro h r a x e
    have u := h x r e
    simp [a] at u;omega
  intro g x r e
  cases k : act r
  · simpa using limit x r e
  simp [g r k x e]

inductive Phase where
  | lost
  | flying
  | applied
  deriving DecidableEq,Repr

def paid : Phase → Bool
  | .applied => true
  | _ => false
def eventual : Phase → Nat
  | .lost => 0
  | _ => 1
def observe (f : X → R) : Sees X R := fun x r => f x=r

theorem paidInsufficient :
    ¬ ∃ retry, exactOnce (observe paid) eventual retry := by
  intro h
  have bad := ((criterion ..).mp h).2 .lost .flying false rfl rfl
  exact Nat.zero_ne_one bad

theorem futureSuffices :
    (∃ retry, exactOnce (observe eventual) eventual retry) ∧
    ¬ ∃ read : Nat → Bool, ∀ x, read (eventual x)=paid x := by
  constructor
  · apply (criterion ..).mpr
    exact ⟨fun x _ _ => by cases x <;> decide,fun _ _ _ a b => a.trans b.symm⟩
  rintro ⟨f,h⟩
  have a : f 1=false := h .flying
  have b : f 1=true := h .applied
  rw [a] at b;contradiction

-- Waiting for an informative terminal observation may solve ambiguity.
-- Waiting for copies of the same observation need not solve it.
theorem repeated (obs : Sees X R) (old : X → Nat) (x y : X) (r : R)
    (a : obs x r) (b : obs y r) (diff : old x≠old y) (n : Nat) :
    ¬ ∃ retry, exactOnce (fun z (v : Fin n → R) => ∀ i, obs z (v i)) old retry := by
  intro h
  exact diff (((criterion ..).mp h).2 x y (fun _ => r) (fun _ => a) (fun _ => b))

-- One bit of payment evidence cannot detect extra effects already made.
theorem duplicate (obs : Sees X R) (old : X → Nat) (x : X) (r : R)
    (a : obs x r) (over : 1<old x) : ¬ ∃ retry, exactOnce obs old retry := by
  intro h
  exact Nat.not_le_of_gt over (((criterion ..).mp h).1 x r a)
end Repair
