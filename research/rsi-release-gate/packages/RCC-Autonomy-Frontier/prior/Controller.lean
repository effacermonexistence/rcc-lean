import Sharp
namespace Adaptive
open DesignCuts
variable {X O : Type}

-- Public response-contingent choices, not an oracle for the latent state.
inductive Strategy (X O : Type) : Nat → Type
 | close (d : DriftBits.Protocol) (p : CommonDeadline.Plan (List Bool)) : Strategy X O 0
 | act {n} (a : Bool) (next : O → Strategy X O n) : Strategy X O (n+1)

theorem readSame {Y : Type} (x : X) (y : Y) (l : List Bool) (c : JointRate.Trace)
    (p : CommonDeadline.Plan (List Bool)) (n : Nat) :
    CommonDeadline.run (@Coupled.signal X c) p (x,l) n =
    CommonDeadline.run (@Coupled.signal Y c) p (y,l) n := by
  induction n generalizing p c with
  | zero => rfl
  | succ n ih =>
    rw [CommonDeadline.run,CommonDeadline.run]
    exact congrArg (List.cons (p 0 (l.take (c 0)))) (ih (CommonDeadline.later c) (CommonDeadline.later p))

def handles (g : Step X O) (d : Setup X) :
    {n : Nat} → Strategy X O n → X → Prop
  | _,.close tree plan,x =>
    ∀ l,DriftBits.path (d.record x).target tree none (d.record x).drift l →
      Drain.Code.useful (CommonDeadline.run (@Coupled.signal X d.clock) plan (x,l) d.slots)
        (FiveRates.load d.alpha (d.record x)) d.budget (d.record x).target
  | _,.act a k,x => valid g a x ∧ ∀ o y,g.move x a o y → handles g d (k o) y

-- allowed is a global precondition, required even if the scenario set is empty.
def implement (g : Step X O) (d : Setup X) (n : Nat) (A : X → Prop) :=
  d.allowed ∧ ∃ p : Strategy X O n,∀ x,A x → handles g d p x

theorem policy (g : Step X O) (d : Setup X) (n : Nat) (A : X → Prop) :
    implement g d n A ↔ d.allowed ∧ ok g (passes d) n A := by
  induction n generalizing A with
  | zero =>
    rw [ok]
    constructor
    · rintro ⟨k,s,p⟩
      cases s with
      | close tree plan =>
        refine ⟨k,k,tree,plan,fun x l r => ?_⟩
        rw [readSame x x.val];exact p x x.property l r
    rintro ⟨k,_,tree,plan,p⟩
    refine ⟨k,.close tree plan,fun x h => ?_⟩
    rw [handles]
    intro l r
    rw [readSame x (⟨x,h⟩ : Subtype A)]
    exact p ⟨x,h⟩ l r
  | succ n ih =>
    constructor
    · rintro ⟨h,s,u⟩
      cases s
      rename_i a k
      refine ⟨h,a,fun x p => (u x p).1,fun o => ?_⟩
      apply (fun p => ((ih (child g A a o)).mp p).2)
      refine ⟨h,k o,?_⟩
      rintro y ⟨x,e,m⟩;exact (u x e).2 o y m
    rintro ⟨h,a,p,q⟩
    have sub (o : O) := ((ih _).mpr ⟨h,q o⟩).2
    let k := fun o => Classical.choose (sub o)
    exact ⟨h,.act a k,fun x u => ⟨p _ u,fun o y e =>
      Classical.choose_spec (sub o) y ⟨x,u,e⟩⟩⟩

def post (d : Setup X) (A : X → Prop) :=
  FiveRates.windowsOK d.alpha (fun x : Subtype A => d.record x.val) d.clock d.slots d.budget

theorem test (g : Step X O) (d : Setup X) (h : d.allowed) (n : Nat) (A : X → Prop) :
    implement g d n A ↔ ok g (post d) n A := by
  have e : passes d = post d := by
    funext B
    exact propext (by rw [passes,and_iff_right h,FiveRates.frontier _ _ _ d.mono];rfl)
  rw [policy,and_iff_right h,e]

theorem behavioralCore (g : Step X O) (d : Setup X) (h : d.allowed) (n : Nat) :
    Core (implement g d n) (2^(n+1)) := by
  have v : implement g d n = ok g (passes d) n := by
    funext A;exact propext ((policy ..).trans (and_iff_right h))
  rw [v];exact bound g d n

theorem optimal (n r : Nat) :
    (∀ (X O : Type) (g : Step X O) (d : Setup X),d.allowed →
      Core (implement g d n) r) ↔ 2^(n+1)≤r := by
  constructor
  · intro h
    let d : Setup Site := instanceAt 1
    have e : implement tune d n = ok tune stopTest n := by
      funext A;exact propext ((policy ..).trans (and_iff_right (show d.allowed from trivial)))
    have q := h Site Unit tune d trivial
    rw [e] at q;exact lower _ _ q
  intro h X O g d p A e
  obtain ⟨l,u,v,w⟩ := behavioralCore g d p n A e
  exact ⟨l,Nat.le_trans u h,v,w⟩
end Adaptive

namespace Burst
open Rates JointRate Five
def alternating (t : Nat) := if t%2=0 then 2 else 0
def can (g : Trace) :=
  ∀ t,service 0 0 (earlier 0 0 2 1 2) (laterSlots 0 0 2 1 2)
    0 (peak (fun i => g i + 1) (steady 2) t) (stream 2 1)

theorem different : (∀ t,alternating t + alternating (t+1)=2) ∧
    can (steady 1) ∧ ¬can alternating := by
  refine ⟨?_,(constantIff 0 0 2 1 2 0 1 1 1 2 (by decide)).mpr (by decide),?_⟩
  · intro t;unfold alternating;split <;> split <;> omega
  intro u
  have f := (exactCapacity (clockSplit 0 0 2 1 2 (by decide))).mp (u 0)
  exact (by decide : ¬3 ≤ bound 0 0 2 1 2 0) f
end Burst
