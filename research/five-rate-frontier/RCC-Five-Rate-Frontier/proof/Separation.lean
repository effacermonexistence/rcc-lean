import Thresholds
namespace Correlation
open Coupled JointRate
abbrev X := Bool × Bool
def clock (i : Nat) := i+2
theorem tick : Rising clock := fun _ _ h => Nat.add_le_add_right h 2
def bill (m : Nat) (x : X) := if x.2 then 2*m else m
def opposed (m : Nat) (x : X) := if x.2 then 0 else m
def aligned (m : Nat) (x : X) := if x.2 then m else 0
def swap (x : X) : X := (x.1,!x.2)

theorem marginals (m : Nat) (x : X) :
    swap (swap x)=x ∧ (swap x).1=x.1 ∧ aligned m (swap x)=opposed m x := by
  rcases x with ⟨z,h⟩;cases h <;> simp [swap,aligned,opposed]

theorem easy (m n : Nat) :
    Works Prod.fst (opposed m) (bill m) clock n 0 ↔ 2*m≤n := by
  rw [Coupled.exact _ _ _ _ tick]
  constructor
  · intro s;exact s.1 (true,true)
  intro k
  refine ⟨fun x => ?_,fun x y _ i _ e => ?_⟩
  · unfold bill;split <;> omega
  unfold bill;unfold clock opposed at e
  cases hx : x.2 <;> cases hy : y.2 <;> simp [hx,hy] at e ⊢ <;> omega

theorem hard (m n : Nat) :
    Works Prod.fst (aligned m) (bill m) clock n 0 ↔ 3*m≤n := by
  rw [Coupled.exact _ _ _ _ tick]
  constructor
  · intro s
    have z : 2*m≤n := s.1 (true,true)
    by_cases t : m=0
    · omega
    have w := s.2 (false,true) (true,true) (by decide) (2*m-1) (by omega)
      (by change 2*m-1+2≤m+m+1;omega)
    change 2*m+2*m+(2*m-1+1-0)≤2*n at w
    omega
  intro k
  refine ⟨fun x => ?_,fun x y _ i _ e => ?_⟩
  · unfold bill;split <;> omega
  unfold bill;unfold clock aligned at e
  cases hx : x.2 <;> cases hy : y.2 <;> simp [hx,hy] at e ⊢ <;> omega

theorem gap (m : Nat) (p : 0<m) :
    Works Prod.fst (opposed m) (bill m) clock (2*m) 0 ∧
    ¬Works Prod.fst (aligned m) (bill m) clock (2*m) 0 := by
  rw [easy,hard];omega
end Correlation

namespace Feedback
open Coupled JointRate
-- A blind pulse precedes a chosen sensing regime. 'none' is a shared pulse.
-- No further action-dependent change after that first pulse.
def slots (i : Nat) := 2*(i+1)
theorem rising : Rising slots := by intro i j e;unfold slots;omega
def full (a : Option Bool) (B f : Nat) :=
  ∃ d : DriftBits.Protocol, ∃ p : CommonDeadline.Plan (List Bool),
    ∀ x l,DriftBits.path x d none f l →
      Drain.Code.useful (a :: CommonDeadline.run (@signal Bool slots) p (x,l) B) B 1 x

theorem privateSafe (B : Nat) (z : Bool) : full (some z) B 0 := by
  have ok : Works id (fun _ => 0) (fun x => if x=z then B-1 else B) slots B 1 := by
    rw [Coupled.exact _ _ _ _ rising]
    refine ⟨fun x => ?_,fun _ _ _ i _ e => ?_⟩
    · dsimp only;split <;> omega
    change 2*(i+1)≤0+0+1 at e;omega
  obtain ⟨d,p,h⟩ := ok
  refine ⟨d,p,fun x l v => ?_⟩
  rw [Reveal.Tree.soloPulse]
  exact h x l v

theorem sharedIff (B f : Nat) :
    full none B f ↔ 2*(B-1)+min B f ≤ 2*B := by
  have e : full none B f ↔ Works id (fun _ => f) (fun _ => B-1) slots B 0 := by
    unfold full Works
    simp only [Reveal.Tree.boost,id_eq]
  rw [e,Coupled.exact _ _ _ _ rising]
  constructor
  · intro t
    by_cases h : min B f=0
    · omega
    have k := t.2 false true (by decide) (min B f-1) (by omega)
      (by change 2*(min B f-1+1)≤f+f+1;omega)
    dsimp only at k
    omega
  intro h
  refine ⟨fun _ => Nat.sub_le _ _, fun _ _ _ i k q => ?_⟩
  change 2*(i+1)≤f+f+1 at q
  dsimp only
  omega

theorem reversal (B f : Nat) (p : 3≤B) :
    (full (some false) B 0 ∧ ¬full none B f) ↔ 3≤f := by
  rw [sharedIff,and_iff_right (privateSafe B false)];omega
end Feedback
