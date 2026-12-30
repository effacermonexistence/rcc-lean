import Bridge
namespace JointSlope
open JointRate JointBridge
def Running (m : Nat) (F : Trace) (q : Nat) :=
  issued [false,true] 0 (2*m) 1 (steady q) (boost m) (fun t => F (t*q))
def Step (k : Nat) (F : Trace) := ∀ x,F (x+1) ≤ F x + k

theorem test (m : Nat) (pos : 1≤m) (F : Trace) (start : F 0=0) (mono : Rising F) (q : Nat) :
    Running m F q ↔ q≤m ∧ (2*q≤m+1 ∨ 2*q≤F q+1) := by
  rw [Running,physicalRate (by decide) 1 _ _ _ rfl,menu _ _ pos F start mono]

-- The carry-in peak rises by two units per unit of exact pace.
-- Recovery of feasibility after a failing rate therefore needs a jump >2.
theorem downClosed (m : Nat) (pos : 1≤m) (F : Trace) (start : F 0=0)
    (mono : Rising F) (cap : Step 2 F) (q r : Nat) (l : q≤r) :
    Running m F r → Running m F q := by
  rw [test m pos F start mono,test m pos F start mono]
  have k : F r + 2*q ≤ F q + 2*r := by
    induction l with
    | refl => omega
    | @step i _ ih => have e : F i.succ ≤ F i + 2 := cap i; omega
  omega

-- Conversely, three is enough to represent any pattern on the upper band.
theorem sharpThree (m : Nat) (pos : 1≤m) (P : Nat → Bool) :
    ∃ F : Trace,F 0=0 ∧ Rising F ∧ Step 3 F ∧ (∀ x,F x≤2*m-1) ∧
      ∀ q,Running m F q ↔ q≤m ∧ (2*q≤m+1 ∨ P q=true) := by
  let F : Trace := fun x => min (2*m-1) (if P x then 2*x-1 else 2*x-2)
  have z : F 0=0 := by unfold F;split <;> omega
  have a : Rising F := by
    intro i j l
    by_cases h : i=j
    · subst j;exact Nat.le_refl _
    unfold F;split <;> split <;> omega
  have b : Step 3 F := by
    intro i;unfold F;split <;> split <;> omega
  refine ⟨F,z,a,b,fun _ => Nat.min_le_left _ _,?_⟩
  intro q
  rw [test m pos F z a q]
  unfold F
  cases e : P q <;> simp <;> omega

theorem jumpWitness :
    ∃ F, F 0=0 ∧ Rising F ∧ Step 3 F ∧
      Running 5 F 5 ∧ ¬Running 5 F 4 ∧ ¬Step 2 F := by
  obtain ⟨F,a,b,c,_,k⟩ := sharpThree 5 (by decide) (fun x => decide (x=5))
  have yes := (k 5).mpr (by decide)
  have no : ¬Running 5 F 4 := fun e => (by decide : ¬(4≤5 ∧ (2*4≤5+1 ∨ decide (4=5)=true))) ((k 4).mp e)
  exact ⟨F,a,b,c,yes,no,fun e => no (downClosed 5 (by decide) F a b e 4 5 (by decide) yes)⟩

-- Deadline comparison after a permitted repair. The prefix guard remains
-- independent. Use the non-subtractive form to include widened cells.
theorem worth (old new B H extra harm time : Nat) (stock : H≤B) (cost : harm≤H) :
    time + Drain.Code.duration new (B+extra) (H-harm) < Drain.Code.duration old B H ↔
      time + new*(B-H) + new*extra + new*harm < old*(B-H) + harm := by
  unfold Drain.Code.duration
  rw [show B+extra-(H-harm)=B-H+extra+harm by omega,Nat.mul_add new,
      Nat.mul_add new (B-H)]
  omega
end JointSlope
