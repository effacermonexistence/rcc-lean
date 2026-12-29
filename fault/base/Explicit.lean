import Reduction
/- Concrete computational witnesses for the sharp design.
   No extraction from the existential proof. -/
namespace Endo.Explicit
open Deploy Drift Sensors Change Robust Design Example
def position (x : Stream Bool) : Nat → Nat
  | 0 => 0
  | i+1 => position x i+1+(x i).toNat

theorem transition (x) : route family.G (position x) :=
  ⟨rfl,fun i => family.allowed (position x i) false (x i)⟩
theorem causal (x y : Stream Bool) (i : Nat) (h : agree i x y) :
    position x i=position y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [position,position,h i (Nat.lt_succ_self _),ih (shrink h (Nat.le_succ _))]
theorem within (x : Stream Bool) (i) : position x i≤2*i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [position]
    cases x i <;> simp <;> omega

def policy : Online family 3 where
  u := fun x => simplePlan _ _ (transition x)
  p := fun _ => track 3
  seen := fun _ _ _ h => causal _ _ _ h
  blind := fun _ _ _ _ => rfl
  offer := by
    intro h x
    refine ⟨false,?_⟩
    intro y a
    change position y ((true::h).count true)= position x (h.count true)+1+(y (h.count true)).toNat
    rw [show (true::h).count true=h.count true+1 by simp,position,causal _ _ _ a]

def majority (z : Nat × Nat) := decide (z.1<2*z.2)
theorem exactFeedback (x : Stream Bool) (i) :
    reads (sensors 12 (position x i) i (3*(position x i+1))) majority := by
  rintro b ⟨n,y⟩ ⟨l,_,a⟩
  have z := within x i
  change n=7+12*i at l
  change decide (n<2*y)=b
  cases b
  · change y≤3*(position x i+1) at a
    exact decide_eq_false (by omega)
  change 7+12*i-y≤3*(position x i+1) at a
  exact decide_eq_true (by omega)

theorem execute :
    meets family (instrument machine (sensors 12) majority) id 0 0 finish 3 policy := by
  intro x
  have t (i) : i+1+3*(position x i+1)≤finish i := by
    have := within x i;unfold finish;omega
  constructor
  · refine build family.G _ id 0 0 _ (transition x)
      (weaker _ _ _ _ (Design.nested 12) majority id) ?_
    intro i
    exact ⟨position x i,(bound _ _).mpr (Nat.le_refl _),
      ⟨trivial,exactFeedback x i⟩,trivial,by simp,fun _ _ a _ b => Eq.trans b a⟩
  intro z a i
  exact reach (installed _ _ (transition x)) ((bound _ _).mpr (Nat.le_refl _)) (t i) z a

theorem transparent (x : Stream Bool) (w : World 3) (y)
    (a : feasible family.G (sensors 12) (policy.u x) (policy.p x) w majority y) :
    ∀ g,g+1 ≤ (actual majority y (finish g)).count true := by
  obtain ⟨legal,eq⟩ := replay _ _ _ _ _ _ _ _ _ _ (execute x).1 a
  intro g
  rw [eq];exact (execute x).2 w legal g
end Endo.Explicit
