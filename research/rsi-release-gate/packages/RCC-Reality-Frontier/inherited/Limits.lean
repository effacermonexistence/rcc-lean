import Unified
open Dynamic
namespace Limits
variable {S D : Type}

-- All feasible levels form a prefix. Its last member is computable by a local crossing.
theorem crossing (g : Nat → Game S D) (s : S) (r : Nat)
 (nest : ∀ k l, k ≤ l → ∀ X t, Can (g l) X t → Can (g k) X t) :
 Boundary g s r ↔ Win (g r) s ∧ ¬Win (g (r+1)) s := by
 constructor
 · rintro ⟨a,b⟩
   exact ⟨a,fun bad => by have := b _ bad; omega⟩
 · rintro ⟨a,b⟩
   refine ⟨a,fun k hk => ?_⟩
   exact Nat.le_of_not_gt (fun h => b (transfer _ _ (nest _ _ h) s hk))

-- Monotone counterfactual utility: more intelligence alone imposes no monotonicity.
def toy (threshold : Nat) (level : Nat) : Game Unit Unit where
 ok _ _ := level ≤ threshold
 step _ _ _ := True

theorem anyTrajectory (u : Nat → Nat) (v : Nat) :
 Boundary (toy (u v)) () (u v) := by
 constructor
 · exact ⟨fun _ => True,trivial, fun _ _ =>
    ⟨(),Nat.le_refl _,⟨(),trivial⟩,fun _ _ => trivial⟩⟩
 · intro k h
   obtain ⟨_,a,_⟩ := (fixed _ _).mp h
   exact a

-- Generic bounded recovery, all branches must terminate at a designated target.
def Recover (g : Game S D) (goal : S → Prop) : Nat → S → Prop
 | 0 => goal
 | t+1 => fun s => goal s ∨ Can g (Recover g goal t) s

def Trap (g : Game S D) (goal : S → Prop) (X : S → Prop) :=
 ∀ s, X s → ¬goal s ∧ ∀ d, g.ok s d → (∃ t,g.step s d t) → ∃ t,g.step s d t ∧ X t

theorem trapIff (g : Game S D) (goal : S → Prop) (n : Nat)
 (sat : ∀ s, Recover g goal (n+1) s → Recover g goal n s) (s : S) :
 ¬Recover g goal n s ↔ ∃ X, X s ∧ Trap g goal X := by
 constructor
 · intro miss
   refine ⟨fun t => ¬Recover g goal n t,miss,?_⟩
   intro t ht
   refine ⟨fun h => ht (sat _ (Or.inl h)),?_⟩
   intro d a b
   apply Classical.byContradiction
   intro bad
   exact ht (sat _ (Or.inr ⟨d,a,b,fun u hu =>
     Classical.byContradiction (fun v => bad ⟨u,hu,v⟩)⟩))
 · rintro ⟨X,h,k⟩
   have aux : ∀ i t, X t → ¬Recover g goal i t := by
     intro i
     induction i with
     | zero => exact fun t ht => (k t ht).1
     | succ i ih =>
       intro t ht
       rw [Recover]
       rintro (target|⟨d,a,b,z⟩)
       · exact (k t ht).1 target
       · obtain ⟨u,hu,hx⟩ := (k t ht).2 d a b
         exact ih u hx (z _ hu)
   exact aux _ _ h

-- Indistinguishable worlds with no common action do not admit a one-symbol repair.
theorem stalePair : (∀ x : Bool, ∃ a : Bool, a = x) ∧
 (¬∃ a : Bool, ∀ x : Bool, a = x) := by decide
end Limits
