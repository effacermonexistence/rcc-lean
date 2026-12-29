import OnlineChain
import Stack
namespace Mutable.Cases
open Endo.Example Forecast Chain Rotation
-- New controller: at most two older sites can still be used.
theorem three (x : Lag) (a : bounded 2 x) :
    deployed (constantPlan 2) x dates ∧
    ∀ u, ((onlinePlan (constantPlan 2) x).p u)=Drift.track 3 :=
  ⟨(concrete _ _ _).mp ((online 2 x a).1),fun _ => rfl⟩

theorem oneTooFew :
    ¬feasible (bounded 2) dates (fun _ _ => 2) := by
  rw [frontier _ ⟨zero,fun _ => Nat.zero_le _⟩]
  intro a
  have h := a.2 zero (fun _ => Nat.zero_le _) 2
  rw [boundedCost 2 (x:=zero) (fun _ => Nat.zero_le _)] at h
  contradiction

theorem gap :
    (minimal arbitrary zero 9).length=10 ∧ (minimal (bounded 0) zero 9).length=1 :=
  unboundedGap 9

theorem costAtNine :
    (minimal (bounded 2) zero 9).length=3 :=
  boundedCost 2 (fun _ => Nat.zero_le _) 9

theorem impossible :
    ¬feasible arbitrary dates (fun _ _ => 1500) := by
  rw [frontier _ ⟨zero,trivial⟩]
  intro a
  have h := a.2 zero trivial 1500
  rw [allCost] at h
  contradiction

theorem short :
    ¬feasible (bounded 0) (fun i => if i=9 then 39 else 4*(i+1)) (fun _ _ => 10000) := by
  rw [frontier _ ⟨zero,fun _ => Nat.le_refl _⟩]
  intro a
  have h := a.1 9
  exact (by decide : ¬4*(9+1)≤39) h

-- Distinguish two contracts that permit exactly the same all-zero run.
theorem insideBoth : arbitrary zero ∧ bounded 0 zero :=
  ⟨trivial,fun _ => Nat.le_refl _⟩
theorem disjoint : Stack.protects Stack.jointLoss (fun x => x=false) ∧
    Stack.protects Stack.jointLoss (fun x => x=true) ∧
    ¬Stack.protects Stack.jointLoss (fun x => x=false ∧ x=true) := by
  refine ⟨(Stack.minimalOne false).1,(Stack.minimalOne true).1,?_⟩
  rw [Stack.twoChoices];decide
end Mutable.Cases
