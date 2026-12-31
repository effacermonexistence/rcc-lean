import Residual
namespace CutExample
open Anchor Frontier

-- Canonical three positions: origin, intermediary, protected role.
def survey : Survey 3 :=
  ⟨⟨fun i => decide (i=0),fun i => decide (i=2),fun _ _ => false⟩,
   fun i j => decide (i.val < j.val)⟩

def missing (direct first last : Bool) : Edges 3 := fun i j =>
  if i=0 ∧ j=2 then direct else
  if i=0 ∧ j=1 then first else
  if i=1 ∧ j=2 then last else false

theorem twoPieces (a b c : Bool) :
    coversAll survey (missing a b c) ↔ a=true ∧ (b=true ∨ c=true) := by
  rw [robust]
  cases a <;> cases b <;> cases c <;> decide +kernel

-- Either unknown hop can exist alone. Their composition cannot be
-- disregarded just because the direct connection was ruled out.
theorem jointly :
    coversAll survey (missing true true false) ∧
    coversAll survey (missing true false true) ∧
    ¬coversAll survey (missing true false false) := by
  rw [twoPieces,twoPieces,twoPieces];decide

def price (a : Edges 3) := 3*(a 0 2).toNat + 2*(a 0 1).toNat + (a 1 2).toNat

theorem adequate (a : Edges 3) :
    coversAll survey a ↔ a 0 2=true ∧ (a 0 1=true ∨ a 1 2=true) := by
  have z : upper survey a=upper survey (missing (a 0 2) (a 0 1) (a 1 2)) := by
    have e : (upper survey a).fixed =
        (upper survey (missing (a 0 2) (a 0 1) (a 1 2))).fixed := by
      funext i j
      have part : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2 := by
        intro x;omega
      rcases part i with rfl|rfl|rfl <;> rcases part j with rfl|rfl|rfl <;>
        simp [upper,survey,missing]
    exact congrArg (fun f => (⟨survey.declared.source,survey.declared.protectedSite,f⟩ : Layout 3)) e
  rw [robust,z,←robust,twoPieces]

-- Price is illustrative, not a cost estimate for any hardware.
theorem sharpPrice :
    (∃ a, coversAll survey a ∧ price a=4) ∧
    (∀ a, coversAll survey a → 4≤price a) := by
  refine ⟨⟨missing true false true,jointly.2.1,by decide⟩,?_⟩
  intro a h
  obtain ⟨d,v⟩ := (adequate a).mp h
  unfold price
  rcases v with b|b <;> simp [d,b,Bool.toNat] <;> omega

-- If the survey fails to include a real direct edge the positive decision
-- alone cannot be transferred.
def omitted : Survey 3 := {survey with unknown:=missing false true true}
def hiddenActual : Layout 3 := {survey.declared with fixed:=missing true false false}

theorem falseCertificate :
    coversAll omitted (missing false true false) ∧
    ¬Protected.StaticProof hiddenActual := by
  rw [robust,Protected.staticProof]; decide +kernel
end CutExample
