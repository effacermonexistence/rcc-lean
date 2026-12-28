import RCCFutureEvidence

/-!
# Two compressions of the very same five worlds

Same counts, same gain/hazard composition per compressed symbol, identical
repair sets at both endpoints. Only one survives every deterministic readout.
-/
namespace RCC.Separation
open RCC.REVAS RCC.Future

inductive World where
  | easy | hard | old | shadow | other
open World

def answer : World → Bool
  | easy | hard => true
  | _ => false

def t : Trial World Bool where
  base := fun _ => false
  candidate := fun _ => true
  valid := fun s b => b = answer s

def v : World → Nat
  | easy => 0
  | hard | old => 1
  | shadow => 2
  | other => 3

def r : World → Nat
  | easy | hard => 0
  | old | shadow => 1
  | other => 2

def left (n : Nat) : Nat := if n == 0 then 0 else if n == 3 then 2 else 1
def right (n : Nat) : Nat := if n == 0 then 0 else if n == 2 then 2 else 1
def bit (x : Nat) : Bool := x == 1
def flip : World → World
  | shadow => other
  | other => shadow
  | x => x

/-- Stronger than equal totals: a label-preserving bijection matches
the encoded observations, without claiming preservation of the raw signal. -/
theorem staticMatch (w : World) :
    flip (flip w) = w ∧ answer w = answer (flip w) ∧ left (v w) = right (v (flip w)) := by
  cases w <;> exact ⟨rfl,rfl,rfl⟩

private theorem gains (s : World) (g : Gain t s) : s = easy ∨ s = hard := by
  cases s with
  | easy => exact Or.inl rfl
  | hard => exact Or.inr rfl
  | old | shadow | other => exact False.elim (g.1 rfl)

private theorem risks (s : World) (g : Hazard t s) : s = old ∨ s = shadow ∨ s = other := by
  cases s with
  | easy | hard => exact False.elim (g.2 rfl)
  | old => exact Or.inl rfl
  | shadow => exact Or.inr (Or.inl rfl)
  | other => exact Or.inr (Or.inr rfl)

private theorem oldRisk : Hazard t old :=
  ⟨rfl, by change true ≠ false; decide⟩

theorem leftAlways (D : Type) (f : Nat → D) : Retains t v left r f := by
  refine covered_suffices t v left r ?_ f
  intro s h gain risk eq
  rcases gains s gain with a | a <;> subst s
  · have no : left (v easy) ≠ left (v h) := by
      rcases risks h risk with e | e | e <;> subst h <;> decide
    exact False.elim (no eq)
  · rcases risks h risk with e | e | e <;> subst h
    · exact ⟨old, oldRisk, rfl, Or.inr rfl⟩
    · exact ⟨old, oldRisk, rfl, Or.inr rfl⟩
    · have no : left (v hard) ≠ left (v other) := by decide
      exact False.elim (no eq)

theorem rightNoSignal : Lossless t v right := by
  apply (compression_iff _ _ _).mpr
  intro s h can risk
  have g := ((repairable_iff _ _ _).mp can).1
  rcases gains s g with a | a <;> subst s
  · rcases risks h risk with e | e | e <;> subst h <;> decide
  · exact False.elim (collision_blocks t v (s := hard) oldRisk rfl can)

theorem rightFullSignal : Retains t v right r (fun x => x) := by
  unfold Retains
  apply (compression_iff _ _ _).mpr
  intro s h can risk
  have g := ((repairable_iff _ _ _).mp can).1
  rcases gains s g with a | a <;> subst s <;>
    rcases risks h risk with e | e | e <;> subst h <;> decide

theorem bitSeparates :
    Repairable t (fun s => (left (v s), bit (r s))) hard ∧
    ¬ Repairable t (fun s => (right (v s), bit (r s))) hard := by
  constructor
  · apply (repairable_iff _ _ _).mpr
    refine ⟨⟨by change false ≠ true; decide, rfl⟩, ?_⟩
    intro h risk
    rcases risks h risk with e | e | e <;> subst h <;> decide
  · have bad : Hazard t other := ⟨rfl, by change true ≠ false; decide⟩
    exact collision_blocks t (fun s => (right (v s), bit (r s))) (s := hard) bad rfl

end RCC.Separation

#print axioms RCC.Separation.staticMatch
#print axioms RCC.Separation.leftAlways
#print axioms RCC.Separation.rightNoSignal
#print axioms RCC.Separation.rightFullSignal
#print axioms RCC.Separation.bitSeparates
