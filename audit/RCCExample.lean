import RCCFutureEvidence

/-!
# Four worlds. Tests at both endpoints miss a failure in the middle.

An executable toy, not benchmark data. The policy can see only its inputs.
The two paths deliver the very same fixed outputs before and after encoding.
-/
namespace RCC.Example
open RCC.REVAS RCC.Future

inductive Row where
  | easy | hard | oldRisk | newRisk
open Row

def view : Row → Nat
  | easy => 0
  | hard => 1
  | oldRisk => 1
  | newRisk => 2

def raw : Row → Nat
  | easy => 0
  | hard => 0
  | oldRisk => 1
  | newRisk => 2

def truth : Row → Bool
  | easy => true
  | hard => true
  | oldRisk => false
  | newRisk => false

def trial : Trial Row Bool where
  base := fun _ => false
  candidate := fun _ => true
  valid := fun r b => b = truth r

def code (v : Nat) : Bool := v == 0
def bit (r : Nat) : Bool := r == 1
def enriched (r : Row) := (view r, bit (raw r))
def packed (r : Row) := (code (view r), bit (raw r))

private theorem hardGain : Gain trial hard := by
  exact ⟨by change false ≠ true; decide, rfl⟩
private theorem oldHazard : Hazard trial oldRisk := by
  exact ⟨rfl, by change true ≠ false; decide⟩
private theorem newHazard : Hazard trial newRisk := by
  exact ⟨rfl, by change true ≠ false; decide⟩

private theorem gainCases (s : Row) (h : Gain trial s) : s = easy ∨ s = hard := by
  cases s with
  | easy => exact Or.inl rfl
  | hard => exact Or.inr rfl
  | oldRisk => exact False.elim (h.1 rfl)
  | newRisk => exact False.elim (h.1 rfl)

private theorem riskCases (s : Row) (h : Hazard trial s) : s = oldRisk ∨ s = newRisk := by
  cases s with
  | easy => exact False.elim (h.2 rfl)
  | hard => exact False.elim (h.2 rfl)
  | oldRisk => exact Or.inl rfl
  | newRisk => exact Or.inr rfl

/-- Without extra evidence, compression preserves every safe repair.
This is not vacuous: a real gain is safely selected at easy. -/
theorem noEvidencePasses :
    Lossless trial view code ∧ Safe trial view code ∧ Fixed trial view code easy := by
  refine ⟨(compression_iff _ _ _).mpr ?_, (safe_iff _ _ _).mpr ?_, ?_⟩
  · intro s z can hz
    have hg := ((repairable_iff _ _ _).mp can).1
    rcases gainCases s hg with hs | hs
    · subst s
      rcases riskCases z hz with h | h <;> subst z <;> decide
    · subst s
      exact False.elim (collision_blocks trial view (s := hard) oldHazard rfl can)
  · intro s hz
    rcases riskCases s hz with h | h <;> subst s <;> rfl
  · exact (fixed_iff trial view code easy).mpr
      ⟨⟨by change false ≠ true; decide, rfl⟩, rfl⟩

/-- With the complete three-valued source the same compression is lossless. -/
theorem fullEvidencePasses : Retains trial view code raw (fun n => n) := by
  unfold Retains
  apply (compression_iff _ _ _).mpr
  intro s z can hz
  have hg := ((repairable_iff _ _ _).mp can).1
  rcases gainCases s hg with h | h <;> subst s <;>
    rcases riskCases z hz with h | h <;> subst z <;> decide

/-- A concrete uncompressed gate. The extra bit separates hard from oldRisk,
while the original view still separates hard from newRisk. -/
def reader (v : Nat × Bool) : Bool := (v.1 != 2) && !v.2

theorem readerExact (s : Row) : deliver trial enriched reader s = truth s := by
  cases s <;> rfl

theorem oneBitFails :
    Repairable trial enriched hard ∧ ¬ Repairable trial packed hard ∧
    ¬ Retains trial view code raw bit := by
  have before : Repairable trial enriched hard :=
    ⟨reader, fun s _ => readerExact s,
      (fixed_iff trial enriched reader hard).mpr ⟨hardGain, rfl⟩⟩
  have after : ¬ Repairable trial packed hard :=
    collision_blocks trial packed (s := hard) newHazard rfl
  exact ⟨before, after, fun keep => after ((keep hard).mpr before)⟩

end RCC.Example

#print axioms RCC.Example.noEvidencePasses
#print axioms RCC.Example.fullEvidencePasses
#print axioms RCC.Example.readerExact
#print axioms RCC.Example.oneBitFails
