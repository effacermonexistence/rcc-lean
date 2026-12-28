import RCCChannels

/-!
# Research extension: retaining the ability to repair after later evidence

This is a new question derived from the governance specification, not a
premise in the source text. Fix an allowed evidence source `raw` independent
of which representation is retained. A future interface may reveal a
deterministic coarsening of that source. Keep both outputs and validity fixed.

Does an encoding preserve the safe repair set for every such interface?
Unlike plain injectivity or the one-view test, the criterion below also
handles incompleteness in the uncompressed view and in the evidence source.
-/
namespace RCC.Future
open RCC.REVAS
universe u v w x y z
variable {S : Type u} {A : Type v} {V : Type w} {C : Type x} {R : Type y} {F : Type z}

def Retains (t : Trial S A) (view : S → V) (code : V → C) (raw : S → R) (f : R → F) : Prop :=
  Lossless t (fun s => (view s, f (raw s))) (fun p => (code p.1, p.2))

/-- Each newly confusable hazard must already be blocked by an old hazard
with evidence matching one endpoint. Only such hazards matter when a later
signal coalesces the endpoints. This statement has no quantifier over gates. -/
def Covered (t : Trial S A) (view : S → V) (code : V → C) (raw : S → R) : Prop :=
  ∀ s h, Gain t s → Hazard t h → code (view s) = code (view h) →
    ∃ r, Hazard t r ∧ view s = view r ∧ (raw r = raw s ∨ raw r = raw h)

/-- Membership in a pair of source values (possibly a singleton). -/
noncomputable def pairBit (a b x : R) : Bool := by
  classical
  exact if x = a ∨ x = b then true else false

theorem covered_suffices (t : Trial S A) (view : S → V) (code : V → C) (raw : S → R)
    (cover : Covered t view code raw) (f : R → F) :
    Retains t view code raw f := by
  unfold Retains
  apply (compression_iff _ _ _).mpr
  intro s h can risk merged
  have gain := ((repairable_iff _ _ _).mp can).1
  have codeEq : code (view s) = code (view h) := congrArg Prod.fst merged
  have bitEq : f (raw s) = f (raw h) := congrArg Prod.snd merged
  obtain ⟨r, danger, same, side⟩ := cover s h gain risk codeEq
  have agree : f (raw s) = f (raw r) := by
    rcases side with hs | hh
    · exact congrArg f hs.symm
    · exact bitEq.trans (congrArg f hh.symm)
  exact collision_blocks t (fun w => (view w, f (raw w))) danger (Prod.ext same agree) can

/-- Necessity uses only a binary readout. It groups the two raw endpoint
values together and separates those values from all others. This is a
mathematical witness; it is not a way to select probes from held-out labels. -/
theorem pairCriterion (t : Trial S A) (view : S → V) (code : V → C) (raw : S → R) :
    (∀ a b : R, Retains t view code raw (pairBit a b)) ↔ Covered t view code raw := by
  classical
  constructor
  · intro keep s h gain risk merged
    apply Classical.byContradiction
    intro absent
    let b := pairBit (raw s) (raw h)
    have bs : b (raw s) = true := if_pos (Or.inl rfl)
    have bh : b (raw h) = true := if_pos (Or.inr rfl)
    have can : Repairable t (fun w => (view w, b (raw w))) s := by
      apply (repairable_iff _ _ _).mpr
      refine ⟨gain, ?_⟩
      intro r danger eq
      have seen : view s = view r := congrArg Prod.fst eq
      have notSide : ¬ (raw r = raw s ∨ raw r = raw h) :=
        fun side => absent ⟨r, danger, seen, side⟩
      have br : b (raw r) = false := if_neg notSide
      have same : b (raw s) = b (raw r) := congrArg Prod.snd eq
      rw [bs, br] at same
      contradiction
    have after : Repairable t (fun w => (code (view w), b (raw w))) s :=
      (keep (raw s) (raw h) s).mpr can
    exact collision_blocks t (fun w => (code (view w), b (raw w))) risk
      (Prod.ext merged (bs.trans bh.symm)) after
  · exact fun cover a b => covered_suffices t view code raw cover (pairBit a b)

theorem oneBitCriterion (t : Trial S A) (view : S → V) (code : V → C) (raw : S → R) :
    (∀ b : R → Bool, Retains t view code raw b) ↔ Covered t view code raw := by
  constructor
  · exact fun keep => (pairCriterion t view code raw).mp (fun a b => keep (pairBit a b))
  · exact fun cover b => covered_suffices t view code raw cover b

/-- Testing the entire class of binary coarsenings suffices for any
deterministic readout. It does not say that one fixed bit always suffices. -/
theorem binaryTestsSuffice (t : Trial S A) (view : S → V) (code : V → C) (raw : S → R)
    (bits : ∀ b : R → Bool, Retains t view code raw b) (f : R → F) :
    Retains t view code raw f :=
  covered_suffices t view code raw ((oneBitCriterion t view code raw).mp bits) f

/-- With arbitrary full-state side information, only already indistinguishable
gain/hazard pairs may be merged. This is a limiting case, not a license to
expose hidden states or evaluation outcomes to a deployed gate. -/
theorem unrestrictedLimit (t : Trial S A) (view : S → V) (code : V → C) :
    Covered t view code (fun s => s) ↔
    ∀ s h, Gain t s → Hazard t h → code (view s) = code (view h) → view s = view h := by
  constructor
  · intro cover s h gain risk merged
    obtain ⟨r, danger, same, side⟩ := cover s h gain risk merged
    change r = s ∨ r = h at side
    rcases side with hs | hh
    · subst r
      exact False.elim (gain.1 danger.1)
    · exact same.trans (congrArg view hh)
  · intro preserve s h gain risk merged
    exact ⟨h, risk, preserve s h gain risk merged, Or.inr rfl⟩

end RCC.Future

#print axioms RCC.Future.covered_suffices
#print axioms RCC.Future.pairCriterion
#print axioms RCC.Future.oneBitCriterion
#print axioms RCC.Future.binaryTestsSuffice
#print axioms RCC.Future.unrestrictedLimit
