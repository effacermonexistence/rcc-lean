/-!
# RCC / REVAS: the boundary for safe replacement

The locked baseline and candidate may depend on the world. A controller sees
only the declared pre-decision view. Correctness can allow multiple answers.
Theorems compare decisions with a fixed baseline under a fixed criterion.
Existential selectors are information bounds, NOT deployable validators.
-/

namespace RCC.REVAS
universe u v w
variable {S : Type u} {A : Type v} {V : Type w}

structure Trial (S : Type u) (A : Type v) where
  base : S → A
  candidate : S → A
  valid : S → A → Prop

abbrev Gate (V : Type w) := V → Bool

def Gain (t : Trial S A) (s : S) : Prop :=
  ¬ t.valid s (t.base s) ∧ t.valid s (t.candidate s)

def Hazard (t : Trial S A) (s : S) : Prop :=
  t.valid s (t.base s) ∧ ¬ t.valid s (t.candidate s)

def deliver (t : Trial S A) (view : S → V) (g : Gate V) (s : S) : A :=
  if g (view s) then t.candidate s else t.base s

def Safe (t : Trial S A) (view : S → V) (g : Gate V) : Prop :=
  ∀ s, t.valid s (t.base s) → t.valid s (deliver t view g s)

def Fixed (t : Trial S A) (view : S → V) (g : Gate V) (s : S) : Prop :=
  ¬ t.valid s (t.base s) ∧ t.valid s (deliver t view g s)

def Repairable (t : Trial S A) (view : S → V) (s : S) : Prop :=
  ∃ g, Safe t view g ∧ Fixed t view g s

def FullRepair (t : Trial S A) (view : S → V) : Prop :=
  ∃ g, Safe t view g ∧ ∀ s, Gain t s → Fixed t view g s

theorem safe_iff (t : Trial S A) (view : S → V) (g : Gate V) :
    Safe t view g ↔ ∀ s, Hazard t s → g (view s) = false := by
  constructor
  · intro safe s risk
    cases hg : g (view s) with
    | false => rfl
    | true =>
      have ok := safe s risk.1
      rw [deliver, if_pos hg] at ok
      exact False.elim (risk.2 ok)
  · intro blocked s baseOK
    unfold deliver
    split
    · rename_i accepted
      apply Classical.byContradiction
      intro bad
      have hb := blocked s ⟨baseOK, bad⟩
      rw [accepted] at hb
      contradiction
    · exact baseOK

theorem fixed_iff (t : Trial S A) (view : S → V) (g : Gate V) (s : S) :
    Fixed t view g s ↔ Gain t s ∧ g (view s) = true := by
  constructor
  · intro fixed
    obtain ⟨bad, ok⟩ := fixed
    unfold deliver at ok
    split at ok
    · rename_i accepted
      exact ⟨⟨bad, ok⟩, accepted⟩
    · exact False.elim (bad ok)
  · rintro ⟨gain, accepted⟩
    exact ⟨gain.1, by rw [deliver, if_pos accepted]; exact gain.2⟩

/-- A gate-independent upper bound. One collision blocks a safe repair even
when the same candidate is a genuine improvement in the first world. -/
theorem collision_blocks (t : Trial S A) (view : S → V) {s z : S}
    (hz : Hazard t z) (same : view s = view z) : ¬ Repairable t view s := by
  rintro ⟨g, safe, fixed⟩
  have a := ((fixed_iff t view g s).mp fixed).2
  rw [same, (safe_iff t view g).mp safe z hz] at a
  contradiction

/-- The exact set of gains achievable without sacrificing any baseline success.
No requirement to distinguish two gains, or a gain from a neutral state. -/
theorem repairable_iff (t : Trial S A) (view : S → V) (s : S) :
    Repairable t view s ↔ Gain t s ∧ ∀ z, Hazard t z → view s ≠ view z := by
  classical
  constructor
  · intro h
    have sep : ∀ z, Hazard t z → view s ≠ view z :=
      fun _ hz same => collision_blocks t view hz same h
    obtain ⟨g, _, fixed⟩ := h
    exact ⟨((fixed_iff t view g s).mp fixed).1, sep⟩
  · rintro ⟨gain, sep⟩
    let g : Gate V := fun v => if view s = v then true else false
    refine ⟨g, (safe_iff t view g).mpr ?_, (fixed_iff t view g s).mpr ⟨gain, ?_⟩⟩
    · intro z hz
      exact if_neg (sep z hz)
    · exact if_pos rfl

/-- One gate simultaneously realizes the upper bound, not a different gate
per request. The proof quantifies over all possible hazardous worlds; that
specification is not an authorized source of labels at run time. -/
theorem jointMaximum (t : Trial S A) (view : S → V) :
    ∃ g, Safe t view g ∧ ∀ s, Fixed t view g s ↔ Repairable t view s := by
  classical
  let g : Gate V := fun v => if ∀ z, Hazard t z → v ≠ view z then true else false
  have safe : Safe t view g := by
    apply (safe_iff t view g).mpr
    intro z hz
    exact if_neg (fun h => h z hz rfl)
  refine ⟨g, safe, ?_⟩
  intro s
  constructor
  · exact fun fixed => ⟨g, safe, fixed⟩
  · intro h
    obtain ⟨gain, sep⟩ := (repairable_iff t view s).mp h
    exact (fixed_iff t view g s).mpr ⟨gain, if_pos sep⟩

/-- When can one view-only gate keep every possible gain with zero regressions? -/
theorem fullRepair_iff (t : Trial S A) (view : S → V) :
    FullRepair t view ↔ ∀ s z, Gain t s → Hazard t z → view s ≠ view z := by
  constructor
  · rintro ⟨g, safe, allFixed⟩ s z gain risk same
    exact collision_blocks t view risk same ⟨g, safe, allFixed s gain⟩
  · intro sep
    obtain ⟨g, safe, maximum⟩ := jointMaximum t view
    exact ⟨g, safe, fun s gain => (maximum s).mpr ((repairable_iff t view s).mpr
      ⟨gain, fun z => sep s z gain⟩)⟩

end RCC.REVAS

#print axioms RCC.REVAS.safe_iff
#print axioms RCC.REVAS.fixed_iff
#print axioms RCC.REVAS.collision_blocks
#print axioms RCC.REVAS.repairable_iff
#print axioms RCC.REVAS.jointMaximum
#print axioms RCC.REVAS.fullRepair_iff
