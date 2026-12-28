import RCCFutureEvidence

/-!
# Minimum robust code alphabet

We compare arbitrary (not necessarily computable) functions with a fixed
trial and a fixed auxiliary source. The minimum alphabet is described by
mutual bounds, without assuming finiteness or enumerating disclosure maps.
-/
namespace RCC.Alphabet
open RCC.Future RCC.REVAS
variable {V R S A C : Type}

structure Layout (V R : Type) where
  danger : V → R → Prop
  active : V → Prop

def support (t : Trial S A) (v : S → V) (r : S → R) (x : V) (a : R) : Prop :=
  ∃ h, Hazard t h ∧ v h = x ∧ r h = a

def layout (t : Trial S A) (v : S → V) (r : S → R) : Layout V R where
  danger := support t v r
  active := fun x => ∃ s, Gain t s ∧ v s = x ∧ ¬ support t v r x (r s)

def Fits (l : Layout V R) (x y : V) : Prop :=
  ∀ a, l.danger x a → l.danger y a

/-- An active view cannot acquire any new hazard value from a merged view. -/
def Compatible (l : Layout V R) (c : V → C) : Prop :=
  ∀ x y, l.active x → c x = c y → Fits l y x

theorem supportCriterion (t : Trial S A) (v : S → V) (c : V → C) (r : S → R) :
    Covered t v c r ↔ Compatible (layout t v r) c := by
  constructor
  · intro cover x y active same a risk
    obtain ⟨s, gain, sx, absent⟩ := active
    obtain ⟨h, hazard, hy, ha⟩ := risk
    have eq : c (v s) = c (v h) := by rw [sx, hy, same]
    obtain ⟨w, hw, matchV, either⟩ := cover s h gain hazard eq
    rcases either with e | e
    · exact False.elim (absent ⟨w, hw, matchV.symm.trans sx, e⟩)
    · exact ⟨w, hw, matchV.symm.trans sx, e.trans ha⟩
  · intro safe s h gain hazard merged
    by_cases hs : support t v r (v s) (r s)
    · obtain ⟨w, hw, eq, e⟩ := hs
      exact ⟨w, hw, eq.symm, Or.inl e⟩
    · have active : (layout t v r).active (v s) := ⟨s, gain, rfl, hs⟩
      obtain ⟨w, hw, eq, e⟩ := safe (v s) (v h) active merged (r h)
        ⟨h, hazard, rfl, rfl⟩
      exact ⟨w, hw, eq.symm, Or.inr e⟩

def Orphan (l : Layout V R) (x : V) : Prop :=
  ¬ ∃ y, l.active y ∧ Fits l x y

/-- One label per distinct active support, plus a single extra label
if and only if some view fits none of the active supports. -/
inductive Palette (l : Layout V R) where
  | live (p : R → Prop) (hp : ∃ x, l.active x ∧ l.danger x = p)
  | extra (needed : ∃ x, Orphan l x)

def Allowed (l : Layout V R) (x : V) : Palette l → Prop
  | .live p _ => (l.active x → l.danger x = p) ∧ (∀ a, l.danger x a → p a)
  | .extra _ => Orphan l x

private theorem extraInactive (l : Layout V R) (x : V) (h : Orphan l x) :
    ¬ l.active x :=
  fun a => h ⟨x, a, fun _ hx => hx⟩

private theorem place (l : Layout V R) (x : V) : ∃ k : Palette l, Allowed l x k := by
  by_cases hx : l.active x
  · exact ⟨.live (l.danger x) ⟨x, hx, rfl⟩, fun _ => rfl, fun _ h => h⟩
  · by_cases can : ∃ y, l.active y ∧ Fits l x y
    · obtain ⟨y, hy, sub⟩ := can
      exact ⟨.live (l.danger y) ⟨y, hy, rfl⟩, fun a => False.elim (hx a), sub⟩
    · exact ⟨.extra ⟨x, can⟩, can⟩

theorem achievable (l : Layout V R) :
    ∃ c : V → Palette l, Compatible l c := by
  let c := fun x => Classical.choose (place l x)
  have placed : ∀ x, Allowed l x (c x) := fun x => Classical.choose_spec (place l x)
  refine ⟨c, ?_⟩
  intro x y active eq
  have ax := placed x
  have ay := placed y
  rw [← eq] at ay
  cases k : c x with
  | live p hp =>
    rw [k] at ax ay
    intro a h
    have ep : l.danger x = p := ax.1 active
    rw [ep]
    exact ay.2 a h
  | extra _ =>
    rw [k] at ax
    exact False.elim (extraInactive l x ax active)

def Represents (l : Layout V R) (x : V) : Palette l → Prop
  | .live p _ => l.active x ∧ l.danger x = p
  | .extra _ => Orphan l x

private theorem representative (l : Layout V R) (k : Palette l) :
    ∃ x, Represents l x k := by
  cases k with
  | live _ h => exact h
  | extra h => exact h

private theorem separate (l : Layout V R) (c : V → C) (safe : Compatible l c)
    (x y : V) (p q : Palette l) (hx : Represents l x p) (hy : Represents l y q)
    (eq : c x = c y) : p = q := by
  cases p with
  | live a ha =>
    change l.active x ∧ l.danger x = a at hx
    cases q with
    | live b hb =>
      change l.active y ∧ l.danger y = b at hy
      have same : l.danger x = l.danger y := by
        funext z
        exact propext ⟨safe y x hy.1 eq.symm z, safe x y hx.1 eq z⟩
      have ab := hx.2.symm.trans (same.trans hy.2)
      subst b
      rfl
    | extra _ =>
      change Orphan l y at hy
      exact False.elim (hy ⟨x, hx.1, safe x y hx.1 eq⟩)
  | extra _ =>
    change Orphan l x at hx
    cases q with
    | live b _ =>
      change l.active y ∧ l.danger y = b at hy
      exact False.elim (hx ⟨y, hy.1, safe y x hy.1 eq.symm⟩)
    | extra _ => rfl

theorem unavoidable (l : Layout V R) (c : V → C) (safe : Compatible l c) :
    ∃ tag : Palette l → C, ∀ p q, tag p = tag q → p = q := by
  let rep := fun p => Classical.choose (representative l p)
  have h : ∀ p, Represents l (rep p) p := fun p => Classical.choose_spec (representative l p)
  exact ⟨fun p => c (rep p), fun p q => separate l c safe (rep p) (rep q) p q (h p) (h q)⟩

/-- One encoding works for all deterministic readouts, and the palette
embeds into every alphabet that supports such an encoding. -/
theorem minimumAlphabet (t : Trial S A) (v : S → V) (r : S → R) :
    (∃ c : V → Palette (layout t v r), ∀ (D : Type) (f : R → D), Retains t v c r f) ∧
    (∀ (B : Type) (c : V → B), (∀ (D : Type) (f : R → D), Retains t v c r f) →
      ∃ tag : Palette (layout t v r) → B, ∀ p q, tag p = tag q → p = q) := by
  constructor
  · obtain ⟨c, safe⟩ := achievable (layout t v r)
    exact ⟨c, fun _ f => covered_suffices t v c r ((supportCriterion t v c r).mpr safe) f⟩
  · intro B c ok
    exact unavoidable (layout t v r) c ((supportCriterion t v c r).mp
      ((oneBitCriterion t v c r).mp (ok Bool)))

end RCC.Alphabet

#print axioms RCC.Alphabet.supportCriterion
#print axioms RCC.Alphabet.achievable
#print axioms RCC.Alphabet.unavoidable
#print axioms RCC.Alphabet.minimumAlphabet
