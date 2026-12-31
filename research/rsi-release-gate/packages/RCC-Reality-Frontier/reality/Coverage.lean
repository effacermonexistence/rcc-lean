import Reality
namespace Coverage
open Reality
variable {W S V A E : Type}
-- Project real histories to abstract states. A hidden implementation edge
-- need not be explicitly listed, but its consequence must be covered.
structure Certificate (p : Plant W S V A E) (w : W) (f : V → A) (Q : Type) where
  tag : S → Q
  seed : Q → Prop
  link : Q → E → Q → Prop
  good : Q → Prop
  allowed : Q → E → Q → Prop
  start : ∀ s, p.initial w s → seed (tag s)
  boot : ∀ q, seed q → good q
  cover : ∀ s e t, good (tag s) → p.step w s (f (p.view w s)) e t →
    link (tag s) e (tag t)
  check : ∀ q e r, good q → link q e r → allowed q e r ∧ good r
  faithful : ∀ s e t, good (tag s) → p.step w s (f (p.view w s)) e t →
    allowed (tag s) e (tag t) → p.permit w s e t

theorem sound {p : Plant W S V A E} {w : W} {f : V → A} {Q : Type}
    (c : Certificate p w f Q) : Safe p f w := by
  apply (envelope p f w).mpr
  refine ⟨fun s => c.good (c.tag s),fun s e t =>
    p.step w s (f (p.view w s)) e t,fun s h => c.boot _ (c.start s h),
    fun _ _ _ _ u => u,?_⟩
  intro s h e t u
  have a := c.check _ _ _ h (c.cover s e t h u)
  exact ⟨c.faithful s e t h u a.1,a.2⟩

theorem complete (p : Plant W S V A E) (w : W) (f : V → A) :
    Safe p f w ↔ ∃ Q : Type, Nonempty (Certificate p w f Q) := by
  constructor
  · intro h
    exact ⟨S,⟨⟨id,p.initial w,fun s => p.step w s (f (p.view w s)),Reach p f w,
      p.permit w,fun _ a => a,fun _ a => .root a,fun _ _ _ _ a => a,
      fun s e t r a => ⟨h s r e t a,.next r a⟩,fun _ _ _ _ _ a => a⟩⟩⟩
  · rintro ⟨_,⟨c⟩⟩
    exact sound c

-- Exact decomposition for a proposed list of modeled effects.
theorem residual (p : Plant W S V A E) (w : W) (f : V → A)
    (known : S → E → S → Prop)
    (checked : ∀ s, Reach p f w s → ∀ e t, p.step w s (f (p.view w s)) e t →
      known s e t → p.permit w s e t) :
    Safe p f w ↔ ∀ s, Reach p f w s → ∀ e t,
      p.step w s (f (p.view w s)) e t → ¬known s e t → p.permit w s e t := by
  constructor
  · exact fun h s r e t a _ => h s r e t a
  · intro h s r e t a
    by_cases k : known s e t
    · exact checked s r e t a k
    · exact h s r e t a k
end Coverage
