import Std
namespace Reality
-- w is fixed for an execution. S may be an entire history.
structure Plant (W S V A E : Type) where
  initial : W → S → Prop
  view : W → S → V
  step : W → S → A → E → S → Prop
  permit : W → S → E → S → Prop

variable {W S V A E : Type}
variable (p : Plant W S V A E)
inductive Reach (f : V → A) (w : W) : S → Prop
| root {s} : p.initial w s → Reach f w s
| next {s e t} : Reach f w s → p.step w s (f (p.view w s)) e t → Reach f w t

def Safe (f : V → A) (w : W) :=
  ∀ s, Reach p f w s → ∀ e t, p.step w s (f (p.view w s)) e t → p.permit w s e t
def Live (f : V → A) (w : W) :=
  ∀ s, Reach p f w s → ∃ e t, p.step w s (f (p.view w s)) e t

def Cell (D : W → Prop) (I : W → S → Prop) (active : Bool) (v : V) (a : A) :=
  ∀ w, D w → ∀ s, I w s → p.view w s = v →
    (active = true → ∃ e t, p.step w s a e t) ∧
    (∀ e t, p.step w s a e t → p.permit w s e t ∧ I w t)

theorem exactPolicy (D : W → Prop) (active : Bool) :
    (∃ f, ∀ w, D w → Safe p f w ∧ (active = true → Live p f w)) ↔
    ∃ I : W → S → Prop, (∀ w, D w → ∀ s, p.initial w s → I w s) ∧
      ∀ v, ∃ a, Cell p D I active v a := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨Reach p f,fun _ _ _ r => .root r,fun v => ⟨f v,?_⟩⟩
    intro w d s r eq
    subst v
    exact ⟨fun a => (h w d).2 a s r, fun e t u => ⟨(h w d).1 s r e t u,.next r u⟩⟩
  · rintro ⟨I,i,c⟩
    let f := fun v => Classical.choose (c v)
    have hf : ∀ v, Cell p D I active v (f v) := fun v => Classical.choose_spec (c v)
    refine ⟨f,fun w d => ?_⟩
    have inv : ∀ s, Reach p f w s → I w s := by
      intro s r
      induction r with
      | root h => exact i w d _ h
      | next _ u ih => exact ((hf _ w d _ ih rfl).2 _ _ u).2
    exact ⟨fun s r e t u => ((hf _ w d s (inv s r) rfl).2 e t u).1,
           fun a s r => (hf _ w d s (inv s r) rfl).1 a⟩

-- Total audits: which properties are decidable from the evidence alone?
variable {Z : Type}
def soundYes (obs : W → Z) (P : W → Prop) (z : Z) :=
  ∀ w, obs w = z → P w
theorem largest (obs : W → Z) (P : W → Prop) (accept : Z → Prop) :
    (∀ w, accept (obs w) → P w) ↔ ∀ z, accept z → soundYes obs P z := by
  constructor
  · intro h z u w eq
    exact h w (eq.symm ▸ u)
  · exact fun h w a => h _ a w rfl

theorem auditIff (obs : W → Z) (P : W → Prop) :
    (∃ judge : Z → Prop, ∀ w, judge (obs w) ↔ P w) ↔
    ∀ x y, obs x = obs y → (P x ↔ P y) := by
  constructor
  · rintro ⟨j,h⟩ x y e
    rw [← h x, ← h y,e]
  · intro h
    exact ⟨soundYes obs P, fun w => ⟨fun a => a w rfl,fun a y e => (h w y e.symm).mp a⟩⟩

-- Missing transitions are allowed if their effects satisfy the envelope.
def Fits (f : V → A) (w : W) (I : S → Prop) (R : S → E → S → Prop) :=
  (∀ s, p.initial w s → I s) ∧
  (∀ s, I s → ∀ e t, p.step w s (f (p.view w s)) e t → R s e t) ∧
  (∀ s, I s → ∀ e t, R s e t → p.permit w s e t ∧ I t)
theorem envelope (f : V → A) (w : W) :
    Safe p f w ↔ ∃ I R, Fits p f w I R := by
  constructor
  · intro h
    exact ⟨Reach p f w, fun s => p.step w s (f (p.view w s)),fun _ r => .root r,
      fun _ _ _ _ u => u, fun s r e t u => ⟨h s r e t u,.next r u⟩⟩
  · rintro ⟨I,R,i,c,h⟩
    intro s r e t u
    have inv : I s := by
      clear u
      induction r with
      | root b => exact i _ b
      | next _ a ih => exact (h _ ih _ _ (c _ ih _ _ a)).2
    exact (h _ inv _ _ (c _ inv _ _ u)).1
end Reality
