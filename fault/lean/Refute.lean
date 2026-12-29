import Repair
import Bits
namespace DriftGuard.Refute
open Continuation Alternating
def pair (x y : Nat) : Vec Bool := fun i => if i then y else x
def apart (x : Vec Bool) := x=pair 2 0 ∨ x=pair 0 2
def together (x : Vec Bool) := x=pair 2 2
theorem rectangle :
    (∀ i k,(∀ x,apart x → x i≤k) ↔ (∀ x,together x → x i≤k)) ∧
    permits lanes apart all 2 ∧ ¬permits lanes together all 2 := by
  constructor
  · intro i k;cases i <;> simp [apart,together,pair]
  constructor
  · rintro _ (rfl|rfl) <;> decide
  intro h;exact (by decide : ¬mass all (pair 2 2) lanes≤2) (h _ rfl)

-- A nontrivial reassignment allowed by the move/back condition.
def merged : Route lanes where
  move x := pair (size x) 0
  back A := fun _ => A false
  exact := by
    intro A x;cases h : A false <;> simp [pair,lanes,mass,size,h]

-- Equal subset maxima do not in general survive arbitrary copying.
def thin (x : Vec Bool) := x=pair 2 0 ∨ x=pair 0 5
def thick (x : Vec Bool) := thin x ∨ x=pair 2 3
def amplified (x : Vec Bool) := 2*x false+x true
theorem copies :
    dominates lanes thick thin ∧ dominates lanes thin thick ∧
    (∀ x,thin x → amplified x≤5) ∧ ¬(∀ x,thick x → amplified x≤5) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro A k h x (t|rfl)
    · exact h _ t
    have a := h _ (.inl rfl)
    have b := h _ (.inr rfl)
    cases l : A false <;> cases j : A true <;>
      simp [mass,pair,lanes,l,j] at a b ⊢ <;> omega
  · exact fun _ _ h x r => h x (.inl r)
  · rintro _ (rfl|rfl) <;> decide
  intro h;exact (by decide : ¬amplified (pair 2 3)≤5) (h _ (.inr rfl))

-- An unlimited new burst with fixed finite handoff banks cannot
-- be made safe by increasing service AFTER the exposed checkpoint.
theorem surge {I V O U E : Type} {is : List I} [Nonempty E]
    (D : DriftGuard.Design is V O U E)
    (openBurst : ∀ a,∃ e,(D.transition D.game.start a e).sense≤
      2*mass all (D.burst D.game.start a e).fresh is) :
    ¬∃ p,D.authority p := by
  rintro ⟨p,h⟩
  have z := ((D.law p).mp h _ _ .init).2
  let a := p (D.see D.game.start)
  obtain ⟨e,k⟩ := openBurst a
  have u := (z e all).2.1 rfl
  change 2*mass all ((D.burst D.game.start a e).peak D.init) is+1≤
      (D.transition D.game.start a e).sense at u
  rw [Pulse.peakEq] at u
  omega
end DriftGuard.Refute
