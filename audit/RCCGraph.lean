import RCCFutureEvidence

/-!
# A second reduction check, this time for the future-evidence extension

The graph is built without knowing the encoder. A forbidden pair is an edge.
The possible contribution is the derivation of the edge predicate, not the
observation that unequal colors are necessary across a forbidden pair.
-/
namespace RCC.Future
open RCC.REVAS
universe u v w x y
variable {S : Type u} {A : Type v} {V : Type w} {C : Type x} {R : Type y}

def Conflict (t : Trial S A) (view : S → V) (raw : S → R) (a b : V) : Prop :=
  ∃ s h, Gain t s ∧ Hazard t h ∧ view s = a ∧ view h = b ∧
    ¬ ∃ r, Hazard t r ∧ view s = view r ∧ (raw r = raw s ∨ raw r = raw h)

def Edge (t : Trial S A) (view : S → V) (raw : S → R) (a b : V) : Prop :=
  Conflict t view raw a b ∨ Conflict t view raw b a

def Proper (edge : V → V → Prop) (code : V → C) : Prop :=
  ∀ a b, edge a b → code a ≠ code b

theorem loopFree (t : Trial S A) (view : S → V) (raw : S → R) (a : V) :
    ¬ Edge t view raw a a := by
  have noLoop : ¬ Conflict t view raw a a := by
    rintro ⟨_, h, _, risk, same, other, unblocked⟩
    exact unblocked ⟨h, risk, same.trans other.symm, Or.inr rfl⟩
  exact fun edge => edge.elim noLoop noLoop

theorem asColoring (t : Trial S A) (view : S → V) (code : V → C) (raw : S → R) :
    (∀ b : R → Bool, Retains t view code raw b) ↔ Proper (Edge t view raw) code := by
  rw [oneBitCriterion]
  constructor
  · intro protect
    have forward : ∀ a b, Conflict t view raw a b → code a ≠ code b := by
      rintro a b ⟨s, h, gain, risk, hs, hh, unblocked⟩ merge
      exact unblocked (protect s h gain risk
        ((congrArg code hs).trans (merge.trans (congrArg code hh).symm)))
    intro a b edge merge
    exact edge.elim (fun c => forward a b c merge) (fun c => forward b a c merge.symm)
  · intro proper s h gain risk merge
    apply Classical.byContradiction
    intro unblocked
    exact proper (view s) (view h)
      (Or.inl ⟨s, h, gain, risk, rfl, rfl, unblocked⟩) merge

end RCC.Future

#print axioms RCC.Future.loopFree
#print axioms RCC.Future.asColoring
