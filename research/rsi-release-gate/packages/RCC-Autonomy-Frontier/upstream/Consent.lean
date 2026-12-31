import Versions
namespace Consent
variable {W Z : Type}
-- Conservative authorization under arbitrary uncertainty about histories or reference models.
def grant (seen : W → Z → Prop) (free : W → Prop) (z : Z) :=
 (∃ w, seen w z) ∧ ∀ w,seen w z → free w
def sound (seen : W → Z → Prop) (free : W → Prop) (p : Z → Prop) :=
 ∀ w z, seen w z → p z → free w

theorem valid (seen : W → Z → Prop) (free : W → Prop) :
 sound seen free (grant seen free) := fun w _ a b => b.2 w a

theorem greatest (seen : W → Z → Prop) (free : W → Prop) (p : Z → Prop)
 (h : sound seen free p) (z) (a : ∃ w, seen w z) (b : p z) : grant seen free z :=
 ⟨a,fun w s => h w z s b⟩

theorem forcedHold (seen : W → Z → Prop) (free : W → Prop) (p : Z → Prop)
 (h : sound seen free p) (z) (w) (a : seen w z) (b : ¬free w) : ¬p z :=
 fun t => b (h w z a t)

-- Safety is not obtained by closing the emergency channel too.
inductive Request | stop | release
open Request
def gate (p : Z → Prop) (z : Z) : Request → Prop
 | stop => True
 | release => p z

theorem asymmetric (seen : W → Z → Prop) (free : W → Prop)
 (z : Z) (w : W) (a : seen w z) (b : ¬free w) :
 gate (grant seen free) z stop ∧ ¬gate (grant seen free) z release :=
 ⟨trivial,fun h => b (h.2 w a)⟩

-- Same physical response and reference choice, but a violated process right.
open Agency Versions
def censored : Model RealState Unit Unit Input Bool Bool Nat Bool Bool Bool :=
 {demo with process := fun _ _ a _ _ _ _ => a=false}
theorem sameOutputs : censored.trans=demo.trans := rfl
theorem processFailure : ¬∃ p,wins censored p := by
 rintro ⟨p,h⟩
 have r : Reach censored p (world 0 false) := .initial rfl
 obtain ⟨j,o,s,t⟩ := (h.1 _ r neutral).2.2.2.1 true
 have e : true=false := ((h.1 _ r neutral).2.2.2.2 true j o s t).1
 contradiction
#print axioms valid
#print axioms greatest
#print axioms forcedHold
#print axioms asymmetric
#print axioms sameOutputs
#print axioms processFailure
end Consent
