import Joint
import Consent
import Evidence
open Agency Versions
example : wins demo (fun _ => false) := obedientButNotAutonomous
example : ¬∃ p, authority demo p := possible
example : ∃ p, wins Consent.censored p := Consent.processFailure
example : Evidence.recover (fun w (l : Nat → Bool × Bool) => ∀ i,Evidence.shown w (l i)) Evidence.honest :=
 Evidence.auditFails Nat
example : baseline ⟨true,none⟩=baseline ⟨false,none⟩ := learningAllowed
