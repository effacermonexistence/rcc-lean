import UCB
import RCCBoundary
namespace OriginUCB
open UCB
variable {W V A : Type} (v : W → V) (ans : W → A)
def single (f : V → A) : Game W Empty where
 seed _ := True
 ok w := f (v w) = ans w
 edge _ _ := False
 wait k := nomatch k
 sub k := nomatch k
theorem static (f : V → A) : cert (single v ans f) ↔ RCC.UniformlyCorrect v ans f := by
 rw [← boundary]
 exact ⟨fun h w => h.1 w (.start trivial),fun h => ⟨fun w _ => h w,fun k => nomatch k⟩⟩
theorem original [Nonempty A] : (∃ f,cert (single v ans f)) ↔
 (∀ x y,v x=v y → ans x=ans y) := by
 simp only [static,RCC.exactCriterion]
end OriginUCB
