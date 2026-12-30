import Dynamics
open Dynamic
namespace Unified
variable {S R W O I A : Type}
structure Spec (S R W O A : Type) where
 rule : S → R → (R → Prop) → Prop
 seed : S → R → Prop
 needs : S → W → A → R → Prop
 possible : S → W → Prop
 obs : S → W → O
 legal : S → W → A → Prop
 step : S → W → A → S → Prop

variable (m : Spec S R W O A)
structure Plan (W O I A : Type) where
 encode : W → I
 menu : O → I → A

def ready (s : S) (w : W) (a : A) :=
 m.legal s w a ∧ (∃ t, m.step s w a t) ∧
 ∀ r, m.needs s w a r → Ground.Proof (m.rule s) (m.seed s) r

def game (I : Type) : Game S (Plan W O I A) where
 ok s d := ∀ w, m.possible s w → ready m s w (d.menu (m.obs s w) (d.encode w))
 step s d t := ∃ w, m.possible s w ∧ m.step s w (d.menu (m.obs s w) (d.encode w)) t

def Admit (I : Type) (X : S → Prop) (s : S) :=
 ∃ table : O → I → A, ∀ w, m.possible s w → ∃ i,
   m.legal s w (table (m.obs s w) i) ∧
   (∃ t, m.step s w (table (m.obs s w) i) t) ∧
   (∀ r, m.needs s w (table (m.obs s w) i) r →
     ∀ U, Ground.Cut (m.rule s) r U → ∃ j, m.seed s j ∧ U j) ∧
   ∀ t, m.step s w (table (m.obs s w) i) t → X t

variable [Nonempty I]
theorem localIff (all : ∀ s, ∃ w, m.possible s w) (X : S → Prop) (s : S) :
 Can (game m I) X s ↔ Admit m I X s := by
 classical
 constructor
 · rintro ⟨d,h,_,z⟩
   refine ⟨d.menu, fun w hw => ?_⟩
   obtain ⟨l,e,r⟩ := h w hw
   exact ⟨d.encode w,l,e,fun j a => (Ground.hitIff _ _ _).mp (r j a),
     fun t et => z t ⟨w,hw,et⟩⟩
 · rintro ⟨menu,h⟩
   let enc := fun w => if a : m.possible s w then Classical.choose (h w a)
      else Classical.choice (inferInstance : Nonempty I)
   have aux (w : W) (hw : m.possible s w) :
      ready m s w (menu (m.obs s w) (enc w)) ∧
      ∀ t, m.step s w (menu (m.obs s w) (enc w)) t → X t := by
     simp only [enc, dif_pos hw]
     obtain ⟨l,e,r,z⟩ := Classical.choose_spec (h w hw)
     exact ⟨⟨l,e,fun j a => (Ground.hitIff _ _ _).mpr (r j a)⟩,z⟩
   obtain ⟨w,hw⟩ := all s
   obtain ⟨t,ht⟩ := (aux w hw).1.2.1
   refine ⟨⟨enc,menu⟩,fun u hu => (aux u hu).1,⟨t,w,hw,ht⟩,?_⟩
   rintro v ⟨u,hu,e⟩
   exact (aux u hu).2 v e

theorem integratedIff [Nonempty A] (all : ∀ s, ∃ w, m.possible s w) (s : S) :
 (∃ p, Renewal.Valid (game m I).ok (game m I).step p s) ↔
 ∃ X : S → Prop, X s ∧ ∀ t, X t → Admit m I X t := by
 letI : Nonempty (Plan W O I A) := ⟨⟨fun _ => Classical.choice inferInstance,
   fun _ _ => Classical.choice inferInstance⟩⟩
 rw [Renewal.renewableIff]
 change Win (game m I) s ↔ _
 unfold Win
 simp only [localIff m all]
end Unified
