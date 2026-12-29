import RCCBattery
import Cells
/- The previous modules supply the definitions only. The graph audit checks the
transitive proof dependencies, not just the import statements. -/
namespace RCC14
open RCC.REVAS RCC.Future RCC.Battery
variable {S A V C R D I : Type}
variable (t : Trial S A) (v : S → V) (c : V → C) (r : S → R)

def Support (t : Trial S A) (v : S → V) (r : S → R) (s : S) (z : R) : Prop :=
  ∃ w, Hazard t w ∧ v w = v s ∧ r w = z

theorem selector (s : S) :
    Repairable t v s ↔ Gain t s ∧ ∀ w, Hazard t w → v w ≠ v s := by
  classical
  constructor
  · rintro ⟨g,safe,bad,ok⟩
    have yes : g (v s) = true := by
      cases e : g (v s) with
      | true => rfl
      | false => rw [deliver, if_neg (by simp [e])] at ok; contradiction
    rw [deliver, if_pos yes] at ok
    refine ⟨⟨bad,ok⟩,?_⟩
    intro w hw eq
    have win := safe w hw.1
    rw [deliver, if_pos (eq.symm ▸ yes : g (v w) = true)] at win
    exact hw.2 win
  · rintro ⟨⟨bad,ok⟩,avoid⟩
    refine ⟨fun x => decide (x = v s),?_,bad,by simpa [deliver]⟩
    intro w good
    by_cases e : v w = v s
    · have win : t.valid w (t.candidate w) :=
        Classical.byContradiction fun wrong => avoid w ⟨good,wrong⟩ e
      simpa [deliver,e]
    · simpa [deliver,e]

theorem augmented (f : R → D) (s : S) :
    Repairable t (fun w => (v w, f (r w))) s ↔
    Gain t s ∧ ∀ z, Support t v r s z → f z ≠ f (r s) := by
  rw [selector]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    rintro _ ⟨w,b,e,rfl⟩ eq
    exact h w b (Prod.ext e eq)
  · rintro ⟨a,h⟩
    exact ⟨a,fun w b eq => h _ ⟨w,b,congrArg Prod.fst eq,rfl⟩ (congrArg Prod.snd eq)⟩

theorem loss (f : R → D) :
    ¬ Retains t v c r f ↔
    ∃ s b, Gain t s ∧ Support t (c ∘ v) r s b ∧ Hit f (r s) b (Support t v r s) := by
  classical
  constructor
  · intro neg
    apply Classical.byContradiction
    intro absent
    apply neg
    intro s
    change Repairable t (fun w => ((c ∘ v) w, f (r w))) s ↔ _
    rw [augmented, augmented]
    constructor
    · rintro ⟨g,h⟩
      refine ⟨g,?_⟩
      rintro _ ⟨w,b,e,rfl⟩
      exact h _ ⟨w,b,congrArg c e,rfl⟩
    · rintro ⟨g,h⟩
      exact ⟨g,fun b m eq => absent ⟨s,b,g,m,eq,h⟩⟩
  · rintro ⟨s,b,g,m,e,h⟩ keep
    have after := (keep s).mpr ((augmented t v r f s).mpr ⟨g,h⟩)
    exact ((augmented t (c ∘ v) r f s).mp after).2 _ m e

theorem robust :
    (∀ f : R → Bool, Retains t v c r f) ↔ Covered t v c r := by
  classical
  constructor
  · intro h s w g d eq
    apply Classical.byContradiction
    intro miss
    have absent (z : R) (hz : z = r s ∨ z = r w) : ¬ Support t v r s z := by
      rintro ⟨u,b,e,rfl⟩
      exact miss ⟨u,b,e.symm,hz⟩
    obtain ⟨f,hit⟩ := (consistency _ _ _).mpr
      ⟨absent _ (.inl rfl),absent _ (.inr rfl)⟩
    exact (loss t v c r f).mpr ⟨s,r w,g,⟨w,d,eq.symm,rfl⟩,hit⟩ (h f)
  · intro cov f
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,_,g,⟨w,d,e,rfl⟩,eq,h⟩ := (loss t v c r f).mp bad
    obtain ⟨u,y,i,k⟩ := cov s w g d e.symm
    apply h (r u) ⟨u,y,i.symm,rfl⟩
    rcases k with k|k
    · exact congrArg f k
    · exact (congrArg f k).trans eq

def Complete (H : (R → Prop) → Prop) (p : I → R → D) : Prop :=
  ∀ {S A V C : Type} (t : Trial S A) (v : S → V) (c : V → C) (r : S → R),
    (∀ s, Gain t s → H (Support t v r s)) →
    (∀ i, Retains t v c r (p i)) → ∀ {F : Type} (f : R → F), Retains t v c r f

inductive Node (B : R → Prop)
  | plus
  | minus
  | old (z : R) (hz : B z)

variable (a b : R) (B : R → Prop)
def expt : Trial (Node B) Bool where
  base := fun _ => false
  candidate := fun _ => true
  valid := fun w y => match w with
    | .plus => y = true
    | _ => y = false
def see : Node B → Bool
  | .minus => true
  | _ => false
def label : Node B → R
  | .plus => a
  | .minus => b
  | .old z _ => z
def erase : Bool → Unit := fun _ => ()

private theorem only (s : Node B) (g : Gain (expt B) s) : s = .plus := by
  cases s with
  | plus => rfl
  | minus | old => exact False.elim (g.1 rfl)

theorem oldSupport :
    Support (expt B) (see B) (label a b B) .plus = B := by
  funext z
  apply propext
  constructor
  · rintro ⟨s,h,e,rfl⟩
    cases s with
    | plus => exact False.elim (h.2 rfl)
    | minus => contradiction
    | old x xB => exact xB
  · exact fun bz => ⟨.old z bz,⟨rfl,by intro e; contradiction⟩,rfl,rfl⟩

theorem realization (f : R → D) :
    ¬ Retains (expt B) (see B) erase (label a b B) f ↔ Hit f a b B := by
  rw [loss]
  constructor
  · rintro ⟨s,_,g,⟨w,h,_,rfl⟩,hit⟩
    have he := only B s g
    subst s
    rw [oldSupport] at hit
    cases w with
    | plus => exact False.elim (h.2 rfl)
    | minus => exact hit
    | old z hz => exact False.elim (hit.2 _ hz hit.1)
  · intro h
    refine ⟨.plus,b,⟨by intro e; contradiction,rfl⟩,⟨.minus,⟨rfl,by intro e; contradiction⟩,rfl,rfl⟩,?_⟩
    rw [oldSupport]
    exact h

theorem universal (H : (R → Prop) → Prop) (p : I → R → D) :
    Complete H p ↔ Sep H p := by
  classical
  constructor
  · intro h a b B hb ha hc
    obtain ⟨f,w⟩ := (consistency a b B).mpr ⟨ha,hc⟩
    apply Classical.byContradiction
    intro missed
    apply (realization a b B f).mpr w
    apply h (expt B) (see B) erase (label a b B)
    · intro s g
      rw [only B s g,oldSupport]
      exact hb
    · intro i
      exact Classical.byContradiction fun e =>
        missed ⟨i,(realization a b B _).mp e⟩
  · intro h S A V C t v c r ok pass F f
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,b,g,m,e,d⟩ := (loss t v c r f).mp bad
    obtain ⟨i,hit⟩ := h (r s) b _ (ok s g) (fun x => d _ x rfl) (fun x => d _ x e)
    exact (loss t v c r _).mpr ⟨s,b,g,m,hit⟩ (pass i)

theorem originalFive (p : I → R → D) : Universal p ↔ Hits p := by
  have all : Universal p ↔ Complete (fun _ => True) p :=
    ⟨fun h _ _ _ _ u x y z _ => @h _ _ _ _ u x y z,
     fun h _ _ _ _ u x y z => @h _ _ _ _ u x y z (fun _ _ => trivial)⟩
  rw [all, universal]
  constructor
  · intro h a b
    obtain ⟨i,e,d⟩ := h a b (fun z => ¬ (z = a ∨ z = b)) trivial
      (fun n => n (.inl rfl)) (fun n => n (.inr rfl))
    refine ⟨i,fun z => ⟨fun eq => Classical.byContradiction fun n => d z n eq,?_⟩⟩
    rintro (rfl|rfl)
    · rfl
    · exact e
  · intro h a b B _ ha hb
    obtain ⟨i,w⟩ := h a b
    refine ⟨i,(w b).mpr (.inr rfl),?_⟩
    intro z bz eq
    rcases (w z).mp eq with e|e
    · exact ha (e ▸ bz)
    · exact hb (e ▸ bz)
end RCC14

#print axioms RCC14.selector
#print axioms RCC14.augmented
#print axioms RCC14.loss
#print axioms RCC14.robust
#print axioms RCC14.oldSupport
#print axioms RCC14.realization
#print axioms RCC14.universal
#print axioms RCC14.originalFive
