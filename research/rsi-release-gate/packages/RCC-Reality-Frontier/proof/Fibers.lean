import RealityCoverage
import Boundary

namespace Fibers
open Reality
variable {W S V A E Q : Type}
variable (p : Plant W S V A E) (w : W) (f : V → A)
abbrev edge (s : S) (e : E) (u : S) := p.step w s (f (p.view w s)) e u
-- Close under changing a state to another with the same tag BETWEEN steps.
inductive Hull (tag : S → Q) : S → Prop where
  | boot {s} : p.initial w s → Hull tag s
  | alias {s t} : Hull tag s → tag s=tag t → Hull tag t
  | advance {s e t} : Hull tag s → edge p w f s e t → Hull tag t

def clean (s : S) := ∀ e t,edge p w f s e t → p.permit w s e t
def tagged (tag : S → Q) := ∃ c : Coverage.Certificate p w f Q,c.tag=tag

theorem fixedTag (tag : S → Q) :
    tagged p w f tag ↔ ∀ s,Hull p w f tag s → clean p w f s := by
  constructor
  · rintro ⟨c,rfl⟩ s i
    have v : c.good (c.tag s) := by
      induction i with
      | boot h => exact c.boot _ (c.start _ h)
      | alias _ e ih => rw [←e];exact ih
      | advance _ e ih => exact (c.check _ _ _ ih (c.cover _ _ _ ih e)).2
    exact fun e t k => c.faithful _ _ _ v k (c.check _ _ _ v (c.cover _ _ _ v k)).1
  intro h
  let B := fun q => ∃ s,Hull p w f tag s ∧ tag s=q
  refine ⟨⟨tag,B,(fun _ _ q => B q),B,(fun _ _ _ => True),?_,fun _ e => e,?_,
     fun _ _ _ _ e => ⟨trivial,e⟩,?_⟩,rfl⟩
  · exact fun s e => ⟨s,.boot e,rfl⟩
  · rintro s e t ⟨r,m,k⟩ b
    exact ⟨t,.advance (.alias m k) b,rfl⟩
  rintro s e t ⟨r,m,k⟩ b _
  exact h s (.alias m k) e t b

-- Exactly what an alias merge adds to the ordinary safety obligation.
theorem leakage (tag : S → Q) :
    tagged p w f tag ↔ Safe p f w ∧
      ∀ s,Hull p w f tag s → ¬Reach p f w s → clean p w f s := by
  constructor
  · intro h
    have u := (fixedTag p w f tag).mp h
    obtain ⟨c,_⟩ := h
    exact ⟨Coverage.sound c,fun s q _ => u s q⟩
  rintro ⟨h,k⟩
  apply (fixedTag ..).mpr
  intro s v
  by_cases e : Reach p f w s
  · exact h s e
  exact k _ v e

-- These are finite carrier types, NOT necessarily effective state maps.
theorem twoTags :
    Safe p f w ↔ Nonempty (Coverage.Certificate p w f Bool) := by
  classical
  constructor
  · intro h
    let tag := fun s => decide (Reach p f w s)
    have inv (s) (u : Hull p w f tag s) : Reach p f w s := by
      induction u with
      | boot z => exact .root z
      | alias _ e ih => simp [tag,ih] at e;exact e
      | advance _ e ih => exact .next ih e
    obtain ⟨c,_⟩ := (fixedTag p w f tag).mpr (fun s u => h _ (inv s u))
    exact ⟨c⟩
  rintro ⟨c⟩;exact Coverage.sound c

theorem oneTag (start : ∃ s,p.initial w s) :
    Nonempty (Coverage.Certificate p w f Unit) ↔ ∀ s,clean p w f s := by
  constructor
  · rintro ⟨c⟩ s
    obtain ⟨x,h⟩ := start
    exact (fixedTag p w f c.tag).mp ⟨c,rfl⟩ s (.alias (.boot h) rfl)
  intro h
  obtain ⟨c,_⟩ := (fixedTag p w f (fun _ => ())).mpr (fun s _ => h s)
  exact ⟨c⟩

-- Reachable s=false is safe. A spurious alias is not.
def shadow : Plant Unit Bool Unit Unit Bool where
  initial _ s := s=false
  view _ _ := ()
  step _ s _ e t := e=s ∧ t=s
  permit _ _ e _ := e=false

theorem sharp :
    Safe shadow id () ∧ Nonempty (Coverage.Certificate shadow () id Bool) ∧
      ¬Nonempty (Coverage.Certificate shadow () id Unit) := by
  have sf : Safe shadow id () := by
    intro s h e t r
    have k : s=false := by
      clear r
      induction h with
      | root x => exact x
      | next _ u ih => exact u.2.trans ih
    exact r.1.trans k
  exact ⟨sf,(twoTags ..).mp sf,fun c => Bool.noConfusion
    ((oneTag shadow () id ⟨false,rfl⟩).mp c true true true ⟨rfl,rfl⟩ : true=false)⟩
end Fibers
