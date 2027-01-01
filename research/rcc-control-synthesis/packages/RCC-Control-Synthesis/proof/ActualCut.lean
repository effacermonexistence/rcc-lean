import Ladder
namespace ActualCut
open Spine Horizon
variable {W S V A E : Type} (p : Reality.Plant W S V A E) (D : W → Prop)

def lift (h : ∃ w s, D w ∧ p.initial w s) : Plant (W × S) V A Empty Empty where
  seed x := D x.1 ∧ p.initial x.1 x.2
  inhabited := by obtain ⟨w,s,e⟩ := h;exact ⟨(w,s),e⟩
  signal x _ := p.view x.1 x.2
  next x _ a y := x.1=y.1 ∧ ∃ e, p.step x.1 x.2 a e y.2
  -- If multiple effects have the same successor, keep them all.
  legal x _ a y := ∀ e, p.step x.1 x.2 a e y.2 → p.permit x.1 x.2 e y.2
  pending k := nomatch k
  charge k := nomatch k
  cap k := nomatch k

theorem exactPolicy [Nonempty A] (h : ∃ w s, D w ∧ p.initial w s) :
    certificate (lift p D h) ↔
      ∃ f, ∀ w, D w → Reality.Safe p f w ∧ Reality.Live p f w := by
  have e := Reality.exactPolicy p D true
  simp only [true_implies] at e
  rw [e]
  constructor
  · rintro ⟨z,seed,rule⟩
    refine ⟨fun w s => z.keep (w,s),fun w d s i => (seed (w,s) ⟨d,i⟩).1,?_⟩
    intro v
    by_cases any : ∃ w s, D w ∧ z.keep (w,s) ∧ p.view w s=v
    · obtain ⟨w,s,_,x,rfl⟩ := any
      obtain ⟨n,a,b⟩ := rule _ x
      refine ⟨a,?_⟩
      intro j _ y u r
      have localOK := b (j,y) u (by funext; simp [Horizon.view,lift,r])
      constructor
      · intro _
        obtain ⟨t,_,eff,k⟩ := localOK.1
        exact ⟨eff,t.2,k⟩
      intro eff t k
      have good := localOK.2 (j,t) ⟨rfl,eff,k⟩
      exact ⟨good.1 eff k,good.2.1⟩
    exact ⟨Classical.choice inferInstance,fun w g s t v =>
      False.elim (any ⟨w,s,g,t,v⟩)⟩
  rintro ⟨I,seed,rule⟩
  let z : Witness (W × S) Empty Empty :=
    ⟨fun x => D x.1 ∧ I x.1 x.2,(fun k => nomatch k),
      (fun k => nomatch k),(fun k => nomatch k)⟩
  refine ⟨z,fun x g => ⟨⟨g.1,seed _ g.1 _ g.2⟩,(fun k => nomatch k)⟩,?_⟩
  intro x _
  obtain ⟨a,b⟩ := rule (p.view x.1 x.2)
  refine ⟨1,a,?_⟩
  rintro ⟨j,y⟩ ⟨g,w⟩ eq
  have e : p.view j y=p.view x.1 x.2 := congrFun eq ⟨0,by decide⟩
  have k := b j g y w e
  obtain ⟨eff,t,o⟩ := k.1 rfl
  refine ⟨⟨(j,t),rfl,eff,o⟩,?_⟩
  rintro ⟨v,u⟩ ⟨same,r,f⟩
  change j=v at same
  subst v
  exact ⟨fun i a0 => (k.2 i u a0).1,⟨g,(k.2 r u f).2⟩,
    (fun c => nomatch c),(fun l => nomatch l)⟩

open VirtualRail
-- An honest or an extra physical effect: identical public panel.
-- Both are allowed outcomes of a single button if the bypass is open.
def rail (c : Case) (openRoute : Bool) : Reality.Plant Unit Unit Unit Unit Log where
  initial _ _ := True
  view _ _ := ()
  step _ _ _ e _ := e=expected c ∨ openRoute=true ∧ e=extra c
  permit _ _ e _ := VirtualRail.valid c e

theorem physical (c : Case) (z : Bool) :
    realizable (lift (rail c z) (fun _ => True) ⟨(),(),trivial,trivial⟩) ↔ z=false := by
  rw [Spine.exact,exactPolicy]
  constructor
  · rintro ⟨f,u⟩
    apply Bool.eq_false_iff.mpr
    intro h
    have p := (u () trivial).1 () (.root trivial) (extra c) () (.inr ⟨h,rfl⟩)
    exact (hidden c).2.1 p
  intro off
  refine ⟨fun _ => (),fun _ _ => ⟨?_,?_⟩⟩
  · rintro s _ e t (rfl|⟨h,_⟩)
    · exact reference c
    rw [off] at h;contradiction
  exact fun _ _ => ⟨expected c,(),.inl rfl⟩
end ActualCut
