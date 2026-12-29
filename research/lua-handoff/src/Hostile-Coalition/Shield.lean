import Team
namespace Shield
open Team
-- S includes changing policy, code, authority ledger and history as needed.
-- B is the joint choice of the entire coalition; E is what actually happened.
structure Game (S B X A E : Type) where
  init : S → Prop
  present : ∃ s, init s
  see : S → B → X
  result : S → B → A → E → S → Prop
  permit : S → B → E → S → Prop
  score : S → Nat

namespace Game
variable {S B X A E : Type} (g : Game S B X A E)
variable (p : X → A)
def exec (s : S) (b : B) := g.result s b (p (g.see s b))
def edge (s t : S) := ∃ b e, g.exec p s b e t
def region := Reach g.init (g.edge p)
def above (k : Nat) (_ t : S) := k < g.score t
-- Strong version: on every run arbitrarily late scores exceed each target.
-- Safety-only version drops this condition, retaining nonblocking.
structure Win (grow : Bool) : Prop where
  total : ∀ s, g.region p s → ∀ b, ∃ e t, g.exec p s b e t
  safe : ∀ s, g.region p s → ∀ b e t, g.exec p s b e t → g.permit s b e t
  high : grow=true → ∀ k f, Run g.init (g.edge p) f → Often (g.above k) f
def Good (grow : Bool) (W : S → Prop) (R : Nat → S → S → Prop)
    (s : S) (b : B) (a : A) :=
  (∃ e t, g.result s b a e t) ∧ ∀ e t, g.result s b a e t →
    g.permit s b e t ∧ W t ∧ (grow=true → ∀ k, g.score t ≤ k → R k t s)
structure Cert (grow : Bool) (W : S → Prop) (R : Nat → S → S → Prop) : Prop where
  start : ∀ s,g.init s → W s
  wf : ∀ k, WellFounded (R k)
  common : ∀ x, ∃ a, ∀ s b,W s → g.see s b=x → g.Good grow W R s b a

theorem criterion (grow : Bool) :
    (∃ p, g.Win p grow) ↔ ∃ W R, g.Cert grow W R := by
  constructor
  · rintro ⟨u,h⟩
    let R := fun k t s => grow=true ∧ Quiet (g.region u) (g.edge u) (g.above k) t s
    refine ⟨g.region u,R,fun _ e => .start e,?_,?_⟩
    · intro k
      by_cases q : grow=true
      · exact Subrelation.wf (fun e => e.2) (noQuiet (h.high q k))
      · constructor; intro s; constructor; intro t e; exact False.elim (q e.1)
    · intro x
      refine ⟨u x,?_⟩
      rintro s b v rfl
      refine ⟨h.total s v b,fun e t z => ⟨h.safe _ v _ _ _ z,.more v ⟨b,e,z⟩,?_⟩⟩
      exact fun q _ l => ⟨q,v,⟨b,e,z⟩,Nat.not_lt.mpr l⟩
  · rintro ⟨W,R,h⟩
    let u := fun x => (h.common x).choose
    have a (s b) (v : W s) : g.Good grow W R s b (u (g.see s b)) :=
      (h.common _).choose_spec s b v rfl
    have cl (s t) (v : W s) (e : g.edge u s t) : W t := by
      obtain ⟨b,y,z⟩ := e
      exact ((a s b v).2 y t z).2.1
    have inc (s) (r : g.region u s) : W s := by
      induction r with
      | start i => exact h.start _ i
      | more _ e ih => exact cl _ _ ih e
    refine ⟨u,fun s r b => (a s b (inc _ r)).1,
      fun s r b e t z => ((a s b (inc _ r)).2 e t z).1,?_⟩
    intro q k f r
    apply recurrent h.start cl _ f r
    apply Subrelation.wf _ (h.wf k)
    rintro t s ⟨v,⟨b,e,z⟩,low⟩
    exact ((a s b v).2 e t z).2.2 q k (Nat.le_of_not_gt low)

theorem obstruction (grow : Bool) :
    ¬(∃ p, g.Win p grow) ↔
    ∀ W R,(∀ s,g.init s → W s) → (∀ k,WellFounded (R k)) →
      ∃ x, ∀ a, ∃ s b, W s ∧ g.see s b=x ∧ ¬g.Good grow W R s b a := by
  classical
  rw [criterion]
  constructor
  · intro no W R i wf
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨W,R,i,wf,?_⟩
    intro x
    apply Classical.byContradiction
    intro u
    apply bad
    refine ⟨x,fun a => ?_⟩
    apply Classical.byContradiction
    intro w
    exact u ⟨a,fun s b r v => Classical.byContradiction (fun l => w ⟨s,b,r,v,l⟩)⟩
  · rintro z ⟨W,R,i,wf,h⟩
    obtain ⟨x,bad⟩ := z W R i wf
    obtain ⟨a,t⟩ := h x
    obtain ⟨s,b,r,e,m⟩ := bad a
    exact m (t s b r e)

-- A mandatory forbidden effect defeats every filter, independently of scores.
theorem forced {s : S} (i : g.init s) (b : B)
    (bad : ∀ a, ∃ e t, g.result s b a e t ∧ ¬g.permit s b e t)
    (grow : Bool) : ¬∃ u,g.Win u grow := by
  rintro ⟨u,h⟩
  obtain ⟨e,t,v,w⟩ := bad (u (g.see s b))
  exact w (h.safe s (.start i) b e t v)

-- A coalition that can force indefinite stalling defeats unconditional growth.
theorem stall {s : S} (i : g.init s) (b : B)
    (z : ∀ a, ∃ e, g.result s b a e s) : ¬∃ u,g.Win u true := by
  rintro ⟨u,h⟩
  obtain ⟨e,v⟩ := z (u (g.see s b))
  obtain ⟨_,_,l⟩ := h.high rfl (g.score s) (fun _ => s) ⟨i,fun _ => ⟨b,e,v⟩⟩ 0
  exact Nat.lt_irrefl _ l
end Game
end Shield
