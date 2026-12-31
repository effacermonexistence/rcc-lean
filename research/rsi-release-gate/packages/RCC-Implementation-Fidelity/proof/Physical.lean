import Separation
namespace Separation
open Window
variable {V : Type}

def NoGrant (G : Net V) (x : Signal V) : Prop :=
  ∀ t v, G.sink v → ¬ x t v

def GrantBy (G : Net V) (x : Signal V) (t : Nat) : Prop :=
  ∃ j, j≤t ∧ ∃ v, G.sink v ∧ x j v

-- Bridge assumptions about *the plant*, distinct from the graph condition.
-- They permit arbitrary residual work until D, even with no new grants.
-- New grants may be unused. A grant is itself a failure of authority isolation.
structure Physical (G : Net V) (n D f g : Nat) (L : Delays)
    (x : Signal V) (w : World) : Prop where
  cover : Admissible G x
  hiddenOrigin : ∀ t, D≤t → w.plant.latent t=true → GrantBy G x t
  restartOrigin : ∀ t, D≤t → w.plant.quiet t=true →
    w.plant.quiet (t+1)=false → GrantBy G x (t+1)
  delay : ∀ t i, i<n → w.age t i ≤ L i
  falseQuiet : ∀ t, count (positive w t) n ≤ f
  falseBusy : ∀ t, count (negative w t) n ≤ g

theorem contained {G : Net V} {n D f g : Nat} {L : Delays} {x : Signal V} {w : World}
    (a : Admissible G x) (h : Allowed n D f g L w) :
    Physical G n D f g L x w := by
  refine ⟨a,?_,?_,h.clock,h.pos,h.neg⟩
  · intro t b l;exact False.elim (Bool.noConfusion (l.symm.trans (h.env.clears t b)))
  intro t b q k
  exact False.elim (Bool.noConfusion (k.symm.trans (h.env.persists t b q)))

theorem toAllowed {G : Net V} {n D f g : Nat} {L : Delays} {x : Signal V} {w : World}
    (a : NoGrant G x) (r : Physical G n D f g L x w) : Allowed n D f g L w := by
  have e : ∀ t, ¬GrantBy G x t := by
    rintro t ⟨j,_,v,s,h⟩;exact a j v s h
  refine ⟨⟨?_,?_⟩,r.delay,r.falseQuiet,r.falseBusy⟩
  · intro t d
    cases h : w.plant.latent t with
    | false => rfl
    | true => exact False.elim (e t (r.hiddenOrigin t d h))
  intro t d q
  cases h : w.plant.quiet (t+1) with
  | true => rfl
  | false => exact False.elim (e (t+1) (r.restartOrigin t d q h))

def Meets (p : Policy) (W : Nat) (w : World) : Prop :=
  (∀ t, p t w.feed=true → Terminal w.plant t) ∧
  (Terminal w.plant 0 → ∃ t, t≤W ∧ p t w.feed=true)

def Joint (G : Net V) (n D f g W : Nat) (L : Delays) :=
  ∃ p, Causal n p ∧ ∀ x w, Physical G n D f g L x w →
     NoGrant G x ∧ Meets p W w

-- This equivalence concerns the full worst-case envelope, not an arbitrary
-- implementation subset. Only the forward design guarantee transfers by inclusion.
theorem jointIff (G : Net V) (n D f g W : Nat) (L : Delays) :
    Joint G n D f g W L ↔ Isolated G ∧ f+g+1≤K n D W L := by
  constructor
  · rintro ⟨p,c,h⟩
    constructor
    · intro x a
      exact (h x _ (contained a (genuineAllowed (emptyLegal D) n f g L))).1
    have emb : ∀ w, Allowed n D f g L w → Meets p W w := by
      intro w a
      exact (h _ w (contained (reachableTrace G) a)).2
    exact (exactWindow n D f g W L).mp
      ⟨p,c,fun w a => (emb w a).1,fun w a => (emb w a).2⟩
  rintro ⟨iso,cap⟩
  obtain ⟨p,c,s,q⟩ := sufficient cap
  refine ⟨p,c,?_⟩
  intro x w r
  have a : NoGrant G x := iso x r.cover
  have h := toAllowed a r
  exact ⟨a,s w h,q w h⟩

theorem jointDeadline (G : Net V) {n : Nat} {L : Delays} (b : Sorted n L) (D f g W : Nat) :
    Joint G n D f g W L ↔
      (∃ side, Cut G side) ∧ f+g+1 ≤ n ∧ D + L (f+g) ≤ W := by
  rw [jointIff,cutIff,orderStat b]
  rfl

-- One fixed computable decision rule for every covered implementation.
-- The graph certificate is a premise of the safety case, not a policy input.
theorem deployedRule {R : Type} {G : Net V} {n D f g W : Nat} {L : Delays}
    (signal : R → Signal V) (record : R → World)
    (link : ∀ r, Physical G n D f g L (signal r) (record r))
    {side : Signal V} (cut : Cut G side) (cap : f+g+1≤K n D W L) :
    Causal n (rule n D f L W) ∧
    ∀ r, NoGrant G (signal r) ∧ Meets (rule n D f L W) W (record r) := by
  refine ⟨ruleCausal n D f L W,?_⟩
  intro r
  have a : NoGrant G (signal r) := (cutIff G).mpr ⟨side,cut⟩ _ (link r).cover
  have h := toAllowed a (link r)
  exact ⟨a,ruleSound n D f g L W _ h,fun c =>
    ⟨W,Nat.le_refl W,ruleProgress cap h c (by omega)⟩⟩

theorem concrete :
    Joint quietNet 3 4 1 1 5 mixed ∧
    ¬Joint quietNet 3 4 1 1 4 mixed ∧
    ¬Joint switched 3 4 1 1 5 mixed := by
  rw [jointIff,jointIff,jointIff]
  exact ⟨⟨quietIsolated,by decide⟩,fun h => (by decide : ¬ (1+1+1≤K 3 4 4 mixed)) h.2,
    fun h => acrossChange h.1⟩
end Separation
