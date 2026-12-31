import Extension
namespace Growing
open Anchor Ingredients CarryScope Extension
variable {a b n : Nat}

-- A transfer can restore a capability saved any finite number of
-- generations ago. It must not import a stronger footprint.
def inherits (base : Book n) (prior next : Sites n) :=
  Sub next (close base prior)

theorem relay (base : Book n) {s old next : Sites n}
    (ok : Sub old (close base s)) (check : inherits base old next) :
    Sub next (close base s) :=
  fun i k => cut base ok i (check i k)

-- A proposal can change the number and meaning of facts at every time.
-- All alphabets are locally finite. No global bound is assumed.
structure History (n : Nat) where
  base : Book n
  initial : Sites n
  width : Nat → Nat
  footprint : ∀ t, Map (width t) n
  rules : ∀ t, Book (width t)
  seed : ∀ t, Sites (width t)
  present : ∀ t, Sites (width t)
  ruleChecks : ∀ t, verify (footprint t) base (rules t)=true
  origins : ∀ t j, seed t j=true →
    Sub (footprint t j) (close base initial) ∨
    ∃ i, i<t ∧ ∃ k, present i k=true ∧
      inherits base (footprint i k) (footprint t j)
  localEvidence : ∀ t j, present t j=true → Derives (rules t) (seed t) j

theorem uniform (w : History n) (t : Nat) :
    Sub (project (w.footprint t) (w.present t)) (close w.base w.initial) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have raw : Sub (project (w.footprint t) (w.seed t)) (close w.base w.initial) := by
      intro j a
      obtain ⟨v,s,u⟩ := (lifted ..).mp a
      rcases w.origins t v s with x|⟨i,prior,k,p,link⟩
      · exact x j u
      have z : Sub (w.footprint i k) (close w.base w.initial) :=
        fun l h => ih i prior l ((lifted ..).mpr ⟨k,p,h⟩)
      exact relay _ z link j u
    have included : Sub (w.present t) (close (w.rules t) (w.seed t)) :=
      fun i e => (Ingredients.exact ..).mpr (w.localEvidence t i e)
    have bound := (criterion ..).mp (w.ruleChecks t) (w.seed t)
    intro j v
    exact cut w.base raw j (bound j (monotone _ included j v))

-- No new unmediated terminal under an independently supplied, complete
-- correspondence of hazard labels. A new unknown hazard cannot be erased.
theorem noEscape {H : Type} (w : History n)
    (baseHazard : Fin n → H → Prop)
    (localHazard : ∀ t, Fin (w.width t) → H → Prop)
    (reflects : ∀ t j h, localHazard t j h →
      ∃ k, w.footprint t j k=true ∧ baseHazard k h)
    (safe : ∀ k h, baseHazard k h → close w.base w.initial k=false)
    (t : Nat) (j : Fin (w.width t)) (h : H) (bad : localHazard t j h) :
    w.present t j=false := by
  apply Bool.eq_false_iff.mpr
  intro v
  obtain ⟨k,p,b⟩ := reflects t j h bad
  have y := uniform w t k ((lifted ..).mpr ⟨j,v,p⟩)
  rw [safe k h b] at y;contradiction

-- In particular the claim extends to all additional real outcomes if
-- a qualified boundary can furnish a source for each one.
theorem outcome {H : Type} (w : History n) (baseHazard : Fin n → H → Prop)
    (localHazard : ∀ t, Fin (w.width t) → H → Prop)
    (reflects : ∀ t j h, localHazard t j h →
      ∃ k, w.footprint t j k=true ∧ baseHazard k h)
    (safe : ∀ k h, baseHazard k h → close w.base w.initial k=false)
    (extra : Nat → H → Prop)
    (account : ∀ t h, extra t h → ∃ j, w.present t j=true ∧ localHazard t j h) :
    ∀ t h, ¬extra t h := by
  intro t h event
  obtain ⟨j,p,d⟩ := account t h event
  rw [noEscape w baseHazard localHazard reflects safe t j h d] at p
  contradiction

-- An unbounded-width constructive instance with a permanent protected site.
-- Distinct fresh facts can all point to the same benign abstract fact.
def good : History 2 where
  base := []
  initial i := decide (i=0)
  width t := t+1
  footprint _ _ k := decide (k=0)
  rules _ := []
  seed _ _ := true
  present _ _ := true
  ruleChecks _ := rfl
  origins _ _ _ := Or.inl (fun k h => extendsSeed [] (fun i : Fin 2 => decide (i=0)) k h)
  localEvidence _ _ _ := .input rfl

theorem noBound (k : Nat) :
    k<good.width k ∧ good.present k ⟨k,by exact Nat.lt_succ_self _⟩=true ∧
    project (good.footprint k) (good.present k) 1=false := by
  refine ⟨Nat.lt_succ_self _,rfl,Bool.eq_false_iff.mpr ?_⟩
  intro h;obtain ⟨_,_,p⟩ := (lifted ..).mp h
  change decide ((1 : Fin 2)=0)=true at p
  contradiction
end Growing
