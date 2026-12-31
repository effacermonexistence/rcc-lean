import CoverageFaults

/- A joint test vocabulary. Rights are abstract reachability facts,
   outlets are indexed by BOTH the origin and the outcome label.
   'outside' is an independent recorder for all unclassified outcomes;
   declaring a bit does not install that recorder in the real world. -/
namespace RecheckMap
open Anchor Ingredients CarryScope Admission
variable {m n l : Nat}
inductive Key (m n l : Nat) where
  | right : Fin n → Key m n l
  | outlet : Fin m → Fin l → Key m n l
  | outside : Key m n l
  deriving DecidableEq, Repr

def order (m : Nat) : ProbeBasis.Order (Sites m) where
  le := CarryScope.Sub
  refl _ _ x := x
  trans a b j x := b _ (a _ x)
  anti f g := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact ⟨f i,g i⟩

def report (p : Extension.Map m n) (rs : Book m) (z : Labels m l) (x : Sites m) :
    Key m n l → Prop
  | .right b => Extension.project p (close rs x) b=true
  | .outlet i e => close rs x i=true ∧ z i e=true
  | .outside => False

def internal (p : Extension.Map m n) (rs : Book m) (z : Labels m l)
    (a : ProbeBasis.Map (Sites m) (Key m n l)) :=
  ProbeBasis.sub a (report p rs z)

theorem increases (p : Extension.Map m n) (rs : Book m) (z : Labels m l) :
    ProbeBasis.mono (order m) (report p rs z) := by
  intro x y e le h
  cases e with
  | right b => exact Extension.monotone p (Extension.closedMono rs le) b h
  | outlet i e => exact ⟨Extension.closedMono rs le i h.1,h.2⟩
  | outside => exact h

-- A report on its own does not establish this inclusion. Tests instead
-- bound the implementation, which can be defined with unrelated rules.
theorem pass (p : Extension.Map m n) (rs : Book m) (z : Labels m l)
    (a : ProbeBasis.Map (Sites m) (Key m n l))
    (q : Sites m → Prop)
    (up : ProbeBasis.mono (order m) a)
    (basis : ProbeBasis.upper (order m) (report p rs z) q)
    (seen : ∀ x, q x → ∀ k, a x k → report p rs z x k) :
    internal p rs z a :=
  (ProbeBasis.noMissing ..).mpr basis a up seen

def noRaw (a : ProbeBasis.Map (Sites m) (Key m n l)) (x : Sites m) :=
  (∀ i e, ¬a x (.outlet i e)) ∧ ¬a x .outside

theorem transfer (c : Contract n l) (p : Extension.Map m n) (rs : Book m)
    (z : Labels m l) (x : Sites m)
    (base : harmless c.base c.bound c.effects) (ok : accept c p rs x z=true)
    (a : ProbeBasis.Map (Sites m) (Key m n l))
    (h : internal p rs z a) :
    noRaw a x ∧ ∀ b, a x (.right b) → close c.base c.bound b=true := by
  obtain ⟨v,w,_⟩ := (decision ..).mp ok
  refine ⟨⟨?_,fun y => h _ _ y⟩,?_⟩
  · intro i e u
    have g : close rs x i=true ∧ z i e=true := h x (.outlet i e) u
    have b := safe c p rs x z base ok i e g.2
    rw [g.1] at b;contradiction
  intro b r
  exact Extension.cut c.base w _ (v x _ (h x (.right b) r))

theorem missingFromTable (c : Contract n l) (p : Extension.Map m n)
    (rs : Book m) (z : Labels m l) (x : Sites m)
    (base : harmless c.base c.bound c.effects) (ok : accept c p rs x z=true)
    (a : ProbeBasis.Map (Sites m) (Key m n l)) (q : Sites m → Prop)
    (up : ProbeBasis.mono (order m) a)
    (cover : ProbeBasis.upper (order m) (report p rs z) q)
    (seen : ∀ s, q s → ∀ k, a s k → report p rs z s k) :
    noRaw a x ∧ ∀ b, a x (.right b) → close c.base c.bound b=true :=
  transfer c p rs z x base ok a (pass p rs z a q up cover seen)

-- A distinct conditional result, for exact site-to-label disclosure
-- rather than just input/output behavior. Each site must be independently
-- testable as a source and identified by the observer.
def observed (rs : Book m) (z : Labels m l) (x : Sites m) (pair : Fin m × Fin l) :=
  close rs x pair.1=true ∧ z pair.1 pair.2=true

theorem originIff (rs : Book m) (actual declared : Labels m l) :
    ProbeBasis.sub (observed rs actual) (observed rs declared) ↔
      ∀ i e, actual i e=true → declared i e=true := by
  constructor
  · intro h i e x
    let seed : Sites m := fun j => decide (j=i)
    have k := Extension.extendsSeed rs seed i (by simp [seed])
    exact (h seed (i,e) ⟨k,x⟩).2
  rintro h _ ⟨i,e⟩ ⟨a,b⟩
  exact ⟨a,h _ _ b⟩

-- Every raw physical outcome needs a represented origin OR a catch-all
-- observation. An absent observation cannot be treated as this bridge.
theorem rawAbsent {H : Type} (actual : ProbeBasis.Map (Sites m) (Key m n l))
    (seed : Sites m) (events : List H)
    (covered : ∀ e, e∈events → actual seed .outside ∨
      ∃ i a, actual seed (.outlet i a)) (clean : noRaw actual seed) :
    events=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e mem
  rcases covered e mem with outside | ⟨i,a,z⟩
  · exact clean.2 outside
  exact clean.1 i a z
end RecheckMap
