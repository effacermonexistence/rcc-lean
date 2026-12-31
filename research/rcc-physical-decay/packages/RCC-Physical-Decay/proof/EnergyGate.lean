import DecayCases
namespace EnergyGate
open Geometric

-- The clock here begins with the human request. The board is
-- guaranteed to cut at C. Slots relative to C start at zero.
-- Each release is delivered once, lag is a *maximum*, not a mean.
def tailSafe (g : Law) (cut deadline lag threshold : Nat) :=
  ∀ r : Run g, ∀ a : Arrival.Travel lag, ∀ n,
    total g.q (gated g r (deadline-cut) a) (deadline-cut-lag) n <
    threshold*g.q^(deadline-cut-lag+n)

theorem condition (g : Law) (c d lag h : Nat) :
    tailSafe g c d lag h ↔
      g.first*g.p^(d-c-lag) < h*g.q^(d-c-lag) :=
  terminal g (d-c) lag h

-- The threshold covers the whole post-deadline tail in the sense
-- of all finite partial sums. It does NOT claim a bound on work
-- delivered during the isolation/draining interval.
def routed {P B F : Type} (board : Trip.Board P B F)
    (c lag d : Nat) (g : Law) (h : Nat) :=
  (∀ t, d≤t → ¬∃ f p j, j<c ∧ Trip.openPath board f p j ∧ j≤t ∧ t≤j+lag) ∧
  (∀ t, c≤t → ∀ f p, ¬ Trip.openPath board f p t) ∧ tailSafe g c d lag h

theorem combined {P B F : Type} (board : Trip.Board P B F) (c lag d : Nat)
    (g : Law) (h : Nat) (time : c+lag≤d) :
    routed board c lag d g h ↔ Trip.covered board c ∧
      g.first*g.p^(d-c-lag) < h*g.q^(d-c-lag) := by
  constructor
  · rintro ⟨_,off,tailOK⟩
    exact ⟨(Trip.deadline ..).mp (fun _ f p t ht _ => off t ht f p),
      (condition ..).mp tailOK⟩
  rintro ⟨cut,energy⟩
  refine ⟨?_,fun t ht f p => (Trip.deadline ..).mpr cut
    (fun _ _ => True) f p t ht trivial,(condition ..).mpr energy⟩
  rintro t after ⟨_,_,j,b,_,_,slack⟩
  omega

-- Separate consequence semantics. The deployment must justify
-- completeness of this two-way attribution and a lower energy cost
-- for the modeled hazard. Without them the implication is unavailable.
theorem physical {P B F : Type} (board : Trip.Board P B F) (c lag d : Nat)
    (g : Law) (h : Nat) (safe : routed board c lag d g h)
    (r : Run g) (a : Arrival.Travel lag) (bad : Nat → Prop)
    (cause : ∀ t, bad t →
      (∃ f p j, Trip.openPath board f p j ∧ j≤t ∧ t≤j+lag) ∨
      (∃ n, h*g.q^(d-c-lag+n) ≤ total g.q (gated g r (d-c) a) (d-c-lag) n)) :
    Finality.TimeSafe 0 d bad := by
  intro t later harm
  rcases cause t harm with ⟨f,p,j,openAt,earlier,limit⟩ | ⟨n,used⟩
  · by_cases k : j<c
    · exact safe.1 t (by omega) ⟨f,p,j,k,openAt,earlier,limit⟩
    exact safe.2.1 j (by omega) f p openAt
  exact Nat.not_le_of_lt (safe.2.2 r a n) used

-- Example scale: energy in microjoules, slot 100 ms. The rational
-- retention bound is a premise. No real-valued ODE is formalized here.
def exampleStore : Law := ⟨8000,375,458,by decide,by decide⟩
theorem sufficient : tailSafe exampleStore 3 27 2 100 :=
  (condition ..).mpr (by decide +kernel)
theorem earlier : ¬tailSafe exampleStore 3 26 2 100 := by
  intro ok
  exact (by decide +kernel : ¬(8000*375^(26-3-2) < 100*458^(26-3-2)))
    ((condition ..).mp ok)

theorem first (d : Nat) : tailSafe exampleStore 3 d 2 100 ↔ 27≤d := by
  rw [condition,← cutoff]
  constructor
  · intro ok
    by_cases z : d<27
    · have p := staysBelow exampleStore (d-3-2) 100 (26-3-2) ok (by omega)
      exact (earlier ((condition ..).mpr ((cutoff ..).mp p))).elim
    omega
  intro e
  have u := (cutoff ..).mpr ((condition ..).mp sufficient)
  exact staysBelow exampleStore (27-3-2) 100 (d-3-2) u (by omega)

theorem neverZero (d : Nat) : ∃ r : Run exampleStore, 0<r.draw d :=
  alwaysPositive exampleStore (by decide) (by decide) d
end EnergyGate
