import CutExample

namespace ActualBridge
open Anchor Frontier Separation Binding Plane
variable {V : Type} {n : Nat}

/- Roles and physical identities may move. The map is allowed to collapse many
concrete sites into one abstract site. It must cover every injection and edge,
including aliasing, storage, role changes and migration. -/
structure BindingMap (real : Net V) (l : Layout n) (offer : Stream n) where
  site : Nat → V → Fin n
  roots : ∀ t v, real.inject t v → l.source (site t v)=true
  steps : ∀ t u v, real.link t u v → filterAll l offer t (site t u) (site (t+1) v)=true
  targets : ∀ t v, real.sink v → l.protectedSite (site t v)=true

theorem projectPath {real : Net V} {l : Layout n} {offer : Stream n}
    (b : BindingMap real l offer) {t : Nat} {v : V}
    (p : Path real t v) :
    Path (channels l (filterAll l offer)) t (b.site t v) := by
  induction p with
  | source s => exact .source (b.roots _ _ s)
  | relay _ e ih => exact .relay ih (b.steps _ _ _ e)

theorem transfer {real : Net V} {p : Survey n} {a : Edges n} {offer : Stream n}
    (cert : coversAll p a) (b : BindingMap real (upper p a) offer) :
    Isolated real := by
  apply (pathIff _).mpr
  intro t v sink path
  exact (pathIff _).mp (isolated _ ((robust ..).mp cert) offer)
    t (b.site t v) (b.targets t v sink) (projectPath b path)

-- The local clock includes each relevant microstep. Final contact grants
-- are sampled in this clock, not merely at software method-entry times.
def grants (r : Reg) (s : Lines) (u : Nat → Lines) : Window.Bits :=
  fun t => (Fidelity.atTime DeviceCapture.point (look DeviceCapture.point r s).reg u t).fire

-- Every observed effect must have one of three origins. No assumption that
-- all outputs are mediated: bypass flow and residual stock are explicit.
def origins (real : Net V) (flow : Signal V) (grant residual obs : Window.Bits) :=
  ∀ t, obs t=true → grant t=true ∨ (∃ v, real.sink v ∧ flow t v) ∨ residual t=true

theorem split {real : Net V} {flow : Signal V} (sig : Admissible real flow)
    (iso : Isolated real) {grant residual obs : Window.Bits}
    (src : origins real flow grant residual obs) (t : Nat)
    (veto : grant t=false) (drained : residual t=false) : obs t=false := by
  apply Bool.eq_false_iff.mpr;intro e
  rcases src t e with y|⟨v,h,j⟩|x
  · exact Bool.noConfusion (veto.symm.trans y)
  · exact iso flow sig t v h j
  exact Bool.noConfusion (drained.symm.trans x)

-- A predictive bound on the tail needs no clean observation during drain.
theorem afterDeadline {real : Net V} {p : Survey n} {a : Edges n} {offer : Stream n}
    (cert : coversAll p a) (b : BindingMap real (upper p a) offer)
    {flow : Signal V} (sig : Admissible real flow)
    {r : Reg} {s : Lines} {u : Nat → Lines}
    (trip : StrictContact.inhibit s=true) (no : ∀ t, (u t).i.b=false)
    {x : Residual.Plant} {i gain drain deadline : Nat}
    (valid : Residual.Valid x i gain drain) (net : gain≤drain)
    (duration : i≤deadline*(drain-gain)) {obs : Window.Bits}
    (src : origins real flow (grants r s u) x.active obs) :
    ∀ t, deadline≤t → obs t=false := by
  intro t d
  apply split sig (transfer cert b) src t
  · exact Fidelity.stopped r s u trip no _ (fun _ h => h) t
  exact (Residual.cutoff ..).mpr ⟨net,duration⟩ x valid t d

-- A stronger retrospective verdict about the whole interval requires a
-- witness with enough temporal resolution and independent fault coverage.
theorem allTimes {real : Net V} {p : Survey n} {a : Edges n} {offer : Stream n}
    (cert : coversAll p a) (b : BindingMap real (upper p a) offer)
    {flow : Signal V} (sig : Admissible real flow)
    {r : Reg} {s : Lines} {u : Nat → Lines}
    (trip : StrictContact.inhibit s=true) (no : ∀ t, (u t).i.b=false)
    {x : Residual.Plant} {i gain drain : Nat} {scope : WitnessWindow.Scope}
    (valid : Residual.Valid x i gain drain) (net : gain≤drain)
    (duration : i≤scope.last*(drain-gain)) {obs : Window.Bits}
    (src : origins real flow (grants r s u) x.active obs)
    {z : Window.Feed} (q : WitnessWindow.Empty scope z)
    (cov : WitnessWindow.Coverage scope)
    (det : ∀ j, j<scope.last → obs j=true → WitnessWindow.Pulse scope z) :
    ∀ t, obs t=false := by
  intro t;by_cases l : scope.last≤t
  · exact afterDeadline cert b sig trip no valid net duration src t l
  obtain ⟨_,_,neg,pos⟩ := (WitnessWindow.observable scope).mpr cov
  apply Bool.eq_false_iff.mpr;intro e
  exact Bool.noConfusion ((neg _ q).symm.trans (pos _ (det t (by omega) e)))

-- Falsifier for whole-window safety inferred from tail safety.
theorem tailIsWeaker :
    (∃ v : Window.Bits, (∀ j, 3≤j → v j=false) ∧ v 1=true) ∧
    ¬WitnessWindow.Detector (WitnessWindow.oddGap 1) := by
  refine ⟨⟨fun j => decide (j=1),?_,rfl⟩,WitnessWindow.oneMiss⟩
  intro j a;exact decide_eq_false (by omega)
end ActualBridge
