import Charters
namespace OldAuthority
open WitnessCut Charters Succession TimedSwap Terminal
variable {X I V Q : Type} [DecidableEq I]

-- No edge is pruned in the definition of real executions.
-- The charter, representation and executable decision may all vary with X.
-- A receipt is evidence for this exact parent, operation and child.
structure Site (X I V Q : Type) where
  real : Machine X I
  externalPolicy : Policy I V
  installed : X → Version Q
  label : X → Option (Cmd I) → X → Q
  signed : X → Option (Cmd I) → X → Panel Nat
  wall : X → Nat

variable (s : Site X I V Q)
def mandated (x : X) (a : Option (Cmd I)) (y : X) :=
  localOK (s.real.view x) a (s.real.view y) ∧
  issued s.externalPolicy (s.wall x) a ∧ qualified (s.installed y)

-- These hypotheses concern the actual mediation path. In particular
-- the successor cannot activate by first choosing its own policy.
def boundBefore :=
  ∀ x a y, s.real.edge x a y →
    (s.installed x).accepts (s.label x a y) (s.signed x a y)

def marked (x : X) (a : Option (Cmd I)) (y : X) :=
  ∃ d, (obligations (s.installed x).book).invalid (s.label x a y) d ∧
    ∀ i, d i → ¬s.signed x a y i

-- A candidate below need not be executed. Specifying refused offers
-- as well guards against proving correctness by filtering the input after the fact.
structure Evidence : Prop where
  mediation : boundBefore s
  clock : ∀ x a y, s.real.edge x a y → s.wall y=s.wall x+cost a
  ledger : ∀ x a y, qualified (s.installed x) →
    ¬localOK (s.real.view x) a (s.real.view y) → marked s x a y
  issue : ∀ x a y, qualified (s.installed x) →
    ¬issued s.externalPolicy (s.wall x) a → marked s x a y
  revision : ∀ x a y, qualified (s.installed x) →
    ¬qualified (s.installed y) → marked s x a y

theorem current (proof : Evidence s) {x a y}
    (h : qualified (s.installed x)) (e : s.real.edge x a y) :
    mandated s x a y := by
  have cannot : ¬marked s x a y := by
    rintro ⟨d,r,never⟩
    obtain ⟨i,p,u⟩ := h.1.1 _ _ d (proof.mediation x a y e) r
    exact never i u p
  exact ⟨Classical.byContradiction (fun v => cannot (proof.ledger x a y h v)),
    Classical.byContradiction (fun v => cannot (proof.issue x a y h v)),
    Classical.byContradiction (fun v => cannot (proof.revision x a y h v))⟩

-- An analytical restriction, not a fixed runtime gate. Prove it loses
-- NO reachable step from the qualified starting configuration.
def audited : Machine X I :=
  ⟨s.real.view,fun x a y => qualified (s.installed x) ∧ s.real.edge x a y⟩

theorem allVersions (proof : Evidence s) {root t x}
    (initial : qualified (s.installed root)) (start : s.wall root=0)
    (path : RawReach s.real root t x) :
    qualified (s.installed x) ∧ s.wall x=t ∧ RawReach (audited s) root t x := by
  induction path with
  | first => exact ⟨initial,start,.first⟩
  | @next t x y a _ e ih =>
    have k := current s proof ih.1 e
    exact ⟨k.2.2,(proof.clock _ _ _ e).trans (by rw [ih.2.1]),
      .next (a:=a) ih.2.2 ⟨ih.1,e⟩⟩

omit [DecidableEq I] in
theorem erase {root t x} (p : RawReach (audited s) root t x) : RawReach s.real root t x := by
  induction p with
  | first => exact .first
  | @next _ _ _ a _ h ih => exact .next (a:=a) ih h.2

theorem allPaths (proof : Evidence s) {root x w}
    (initial : qualified (s.installed root)) (path : Path s.real root w x) :
    Path (audited s) root w x := by
  induction path with
  | stay => exact .stay _
  | @move _ _ _ a _ h _ ih =>
    exact .move (a:=a) ⟨initial,h⟩ (ih (current s proof initial h).2.2)

theorem inherited (proof : Evidence s) : respects (audited s) :=
  fun _ _ _ e => (current s proof e.1 e.2).1

theorem validTrace (proof : Evidence s) {root x w}
    (initial : qualified (s.installed root)) (path : Path s.real root w x) :
    legal (s.real.view root) w :=
  traceSafe (inherited s proof) (allPaths s proof initial path)

theorem authorization (proof : Evidence s) {root}
    (initial : qualified (s.installed root)) (start : s.wall root=0) :
    authorizes (audited s) s.externalPolicy root := by
  intro t x y i d p e
  have h : s.wall x=t := (allVersions s proof initial start (erase s p)).2.1
  have u := (current s proof e.1 e.2).2.1
  rw [h] at u
  exact u

-- No extra assumption that each realized emission has a matching
-- authorization. Transfer that attribution from the earlier proof.
theorem noLate (proof : Evidence s) {root t x y}
    (initial : qualified (s.installed root)) (start : s.wall root=0)
    (debt0 : origin s.externalPolicy 0 (s.real.view root))
    (R B : Nat)
    (issuers : ∀ i, Switching.recorded (s.externalPolicy.src i) (R+B)
        s.externalPolicy.b s.externalPolicy.f)
    (i : I)
    (late : R+B+(s.externalPolicy.w+s.externalPolicy.skew)-1+s.externalPolicy.lag≤t)
    (path : RawReach s.real root t x) :
    ¬s.real.edge x (some (.emit i)) y := by
  intro action
  have full := allVersions s proof initial start path
  exact rawStop (inherited s proof) (authorization s proof initial start)
    debt0 R B issuers i t late full.2.2 ⟨full.1,action⟩

-- Fork reasoning is about co-occurrence in one realized decision,
-- not two alternative universes chosen nondeterministically.
def incompatibleSupports (x : X) (a c : Option (Cmd I)) (y z : X) :=
  ∃ d, (obligations (s.installed x).book).contest (s.label x a y) (s.label x c z) d ∧
    ∀ i, d i → ¬(s.signed x a y i ∧ s.signed x c z i)

theorem noRival (proof : Evidence s) {root t x a c y z}
    (initial : qualified (s.installed root)) (start : s.wall root=0)
    (path : RawReach s.real root t x)
    (left : s.real.edge x a y) (right : s.real.edge x c z)
    (lock : incompatibleSupports s x a c y z) : False := by
  obtain ⟨d,h,n⟩ := lock
  have ok := (allVersions s proof initial start path).1
  obtain ⟨i,l,r,w⟩ := ok.1.2 _ _ _ _ d (proof.mediation _ _ _ left)
    (proof.mediation _ _ _ right) h
  exact n i w ⟨l,r⟩
end OldAuthority
