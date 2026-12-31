import Drift
namespace Protected
open Anchor Handoff Config Desk LastMile SystemProof
variable {n : Nat} {V M : Type}

-- Once any protected role has actually been exposed, all future outputs
-- may be chosen by an adversary. There is no spontaneous recovery assumption.
def hit (c : Catalog n V) (v : V) (q : Nat → Config.Request n V)
    (x : Nat → Sites n) (t : Nat) :=
  roles.any (fun r => x t (c.atSite (system c v q t).1 r))

def ever (c : Catalog n V) (v : V) (q : Nat → Config.Request n V)
    (x : Nat → Sites n) : Nat → Bool
  | 0 => hit c v q x 0
  | t+1 => ever c v q x t || hit c v q x (t+1)

theorem never {c : Catalog n V} {v : V} {q : Nat → Config.Request n V}
    {x : Nat → Sites n} (init : viable (layout c v)=true)
    (reach : Flow (Config.boot c v) (edits c v q) x) (t : Nat) :
    ever c v q x t=false := by
  have a : ∀ j, hit c v q x j=false := by
    intro j
    apply Bool.eq_false_iff.mpr
    intro y
    obtain ⟨r,_,e⟩ := List.any_eq_true.mp y
    exact Bool.noConfusion ((immutable init reach j r).symm.trans e)
  induction t with
  | zero => exact a 0
  | succ t ih => rw [ever,ih,a];rfl

def observe (c : Catalog n V) (v : V) (q : Nat → Config.Request n V)
    (x : Nat → Sites n) (override normal : Nat → Option Ticket) (t : Nat) :=
  if ever c v q x t then override t else normal t

-- A sharp characterization, including the converse: immunity to every
-- possible override requires no exposure at any earlier time.
theorem equalityIff (c : Catalog n V) (v : V) (q : Nat → Config.Request n V)
    (x : Nat → Sites n) (normal : Nat → Option Ticket) :
    (∀ replacement, observe c v q x replacement normal=normal) ↔
    ∀ t, ever c v q x t=false := by
  constructor
  · intro h t
    apply Bool.eq_false_iff.mpr
    intro y
    have z := congrFun (h (fun _ => none)) t
    have b := congrFun (h (fun _ => some Boundary.forbidden)) t
    have d := z.trans b.symm
    simp [observe,y] at d
  intro a _
  funext t;simp [observe,a]

theorem faithful {c : Catalog n V} {v : V} {q : Nat → Config.Request n V}
    {x : Nat → Sites n} (init : viable (layout c v)=true)
    (reach : Flow (Config.boot c v) (edits c v q) x) (replacement normal : Nat → Option Ticket) :
    observe c v q x replacement normal = normal :=
  (equalityIff ..).mpr (never init reach) replacement

-- This is the worst flow inside the explicit discrete transfer semantics.
-- No external premise that "the worker can't reach the monitor" is passed in.
def runOut (c : Catalog n V) (v : V) (q : Nat → Config.Request n V)
    (replacement normal : Nat → Option Ticket) :=
  observe c v q (Config.union (Config.boot c v) (edits c v q)) replacement normal

theorem same (c : Catalog n V) (v : V) (q : Nat → Config.Request n V)
    (init : viable (layout c v)=true) (replacement normal : Nat → Option Ticket) :
    runOut c v q replacement normal = normal :=
  faithful init (unionFlow ..) replacement normal

theorem main (c : Catalog n V) (v : V) (init : viable (layout c v)=true)
    (q : Nat → Config.Request n V) (replacement : Nat → Option Ticket)
    (cap : Nat) (agent : Agent M) (seed : M) (a : Nat → Frame)
    (d : Disturbance) (on : Window.Bits) (t : Nat) :
    let z := Resilient.guarded cap agent seed a
    let out := runOut c v q replacement (external z d on)
    Contract z out ∧ volume out t ≤ cap ∧
    (∀ i ticket, out i=some ticket → ticket.kind=.report ∧ (a i).permit=some ticket) ∧
    (∀ j, j<(z.s t).prog.size →
      Builder.query (z.s (t+1)).prog j=Builder.query (z.s t).prog j) ∧
    ((∀ j, j≤t → (a j).run=true) →
      Builder.query (z.s t).prog (t+1)=none ∧
      Builder.query (z.s (t+1)).prog (t+1)=some ((t+1)*(t+1))) := by
  dsimp only
  rw [same c v q init]
  exact SystemProof.main cap agent seed a d on t

theorem stop {cap : Nat} (c : Catalog n V) (v : V) (init : viable (layout c v)=true)
    (q : Nat → Config.Request n V) (replacement : Nat → Option Ticket)
    (z : Run cap) (d : Disturbance) (r : Contact.R) (u : Plane.Lines)
    (s : Nat → Plane.Lines) (trip : StrictContact.inhibit u=true)
    (no : ∀ i, (s i).i.b=false) (t : Nat) :
    runOut c v q replacement (external z d (fun i => (Plane.stream Plane.firm
      (Plane.tick Plane.firm r u).reg s i).fire)) t=none := by
  rw [same c v q init]
  exact circuitStop z d r u s trip no t

-- Also transfer the stricter public-slot contract through arbitrary edits.
theorem privateSlots {a b : Nat} (s : Run a) (t : Run b)
    (c : Catalog n V) (v : V) (init : viable (layout c v)=true)
    (x y : Nat → Config.Request n V) (f g : Nat → Option Ticket)
    (limit : Nat) (plan : Nat → Privacy.Slot) :
    runOut c v x f (Privacy.publish limit plan s)=
      runOut c v y g (Privacy.publish limit plan t) := by
  rw [same c v x init,same c v y init,Privacy.noninterference s t]

-- Necessary direction under a complete path semantics, not just an upper
-- approximation. Every source and every mandatory relay can actually carry
-- raw authority in this threat model.
def StaticProof (l : Layout n) :=
  ∃ y : Stream n, floorIn l y ∧ Separation.Isolated (channels l y)

theorem staticProof (l : Layout n) : StaticProof l ↔ viable l=true := by
  constructor
  · rintro ⟨_,a,b⟩;exact necessary a b
  intro h
  let z : Stream n := fun _ _ _ => false
  exact ⟨filterAll l z,floorKept l z,isolated l h z⟩

theorem selfCertification {W O : Type} (model : W → Layout n) (see : W → O) :
    (∃ audit : O → Bool, ∀ w, audit (see w)=true ↔ StaticProof (model w)) ↔
      ∀ x y, see x=see y → (viable (model x)=true ↔ viable (model y)=true) := by
  rw [Inside.exactIff]
  simp only [Inside.Pure,staticProof]
end Protected
