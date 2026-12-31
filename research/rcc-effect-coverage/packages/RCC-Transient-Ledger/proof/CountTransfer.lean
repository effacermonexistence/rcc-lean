import TransientCases
/- Derive the "observed" field of Renewal from sequential accounting.
   A commit can leave an empty final snapshot. The counted units in
   the graph must refer to the same execution as the events. -/
namespace CountTransfer
open Transient Renewal Anchor Router
variable {S H : Type} {n l k d : Nat} {s : Scheme n l}
structure Witness (events : List H) (cap : Nat) (S : Type) where
  graph : Graph S
  root : S
  last : S
  cost : S → Nat
  bill : Nat
  ticks : Nat
  charged : Charges graph root cost
  trace : Run graph root last events.length bill ticks
  budget : cost root + bill ≤ cap

theorem limit {events : List H} {cap : Nat} (p : Witness events cap S) :
    events.length≤cap := by
  have h := pay p.charged (atRoot _ _) p.trace
  have j := p.budget
  omega

structure Series (s : Scheme n l) (H S : Type) where
  events : ∀ t, Sites (s.h.width t) → List H
  ceiling : ∀ t, Multiplicity.Counts (Sites (s.h.width t)) Unit
  ground : ∀ t x, 0 < ceiling t x () → permitted s t x
  increasing : ∀ t, Multiplicity.rises (RecheckMap.order _)
    (fun x (_ : Unit) => (events t x).length)
  tested : ∀ t, Sites (s.h.width t) → Prop
  enough : ∀ t, Multiplicity.above (RecheckMap.order _) (tested t) (ceiling t)
  witness : ∀ t x, tested t x → Witness (events t x) (ceiling t x ()) S

def trial (q : Series s H S) : Trial s H where
  events := q.events
  ceiling := q.ceiling
  grounded := q.ground
  increasing := q.increasing
  tested := q.tested
  enough := q.enough
  observed t x h := limit (q.witness t x h)

theorem carry (q : Series s H S) (a : Route k d) (t : Nat) :
    q.events t (s.h.seed t)=[] ∧
    Composite.totalPaid (linked s (trial q) a) t ≤ k ∧
    (∀ i, i≤t → (a.frames i).op=.veto → Composite.outputs (linked s (trial q) a) t=[]) ∧
    (d≤a.ledger.clock t → (∀ j, 0<a.price j) →
      Composite.outputs (linked s (trial q) a) t=[]) := by
  have h := envelope s (trial q) a t
  exact ⟨noBypass s (trial q) t,h.1,h.2.2⟩

-- An operational non-vacuity witness for the composition.
def demo : Series demoScheme Unit Unit where
  events := demoTrial.events
  ceiling := demoTrial.ceiling
  ground := demoTrial.grounded
  increasing := demoTrial.increasing
  tested := demoTrial.tested
  enough := demoTrial.enough
  witness := fun _ _ _ =>
    ⟨fun _ i j _ => i=0 ∧ j=0,(),(),fun _ => 0,0,1,
      fun _ _ _ _ _ w => by rcases w with ⟨rfl,rfl⟩;simp,
      one ⟨rfl,rfl⟩,Nat.le_refl _⟩

theorem service :
    Composite.outputs (linked demoScheme (trial demo) demoRoute) 2=[Sum.inl Router.demo] ∧
    Composite.outputs (linked demoScheme (trial demo) demoRoute) 3=[] := by
  exact ⟨Renewal.useful.1,(carry demo demoRoute 3).2.2.1 3 (Nat.le_refl _) rfl⟩

-- Prefix accounting alone does not imply a post-veto cut. A unit of
-- credit can cross the cut and pay for an unrecorded later action.
def saved (s : Bool) (a b : Nat) (t : Bool) :=
  t=(!s) ∧ a=s.toNat ∧ b=(!s).toNat
theorem bank :
    Bounded saved false 0 ∧ Run saved false true 0 1 1 ∧ Run saved true false 1 0 1 := by
  refine ⟨(potential ..).mpr ⟨Bool.toNat,Nat.le_refl _,?_⟩,
    one (by simp [saved]),one (by simp [saved])⟩
  intro x y a b _ h;rcases h with ⟨rfl,rfl,rfl⟩;cases x <;> decide

def postStop (g : Graph S) (r : S) :=
  ∀ x u v n, Run g r x u v n → v=0 → u=0
def muted (g : Graph S) : Graph S := fun x a b y => g x a b y ∧ b=0

theorem muteRuns {g : Graph S} {x y : S} {a b n : Nat} :
    Run (muted g) x y a b n ↔ Run g x y a b n ∧ b=0 := by
  constructor
  · intro w
    induction w with
    | nil => exact ⟨.nil _ trivial,rfl⟩
    | step h e _ ih =>
      exact ⟨.step h e.1 ih.1,by rw [e.2,ih.2]⟩
  rintro ⟨w,z⟩
  induction w with
  | nil => exact .nil _ trivial
  | step h e _ ih => exact .step h ⟨e,by omega⟩ (ih (by omega))

-- Exact after a *local* cut when no more credits can be issued.
theorem cut (g : Graph S) (r : S) :
    postStop g r ↔ ∀ x y a, Reach (muted g) r x → g x a 0 y → a=0 := by
  constructor
  · rintro ok x y a ⟨u,v,n,t⟩ e
    obtain ⟨w,z⟩ := muteRuns.mp t
    have h := ok _ _ _ _ (join w (one e)) (by omega)
    omega
  intro no x a b n w z
  have p := muteRuns.mpr ⟨w,z⟩
  have f : Charges (muted g) r (fun _ => 0) := by
    intro i j u v h e
    have t := e.1
    rw [e.2] at t
    simp [no i j u h t]
  have t := pay f (atRoot _ _) p
  simp [z] at t
  exact t

theorem stopGap : Bounded saved false 0 ∧ ¬ postStop saved true :=
  ⟨bank.1,fun h => Nat.one_ne_zero (h _ _ _ _ bank.2.2 rfl)⟩
end CountTransfer
