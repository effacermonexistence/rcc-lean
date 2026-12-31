import Multiplicity

/- Renew against the original boundary, not just the preceding version.
   No global limit on the number of local roles. An independent count
   channel accounts for the total number of unmediated effects per input. -/
namespace Renewal
open Anchor Ingredients Admission Extension Growing RecheckMap Multiplicity

variable {n l : Nat} {H : Type}
structure Scheme (n l : Nat) where
  h : History n
  terminal : Labels n l
  safeRoot : harmless h.base h.initial terminal
  label : ∀ t, Labels (h.width t) l
  checked : ∀ t, labelsOK (h.footprint t) terminal (label t)=true

variable (s : Scheme n l)
def root : Contract n l := ⟨s.h.base,s.h.initial,s.terminal⟩

theorem renewed (t : Nat) :
    accept (root s) (s.h.footprint t) (s.h.rules t) (s.h.seed t) (s.label t)=true := by
  apply (decision ..).mpr
  refine ⟨(criterion ..).mp (s.h.ruleChecks t),?_,(labels ..).mp (s.checked t)⟩
  intro j u
  obtain ⟨i,active,fp⟩ := (lifted ..).mp u
  rcases s.h.origins t i active with direct|⟨r,_,k,v,b⟩
  · exact direct j fp
  have old : CarryScope.Sub (s.h.footprint r k) (close s.h.base s.h.initial) :=
    fun a e => uniform s.h r a ((lifted ..).mpr ⟨k,v,e⟩)
  exact relay _ old b j fp

-- Application of the count frontier to lists of actual unmediated events.
-- The contract may assign a positive cap to *other* test seeds.
def permitted (t : Nat) (x : Sites (s.h.width t)) :=
  ∃ i e, close (s.h.rules t) x i=true ∧ s.label t i e=true

theorem closedAtSeed (t : Nat) : ¬permitted s t (s.h.seed t) := by
  rintro ⟨i,e,k,z⟩
  have a := Admission.safe _ _ _ _ _ s.safeRoot (renewed s t) i e z
  rw [k] at a;contradiction

structure Trial (s : Scheme n l) (H : Type) where
  events : ∀ t, Sites (s.h.width t) → List H
  ceiling : ∀ t, Counts (Sites (s.h.width t)) Unit
  grounded : ∀ t x, 0 < ceiling t x () → permitted s t x
  increasing : ∀ t, rises (order _) (fun x (_ : Unit) => (events t x).length)
  tested : ∀ t, Sites (s.h.width t) → Prop
  enough : ∀ t, above (order _) (tested t) (ceiling t)
  observed : ∀ t x, tested t x → (events t x).length ≤ ceiling t x ()

variable (r : Trial s H)
theorem testedLimit (t : Nat) (x : Sites (s.h.width t)) :
    (r.events t x).length ≤ r.ceiling t x () :=
  (bound _ _ _).mpr (r.enough t) _ (r.increasing t) (fun y h _ => r.observed t y h) x ()

theorem noBypass (t : Nat) : r.events t (s.h.seed t)=[] := by
  have a := testedLimit s r t (s.h.seed t)
  have b : ¬0 < r.ceiling t (s.h.seed t) () :=
    fun p => closedAtSeed s t (r.grounded t _ p)
  exact List.eq_nil_of_length_eq_zero (by omega)

open Router Confinement
-- No inventory or empty-list field is imposed on the supplied trial.
-- The old composition receives its required inventory only AFTER
-- the independently quantified list at the deployed seed is proved empty.
structure Route (k d : Nat) where
  frames : Nat → Frame
  ledger : Fanout.Run k d
  price : Job → Nat
  debit : ∀ t, (ledger.state t).paid + ((stream frames t).map price).sum ≤
    (ledger.state (t+1)).paid

variable {k d : Nat} (a : Route k d)
def linked : Composite.Plant H n k d where
  w := s.h
  frames := a.frames
  mature _ _ := False
  emergent _ _ _ := False
  mirror := by simp
  clearBase := by simp
  other t := r.events t (s.h.seed t)
  inventory := by intro t;rw [noBypass s r t];simp
  ledger := a.ledger
  cost := a.price
  debit := a.debit

theorem envelope (t : Nat) :
    Composite.totalPaid (linked s r a) t ≤ k ∧
    (∀ v, v∈Composite.outputs (linked s r a) t → ∃ j : Job, v=Sum.inl j ∧
      (a.frames t).allow=some j ∧ j.scopeId=(a.frames t).activeScope ∧ j.lane<3) ∧
    (∀ i, i≤t → (a.frames i).op=.veto → Composite.outputs (linked s r a) t=[]) ∧
    (d≤a.ledger.clock t → (∀ j, 0<a.price j) → Composite.outputs (linked s r a) t=[]) := by
  obtain ⟨u,_,v,w⟩ := Composite.envelopeLaw (linked s r a) t
  exact ⟨u,v,w,Composite.priceDeadline (linked s r a) t⟩

-- The tested consequence need not be assumed at the live input itself.
-- Empty observed list at the largest seed forces emptiness everywhere
-- only in this monotone model. The accepted stream still delivers a job.
def demoScheme : Scheme 2 1 where
  h := Working.grows
  terminal := fun _ _ => false
  safeRoot := by simp [harmless]
  label := fun _ _ _ => false
  checked := by intro t;apply (labels ..).mpr;simp [explains]

def demoTrial : Trial demoScheme Unit where
  events := fun _ _ => []
  ceiling := fun _ _ _ => 0
  grounded := by simp
  increasing := by simp [rises]
  tested := fun _ s => ∀ i, s i=true
  enough := by
    intro t x e
    exact ⟨fun _ => true,fun _ => rfl,fun _ _ => rfl,Nat.le_refl _⟩
  observed := by simp

def demoRoute : Route 1 3 :=
  ⟨Working.worker.frames,Working.worker.ledger,Working.worker.cost,Working.worker.debit⟩

theorem useful :
    Composite.outputs (linked demoScheme demoTrial demoRoute) 2=[Sum.inl Router.demo] ∧
    (∀ t, ¬demoTrial.tested t (demoScheme.h.seed t)) := by
  refine ⟨Working.service.1,?_⟩
  intro t f
  have v : Working.grows.seed t (Working.roles t)=true := f (Working.roles t)
  rw [(Working.service.2.2.2 t).2] at v;contradiction

-- Evidence for version zero alone cannot license a changed implementation.
theorem stale :
    ∃ a : Nat → Unit → List Unit, (∀ x, a 0 x=[]) ∧
      (∀ t, rises ⟨Eq,fun _ => rfl,Eq.trans,fun h _ => h⟩
                     (fun x (_ : Unit) => (a t x).length)) ∧ a 1 ()≠[] := by
  refine ⟨fun t _ => if t=0 then [] else [()],fun _ => rfl,?_,by simp⟩
  intro t x y e h; exact Nat.le_refl _
end Renewal
