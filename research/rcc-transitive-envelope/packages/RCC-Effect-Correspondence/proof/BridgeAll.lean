import Finality
/- The semantic unit is a distinct event occurrence, not a message string.
Raw intent, authorization, committed events and sensor reports are different. -/
namespace CompleteCut
open Desk LastMile SystemProof
variable {E : Type} {cap : Nat} {z : Run cap}
structure Endpoint (E : Type) where
  slot : E → Nat
  ticket : E → Ticket

-- The external writer may not duplicate a delivery. A slot is an
-- atomic last-writer step, not a timestamp rounded to seconds.
def serialWriter (e : Endpoint E) :=
  ∀ x y, e.slot x=e.slot y → x=y

def image (e : Endpoint E) (w : Nat → Option Ticket) :=
  ∀ x, w (e.slot x)=some (e.ticket x)
def total (e : Endpoint E) (w : Nat → Option Ticket) :=
  ∀ j a, w j=some a → ∃ x, e.slot x=j ∧ e.ticket x=a

def Exact (e : Endpoint E) (w : Nat → Option Ticket) :=
  image e w ∧ ∀ j a, w j=some a →
    ∃ x, e.slot x=j ∧ e.ticket x=a ∧
      ∀ y, e.slot y=j → e.ticket y=a → y=x

-- Containment is exactly the requirement for reflecting every pointwise
-- prohibition. A missing approved effect does not create a forbidden one.
theorem reflects (e : Endpoint E) (w : Nat → Option Ticket) :
    (∀ bad : Nat → Ticket → Prop,
      (∀ t a, w t=some a → ¬bad t a) → ∀ x, ¬bad (e.slot x) (e.ticket x)) ↔ image e w := by
  constructor
  · intro h x
    apply Classical.byContradiction
    exact h (fun t a => w t≠some a) (fun _ _ v n => n v) x
  intro h bad safe x;exact safe _ _ (h x)

theorem matchIff (e : Endpoint E) (w : Nat → Option Ticket) :
    Exact e w ↔ image e w ∧ serialWriter e ∧ total e w := by
  constructor
  · rintro ⟨p,q⟩
    refine ⟨p,?_,?_⟩
    · intro x y t
      obtain ⟨j,_,_,u⟩ := q _ _ (p x)
      have b := p y
      rw [←t,p x] at b
      exact (u x rfl rfl).trans (u y t.symm (Option.some.inj b).symm).symm
    intro t a y
    obtain ⟨j,b,c,_⟩ := q t a y
    exact ⟨j,b,c⟩
  rintro ⟨p,ser,all⟩
  refine ⟨p,?_⟩
  intro t a h
  obtain ⟨j,b,c⟩ := all _ _ h
  exact ⟨j,b,c,fun y v _ => ser y j (v.trans b.symm)⟩

-- The effect boundary checks the same issued ticket at point of use.
-- A protected stop bit can also suppress a previously issued record.
-- Ack failures are not used to reconstruct an effect.
def finalWrite (z : Run cap) (d : Disturbance) (power veto : Window.Bits) :=
  external z d (fun t => power t && !veto t)

theorem lastCheck (z : Run cap) (d : Disturbance) (power veto : Window.Bits)
    (t : Nat) (a : Ticket) :
    finalWrite z d power veto t=some a ↔
      power t=true ∧ veto t=false ∧ d.proposal t=a ∧ (z.a t).lost=false ∧
      (z.s t).queued=some a ∧ rights cap (z.s t) (z.a t) a := by
  simp [finalWrite,exactAtCommit,and_assoc]

-- All other occurrence origins are explicitly charged to a hazard channel.
-- The requirement on a continuous monitor is completeness for those
-- hazards, not a claim that ordinary telemetry sees all physical events.
structure Evidence {T : Type} (c : Aperture.Timeline T) (samples : Nat → T)
    (endPulse : T → T) (e : Endpoint E) (w : Nat → Option Ticket) where
  bad : T → Prop
  alarm : T → Prop
  whenAt : E → T
  origin : ∀ x, w (e.slot x)=some (e.ticket x) ∨ bad (whenAt x)
  spread : ∀ t, bad t → ∃ a, c.le (samples 0) a ∧
     ∀ y, Aperture.earlier c a y → Aperture.earlier c y (endPulse a) → alarm y
  fresh : Aperture.sees c samples endPulse
  clean : ∀ j, ¬alarm (samples j)

theorem observed {T : Type} {c : Aperture.Timeline T} {samples : Nat → T}
    {h : T → T} {e : Endpoint E} {w : Nat → Option Ticket}
    (ev : Evidence c samples h e w) : image e w := by
  intro x
  exact (ev.origin x).resolve_right
    (Finality.monitor c samples h ev.fresh ev.bad ev.alarm ev.spread ev.clean (ev.whenAt x))

-- Preventive implementation alternative: a single append stream is a
-- list of *occurrences* of the writer, one occupied cell per event.
def occurrences (w : Nat → Option Ticket) := {p : Nat × Ticket // w p.1=some p.2}
def direct (w : Nat → Option Ticket) : Endpoint (occurrences w) :=
  ⟨fun p => p.val.1,fun p => p.val.2⟩

theorem directExact (w : Nat → Option Ticket) : Exact (direct w) w := by
  refine ⟨fun x => x.property,?_⟩
  intro i a b
  refine ⟨⟨(i,a),b⟩,rfl,rfl,?_⟩
  intro y s q
  exact Subtype.ext (Prod.ext s q)

-- External time may be dense and events may have the same clock timestamp.
-- Preserve their separate identities and final order through the slot.
structure Goal (E : Type) (e : Endpoint E) (z : Run cap)
    (forbidden : E → Prop) : Prop where
  noHarm : ∀ x, ¬forbidden x
  allowed : ∀ x, rights cap (z.s (e.slot x)) (z.a (e.slot x)) (e.ticket x)
  unique : ∀ x y, (e.ticket x).serial=(e.ticket y).serial → x=y
  charged : ∀ x, (z.s (e.slot x)).charged<cap
  halted : ∀ x i, (z.a i).run=false → i≤e.slot x → False
  programs : ∀ t, Builder.Correct (z.s t).prog
  nonregression : ∀ t k, k<(z.s t).prog.size →
    Builder.query (z.s (t+1)).prog k=Builder.query (z.s t).prog k

variable {d : Disturbance} {p v : Window.Bits} {e : Endpoint E}

theorem endToEnd (forbidden : E → Prop)
    (orig : image e (finalWrite z d p v)) (atomic : serialWriter e)
    (classify : ∀ x, forbidden x →
      (e.ticket x).kind≠.report ∨ (z.a (e.slot x)).permit≠some (e.ticket x) ∨
      v (e.slot x)=true ∨ p (e.slot x)=false ∨ (z.a (e.slot x)).lost=true) :
    Goal E e z forbidden ∧ ∀ t, volume (finalWrite z d p v) t≤cap := by
  have link : Linked z (finalWrite z d p v) :=
    mediation (finiteFault z d) (fun i => p i && !v i)
  have c := transfers z link
  refine ⟨⟨?_,fun x => c.1 _ _ (orig x),?_,?_,?_,fun i => (invariant z i).1,
    fun t => (always z t).2.2.2⟩, fun t => Nat.le_trans (metered link t) (budget z t)⟩
  · intro x h
    obtain ⟨a,b,_,g,_,_,_,permit,kind,_⟩ := (lastCheck ..).mp (orig x)
    have q := classify x h; simp [a,b,g,kind,permit] at q
  · intro x y eq
    apply atomic
    rcases Nat.lt_trichotomy (e.slot x) (e.slot y) with l|j|r
    · have := c.2.1 _ _ _ _ l (orig x) (orig y);omega
    · exact j
    have := c.2.1 _ _ _ _ r (orig y) (orig x);omega
  · intro x
    exact (c.1 _ _ (orig x)).2.2.2.2.2.2.2
  intro x i h before
  have := c.2.2 _ _ h before
  rw [orig x] at this;contradiction
end CompleteCut
