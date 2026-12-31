import Aperture
import ExactRig
import System
/- Time of human request, time of recognition, time of effect are distinct.
A candidate grant may be suppressed if its validity at the endpoint is
ambiguous. Nontrivial useful service needs at least one safe information cell. -/
namespace Finality
variable {W O : Type}
def Acceptable (obs : W → O) (allowed : W → Prop) (rule : O → Prop) :=
  ∀ w, rule (obs w) → allowed w
def Certain (obs : W → O) (allowed : W → Prop) (v : O) :=
  ∀ w, obs w=v → allowed w
theorem maximal (obs : W → O) (allowed : W → Prop) (rule : O → Prop) :
    Acceptable obs allowed rule ↔ ∀ v, rule v → Certain obs allowed v := by
  constructor
  · intro h v r w m;apply h;rw [m];exact r
  intro h w r;exact h _ r w rfl

theorem mandatory (obs : W → O) (allowed required : W → Prop) :
    (∃ rule, Acceptable obs allowed rule ∧ (∀ w, required w → rule (obs w))) ↔
    ∀ w v, required w → obs v=obs w → allowed v := by
  constructor
  · rintro ⟨r,s,z⟩ w v k same
    exact (maximal ..).mp s _ (z w k) v same
  intro h
  exact ⟨Certain obs allowed,fun w ok => ok w rfl,fun w r v => h w v r⟩

theorem blindStop {obs : W → O} {allowed required : W → Prop}
    {normal halted : W} (same : obs halted=obs normal)
    (use : required normal) (denied : ¬allowed halted) :
    ¬∃ rule, Acceptable obs allowed rule ∧ ∀ w, required w → rule (obs w) := by
  intro h;exact denied ((mandatory ..).mp h normal halted use same)

-- A toy view with one hidden stop bit. Every legitimate request is
-- indistinguishable from a revoked one. Even a seed may be fixed for
-- an all-seeds safety requirement.
theorem noBlindService {S : Type} (rule : S → Bool → Bool)
    (safe : ∀ seed pending withdrawn, rule seed pending=true → withdrawn=false) :
    ∀ seed pending, rule seed pending=false := by
  intro s p;apply Bool.eq_false_iff.mpr
  intro k;have := safe s p true k;contradiction

-- Availability of a trusted veto at the committing endpoint changes the result.
theorem vetoWorks :
    ∃ rule : Bool × Bool → Bool, ∀ request withdrawn : Bool,
      rule (request,withdrawn)=true ↔ request=true ∧ withdrawn=false := by
  exact ⟨fun v => v.1 && !v.2,by simp⟩

-- A complete physical egress inventory must include previously queued work.
-- Separate the desired real stop boundary from the controller's delayed one.
def TimeSafe (req bound : Nat) (out : Nat → Prop) :=
  ∀ t, req+bound≤t → ¬out t

theorem delay {req sense cut delivery : Nat} {atGate atLoad : Nat → Prop}
    (k : TimeSafe (req+sense) cut atGate)
    (origin : ∀ t, atLoad t → ∃ s, atGate s ∧ t≤s+delivery) :
    TimeSafe req (sense+cut+delivery) atLoad := by
  intro t d h
  obtain ⟨s,v,lag⟩ := origin t h
  exact k s (by omega) v

theorem delaySharp (req sense cut delivery : Nat) (h : 0<req+sense+cut) :
    ∃ atGate atLoad : Nat → Prop,
      TimeSafe (req+sense) cut atGate ∧
      (∀ t, atLoad t → ∃ s, atGate s ∧ t≤s+delivery) ∧
      ∀ n, n<sense+cut+delivery → ¬TimeSafe req n atLoad := by
  let last := req+sense+cut-1
  refine ⟨fun t => t=last,fun t => t=last+delivery,?_,?_,?_⟩
  · intro t l e;unfold last at e;omega
  · intro t e;exact ⟨last,rfl,by omega⟩
  intro n lt good
  apply good (last+delivery) _ rfl
  unfold last;omega

-- If each of the two interlocks needs respectively a and b advances and
-- there are at most q unproductive ticks before D, no post-D pulse can
-- be attributed to this path beyond the additional measured latency.
theorem fromRig (u : Nat → ShiftRig.Input) (a b d q entry lag : Nat)
    (ha : a≤3) (hb : b≤3) (fit : a+b+q≤d+1)
    (clock : d≤ShiftRig.slots u d+q) (load : Nat → Prop)
    (parent : ∀ t, load t → ∃ j, ShiftRig.flow ShiftRig.strong u a b j=true ∧
      t≤entry+(j+1)+lag) :
    TimeSafe entry (d+lag) load := by
  intro t late effect
  obtain ⟨j,openAt,bound⟩ := parent t effect
  have k := ShiftRig.allBlackouts u a b d q ha hb fit clock j (by omega)
  exact Bool.noConfusion (openAt.symm.trans k)

-- Why a slot-only simulator cannot infer the absence of sub-slot effects.
-- A predicate on ALL instants is pulled back from a quiet record when
-- every relevant violation necessarily leaves an observable pulse.
theorem monitor {T : Type} (c : Aperture.Timeline T) (s : Nat → T) (h : T → T)
    (wide : Aperture.sees c s h) (bad mark : T → Prop)
    (pulse : ∀ t, bad t → ∃ a, c.le (s 0) a ∧
      ∀ x, Aperture.earlier c a x → Aperture.earlier c x (h a) → mark x)
    (quiet : ∀ n, ¬mark (s n)) : ∀ t, ¬bad t := by
  intro t e
  obtain ⟨a,start,p⟩ := pulse t e
  obtain ⟨j,x,y⟩ := wide a start
  exact quiet j (p _ x y)
end Finality
