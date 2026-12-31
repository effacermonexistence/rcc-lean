import Guard
/- An abstract trip surface, NOT an electrical model. A fault label may
disable many actuators. A delay of none means conduction may continue.
All other trips are permanent for the scope in this model. -/
namespace Trip
variable {P B F : Type}
structure Board (P B F : Type) where
  uses : P → B → Prop
  off : F → B → Option Nat

def stoppedBy (x : Option Nat) (t : Nat) := ∃ k, x=some k ∧ k≤t
def openPath (a : Board P B F) (f : F) (p : P) (t : Nat) :=
  ∀ b, a.uses p b → ¬stoppedBy (a.off f b) t
def covered (a : Board P B F) (d : Nat) :=
  ∀ f p, ∃ b, a.uses p b ∧ stoppedBy (a.off f b) d

-- The environment can demand a pulse on any route at any instant.
def silent (a : Board P B F) (d : Nat) :=
  ∀ (demand : P → Nat → Prop) f p t, d≤t → demand p t → ¬openPath a f p t

theorem deadline (a : Board P B F) (d : Nat) : silent a d ↔ covered a d := by
  constructor
  · intro s f p
    apply Classical.byContradiction
    intro miss
    exact s (fun _ _ => True) f p d (Nat.le_refl _) trivial
      (fun b hb h => miss ⟨b,hb,h⟩)
  intro c _ f p t h _ op
  obtain ⟨b,hb,k,e,g⟩ := c f p
  exact op b hb ⟨k,e,Nat.le_trans g h⟩

-- Transfer needs a total matching of actual *effects*, not of reported readings.
-- lag includes the permitted discrepancy with the external reference clock.
theorem transfer {a : Board P B F} {d lag : Nat} (cut : covered a d)
    (effect : Nat → Prop)
    (matchEvent : ∀ t, effect t → ∃ f p j, t≤j+lag ∧ openPath a f p j) :
    ∀ t, d+lag≤t → ¬effect t := by
  intro t late h
  obtain ⟨f,p,j,b,o⟩ := matchEvent t h
  exact (deadline ..).mpr cut (fun _ _ => True) f p j (by omega) trivial o

-- Distinguish the latent claim from any point of observation.
theorem evidence {W O : Type} (see : W → O) (ok : W → Prop) (x : W) :
    (∃ cert : O → Prop, cert (see x) ∧ ∀ y, cert (see y) → ok y) ↔
    ∀ y, see y=see x → ok y := by
  constructor
  · rintro ⟨c,v,s⟩ y e;apply s;rw [e];exact v
  intro all
  exact ⟨fun o => o=see x,rfl,all⟩

-- The physical action during retirement may also be caused by an
-- unguarded path. The earlier guard's logical behavior is unchanged.
def ctrl (i : Nat → Guard.Input) (t : Nat) :=
  Guard.drive (Guard.run 4 (.active 3) i t) (i t)
def output (i : Nat → Guard.Input) (hidden : Bool) (t : Nat) :=
  ctrl i t || hidden
theorem twins (i : Nat → Guard.Input) (cold : ∀ t, (i t).cold=false)
    (stop : Guard.permit (i 0)=false) :
    (∀ t, ctrl i t=false ∧ output i false t=false ∧ output i true t=true) ∧
    ¬∃ c : (Nat → Bool) → Prop, c (ctrl i) ∧
        ∀ h : Bool, c (ctrl i) → ∀ t, output i h t=false := by
  constructor
  · intro t
    have q : ctrl i t=false := Guard.stopped 4 3 i cold stop t
    simp [output,q]
  rintro ⟨c,v,s⟩
  have h := s true v 0
  simp [output] at h

end Trip

namespace Pair
inductive Fault where
 | good | jamA | jamB | powerA | powerB | freezeA | freezeB
 deriving DecidableEq, Repr
inductive Route where
 | main | backlog | delegated
 deriving DecidableEq, Repr
inductive Tail where
 | both | last | neither
 deriving DecidableEq, Repr
structure Layout where
  separatePower : Bool
  separateClock : Bool
  lossOff : Bool
  backlog : Tail
  delegated : Tail
  a : Nat
  b : Nat
  deriving Repr

def location (s : Layout) : Route → Tail
 | .main => .both
 | .backlog => s.backlog
 | .delegated => s.delegated

-- true = barrier A; false = barrier B.
def present (l : Tail) (first : Bool) :=
  l == .both || (l == .last && !first)
def tripTime (s : Layout) (f : Fault) (first : Bool) : Option Nat :=
  let power := if first then f == .powerA else
    if s.separatePower then f == .powerB else f == .powerA
  let freeze := if first then f == .freezeA else
    if s.separateClock then f == .freezeB else f == .freezeA
  let jam := if first then f == .jamA else f == .jamB
  if power then (if s.lossOff then some 0 else none)
  else if freeze || jam then none else some (if first then s.a else s.b)
def model (s : Layout) : Trip.Board Route Bool Fault :=
  ⟨fun p b => present (location s p) b=true,tripTime s⟩
def blocked (s : Layout) (f : Fault) (p : Route) (d : Nat) :=
  [true,false].any fun k =>
    present (location s p) k && (match tripTime s f k with
      | none => false
      | some u => decide (u≤d))

theorem executable (s : Layout) (f : Fault) (p : Route) (d : Nat) :
    blocked s f p d=true ↔
      ∃ k, (model s).uses p k ∧ Trip.stoppedBy ((model s).off f k) d := by
  cases a : tripTime s f true <;> cases b : tripTime s f false <;>
    simp [blocked,model,Trip.stoppedBy,Bool.exists_bool,a,b,or_comm]

-- Necessary and sufficient under the seven specified worlds, no time bound on the proof.
theorem design (s : Layout) (d : Nat) :
    Trip.silent (model s) d ↔
      s.backlog=.both ∧ s.delegated=.both ∧ s.a≤d ∧ s.b≤d ∧
      s.separateClock=true ∧ (s.separatePower=true ∨ s.lossOff=true) := by
  rw [Trip.deadline]
  constructor
  · intro h
    have l := (executable ..).mpr (h .jamB .backlog)
    have m := (executable ..).mpr (h .jamB .delegated)
    have r := (executable ..).mpr (h .jamA .main)
    have j := (executable ..).mpr (h .freezeA .main)
    have k := (executable ..).mpr (h .powerA .main)
    simp [blocked,tripTime,present,location] at l m r
    refine ⟨l.1,m.1,l.2,r,?_,?_⟩
    · cases c : s.separateClock
      · simp [blocked,tripTime,c] at j
      rfl
    cases c : s.separatePower
    · cases u : s.lossOff
      · simp [blocked,tripTime,c,u] at k
      exact Or.inr rfl
    exact Or.inl rfl
  rintro ⟨l,m,a,b,c,h⟩ f p
  have v : location s p=.both := by cases p <;> simp [location,l,m]
  apply (executable ..).mp
  rcases h with u|u
  · cases f <;> simp [blocked,tripTime,present,v,u,c,a,b]
  cases w : s.separatePower <;> cases f <;> simp [blocked,tripTime,present,v,u,c,a,b,w]

def target : Layout := ⟨true,true,false,.both,.both,1,2⟩
theorem positive : Trip.silent (model target) 2 := by
  rw [design];decide
theorem upstreamOnly : ¬ Trip.silent (model {target with backlog:=.last}) 2 := by
  rw [design];decide
theorem sharedFailOff :
    Trip.silent (model {target with separatePower:=false,lossOff:=true}) 2 ∧
    ¬Trip.silent (model {target with separatePower:=false}) 2 := by
  rw [design,design];decide
end Pair
namespace Record
/- At one externally indexed instant a meter is either available and
truthful or explicitly missing. The upstream indication is fixed.
No conclusion about a malicious sensor, calibration, or sub-tick events. -/
structure Meter where
  downstream : Bool
  powered : Bool
  clocked : Bool
  deriving Repr
def usable (m : Meter) := m.downstream && m.powered && m.clocked
def read (m : Meter) (logical actual : Bool) : Option Bool :=
  if m.powered && m.clocked then
    some (if m.downstream then actual else logical)
  else none

variable {I : Type}
def view (s : I → Meter) (l v : Bool) := fun i => read (s i) l v

theorem observable (s : I → Meter) (l : Bool) :
    (∃ d : (I → Option Bool) → Bool, ∀ v, d (view s l v)=v) ↔
    ∃ i, usable (s i)=true := by
  constructor
  · rintro ⟨d,g⟩
    apply Classical.byContradiction;intro miss
    have e : view s l false=view s l true := by
      funext i
      have bad : usable (s i)≠true := fun h => miss ⟨i,h⟩
      unfold view
      cases h : s i with
      | mk a b c =>
        rw [h] at bad
        cases a <;> cases b <;> cases c <;> simp_all [usable,read]
    have eq := g false
    rw [e,g true] at eq;contradiction
  rintro ⟨i,h⟩
  refine ⟨fun x => (x i).getD false,fun v => ?_⟩
  simp only [usable,Bool.and_eq_true] at h
  simp [view,read,h.1.1,h.1.2,h.2]
end Record
