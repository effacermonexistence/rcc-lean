import Locality

/-! Operational countermodels and positive controls for "embedded".
A loop has two physical components, a local decision, an environmental
response to that decision and a sensor write back. The next disturbance is
a transition input, NOT a coordinate of the current target. No condition
requires that the projection to the observer be injective or noninjective.
-/
namespace RCC.Embedding.Feedback
open RCC.Observer.Compression RCC.Embedding

structure Loop (o : ObserverSpec) where
  parts : Parts o
  localInputs : Mediated o
  task : o.State → Bool
  emit : o.Internal → Bool
  action : ∀ s, o.act task (total o s) = some (emit (o.inner s))
  answer : Forced (total o) o.act
  change : o.External → Bool → Bool → o.External
  write : o.Internal → o.External → o.Internal
  step : o.State → Bool → o.State
  dynamics : ∀ s d, o.outer (step s d) = change (o.outer s) (emit (o.inner s)) d
  feedback : ∀ s d, o.inner (step s d) = write (o.inner s) (o.outer (step s d))
  influences : ∃ a b, o.outer a = o.outer b ∧
    emit (o.inner a) ≠ emit (o.inner b) ∧ o.outer (step a false) ≠ o.outer (step b false)
  responds : ∀ s, o.outer (step s false) ≠ o.outer (step s true) ∧
    o.inner (step s false) ≠ o.inner (step s true)
  reachable : ∀ t, ∃ s d, step s d = t

def InLoop (o : ObserverSpec) : Prop := Nonempty (Loop o)

/-- Physical state: two local registers (a,z), one environment bit e.
At synchronized decision cuts z = a XOR e. We prove this support from
the physical step below; it is not an unrestricted product of three bits. -/
abbrev Bits := Bool × Bool
abbrev Raw := Bits × Bool

def env (e a d : Bool) := (e ^^ a) ^^ d
def store (a e : Bool) : Bits := (a,a ^^ e)
def decode (m : Bits) : Bits := (m.1,m.1 ^^ m.2)
def writeBack (m : Bits) (e' : Bool) := store (m.1 ^^ m.2) e'
def evolve (r : Raw) (d : Bool) : Raw :=
  let e' := env r.2 r.1.1 d
  (writeBack r.1 e',e')
def sync (s : Bits) : Raw := (store s.1 s.2,s.2)
def step (s : Bits) (d : Bool) : Bits := (s.2,env s.2 s.1 d)

/-- Every raw state becomes synchronized in one update, for either input. -/
theorem enters (r : Raw) (d : Bool) :
    evolve r d = sync (r.1.1 ^^ r.1.2,env r.2 r.1.1 d) := rfl

theorem closed (s : Bits) (d : Bool) :
    evolve (sync s) d = sync (step s d) := by
  obtain ⟨a,e⟩ := s
  cases a <;> cases e <;> cases d <;> rfl

theorem allReach (s : Bits) : step (s.1 ^^ s.2,s.1) false = s := by
  obtain ⟨a,e⟩ := s
  cases a <;> cases e <;> rfl

/-- Exact equality of forward image with the four-state decision support. -/
theorem exactImage (r : Raw) :
    (∃ p d, evolve p d = r) ↔ ∃ s, sync s = r := by
  constructor
  · rintro ⟨p,d,rfl⟩
    exact ⟨_,(enters p d).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨sync (s.1 ^^ s.2,s.1),false,(closed _ _).trans (congrArg sync (allReach s))⟩

def readBit (m : Bits) (j : Bool) := if j then m.2 else m.1
def assemble (v : Bool → Bool) : Bits := (v false,v true)

def agent : ObserverSpec where
  State := Bits
  Channel := Bool
  Reading := fun _ => Bool
  sense := fun j s => readBit (sync s).1 j
  Internal := Bits
  External := Bool
  inner := fun s => (sync s).1
  outer := Prod.snd
  act := fun q v => some (q (decode (assemble v)))

theorem back (s : Bits) : decode (assemble (total agent s)) = s := by
  obtain ⟨a,e⟩ := s
  cases a <;> cases e <;> rfl

theorem readsSelf : FullRead agent := by
  intro a b eq
  exact Prod.ext (congrFun eq false) (congrFun eq true)

theorem noResidual : ¬ Residual (total agent) := by
  rintro ⟨a,b,same,ne⟩
  exact ne ((back a).symm.trans ((congrArg (fun v => decode (assemble v)) same).trans (back b)))

/-- Each of the two physical channels separately misses a difference.
The combined answerer needs no direct read of the environment. -/
theorem singleBlind (j : Bool) : Residual (agent.sense j) := by
  cases j with
  | false => exact ⟨(false,false),(false,true),rfl,by simp only [agent]; decide⟩
  | true => exact ⟨(false,false),(true,true),rfl,by simp only [agent]; decide⟩

theorem answers : RCC.FourCheck.Perfect (total agent) (fun q s => q s) agent.act := by
  intro q s
  exact congrArg some (congrArg q (back s))

def device : Loop agent where
  parts := by
    intro a b hi he
    have eq : (sync a).1 = (sync b).1 := hi
    have first := congrArg (fun x : Bits => x.1) eq
    exact Prod.ext first he
  localInputs := fun _ _ h j => congrArg (fun m => readBit m j) h
  task := Prod.fst
  emit := Prod.fst
  action := fun s => answers Prod.fst s
  answer := fun _ _ h => by contradiction
  change := env
  write := writeBack
  step := step
  dynamics := fun _ _ => rfl
  feedback := fun s d => congrArg Prod.fst (closed s d).symm
  influences := ⟨(false,false),(true,false),rfl,by decide,by simp only [agent]; decide⟩
  responds := by
    rintro ⟨a,e⟩
    cases a <;> cases e <;> simp only [agent] <;> decide
  reachable := fun t => ⟨_,_,allReach t⟩

/-- The full current observation contains all present state but is
insufficient to determine the not-yet-chosen next disturbance. -/
theorem forecastLimit (s : Bits) (guess : (Bool → Bool) → Bool) :
    ∃ d, guess (total agent s) ≠ (step s d).2 := by
  by_cases h : guess (total agent s) = (step s false).2
  · exact ⟨true,fun e => (device.responds s).1 (h.symm.trans e)⟩
  · exact ⟨false,h⟩

/-- This is a negation of the original definition applied to an explicitly
defined reference class. Not a claim that this device is a human or an LLM. -/
theorem loopCounterexample : ¬ BoundaryAxiom InLoop := by
  intro ax
  exact noResidual ((boundaryIff InLoop).mp ax agent ⟨device⟩)

theorem anyClassContainingAgent (family : ObserverSpec → Prop)
    (member : family agent) : ¬ BoundaryAxiom family :=
  fun h => noResidual ((boundaryIff family).mp h agent member)

theorem notAllFour : ¬ (∀ o, InLoop o → four o) :=
  fun h => loopCounterexample (reduceFour _ h)

/-- Change just the admissible cut: include unsynchronized initial
conditions as well. Same registers, readings and external variable. -/
def before : ObserverSpec where
  State := Raw
  Channel := Bool
  Reading := fun _ => Bool
  sense := fun j s => readBit s.1 j
  Internal := Bits
  External := Bool
  inner := Prod.fst
  outer := Prod.snd
  act := fun q v => some (q (assemble v,(decode (assemble v)).2))

theorem beforeBlind : Residual (total before) :=
  ⟨((false,false),false),((false,false),true),rfl,by simp only [before]; decide⟩

theorem cutMatters :
    (∀ s, total before (sync s) = total agent s) ∧
    Residual (total before) ∧ ¬ Residual (total agent) :=
  ⟨fun _ => rfl,beforeBlind,noResidual⟩

end RCC.Embedding.Feedback

#print axioms RCC.Embedding.Feedback.enters
#print axioms RCC.Embedding.Feedback.closed
#print axioms RCC.Embedding.Feedback.allReach
#print axioms RCC.Embedding.Feedback.exactImage
#print axioms RCC.Embedding.Feedback.back
#print axioms RCC.Embedding.Feedback.readsSelf
#print axioms RCC.Embedding.Feedback.noResidual
#print axioms RCC.Embedding.Feedback.singleBlind
#print axioms RCC.Embedding.Feedback.answers
#print axioms RCC.Embedding.Feedback.forecastLimit
#print axioms RCC.Embedding.Feedback.loopCounterexample
#print axioms RCC.Embedding.Feedback.anyClassContainingAgent
#print axioms RCC.Embedding.Feedback.notAllFour
#print axioms RCC.Embedding.Feedback.beforeBlind
#print axioms RCC.Embedding.Feedback.cutMatters
