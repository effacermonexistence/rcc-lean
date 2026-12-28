import LineWorld

/-!
Continuous-time-compatible signal argument using characteristic coordinates.
Lean checks the propagation/observation algebra, not a PDE, the existence
of a physical source, or a cosmological model. In the half-line interpretation
v=t+x labels incoming waves and u=t-x outgoing waves. Cut at t=x=0.
No beginning of time, finite bit budget, or future query is assumed.
-/
namespace RCC.Sync.Wave
open RCC.Sync RCC.Audit
variable {L A S M V : Type}

/-- P is the past half of the characteristic axis including the decision.
A register, feedback law or observation may be an arbitrary function of
that whole past. No requirement of a finite record. -/
def Past (P : L → Prop) (g : L → A) (x : {u // P u}) := g x.val

/-- A block non-anticipation requirement at the cut. The device may
respond to the incident signal. No assumption of a passive observer. -/
def Causal (P : L → Prop) (reply : (L → A) → L → A) : Prop :=
  ∀ g h, Past P g = Past P h → Past P (reply g) = Past P (reply h)

/-- Upper envelope of all information in the past wedge. Giving the full
incoming and outgoing histories is at least as informative as their sum. -/
def history (P : L → Prop) (reply : (L → A) → L → A) (g : L → A) :=
  (Past P g,Past P (reply g))

/-- Current state on the spatial half-line x >= 0, plus the actual
observer register. flip x = -x and space x = (x >= 0) in this reading. -/
def present (P space : L → Prop) (flip : L → L) (reply : (L → A) → L → A)
    (memory : (({u // P u} → A) × ({u // P u} → A)) → M) (g : L → A) :=
  (memory (history P reply g),
    fun x : {z // space z} => (g x.val,reply g (flip x.val)))

/-- Two profiles need not agree everywhere; matching on the past wedge
is enough for all past feedback and every local register to agree. -/
theorem historiesAgree (P : L → Prop) (reply : (L → A) → L → A)
    (causal : Causal P reply) (g h : L → A) (same : ∀ t, P t → g t = h t) :
    history P reply g = history P reply h := by
  have hp : Past P g = Past P h := funext fun t => same _ t.property
  exact Prod.ext hp (causal g h hp)

/-- A pulse NOW at a spatial point outside the causal past, not a question
about a future event. Both profiles and the same feedback law are used.
Even the data of the entire past cone fail. -/
theorem incomingPair (P space : L → Prop) (flip : L → L)
    (reply : (L → A) → L → A) (causal : Causal P reply)
    (memory : (({u // P u} → A) × ({u // P u} → A)) → M)
    (readout : (({u // P u} → A) × ({u // P u} → A)) → V)
    (profiles : S → L → A) (a b : S)
    (same : ∀ t, P t → profiles a t = profiles b t)
    (r : L) (point : space r) (delta : profiles a r ≠ profiles b r) :
    Hidden (fun s => readout (history P reply (profiles s)))
           (fun s => present P space flip reply memory (profiles s)) := by
  refine ⟨a,b,congrArg readout (historiesAgree P reply causal _ _ same),?_⟩
  intro eq
  have loc := congrFun (congrArg Prod.snd eq) ⟨r,point⟩
  exact delta (congrArg Prod.fst loc)

/-- A family defined from any quiet amplitude and any pulse shape with a
positive-side sample. Includes the integer example below. -/
def profile (P : L → Prop) [DecidablePred P] (quiet : A) (shape : L → A)
    (b : Bool) (x : L) := if P x then quiet else if b then shape x else quiet

theorem pulseObstruction (P space : L → Prop) [DecidablePred P] (flip : L → L)
    (reply : (L → A) → L → A) (causal : Causal P reply)
    (memory : (({u // P u} → A) × ({u // P u} → A)) → M)
    (readout : (({u // P u} → A) × ({u // P u} → A)) → V)
    (quiet : A) (shape : L → A) (r : L)
    (outside : ¬ P r) (point : space r) (different : quiet ≠ shape r) :
    ¬ Syncs (fun b => readout (history P reply (profile P quiet shape b)))
      (fun b => present P space flip reply memory (profile P quiet shape b)) := by
  apply (failureIff _ _).mpr
  apply incomingPair P space flip reply causal memory readout
    (profile P quiet shape) false true _ r point
  · simp [profile,outside,different]
  · intro t ht
    simp [profile,ht]

/-- Concrete integer-time realization. The outgoing wave echoes the incoming
one. The observer retains the entire two-way signal history. -/
def pastZero (t : Int) : Prop := t ≤ 0
def halfLine (x : Int) : Prop := 0 ≤ x

def bitWave (b : Bool) (t : Int) : Bool := if t ≤ 0 then false else b

theorem echoExample :
    ¬ Syncs (fun b => history pastZero id (bitWave b))
      (fun b => present pastZero halfLine (fun x => -x) id id (bitWave b)) := by
  apply (failureIff _ _).mpr
  exact incomingPair pastZero halfLine _ id (fun _ _ h => h) id id bitWave
    false true (fun t ht => by simp [bitWave,show t ≤ 0 from ht])
    1 (by unfold halfLine; decide) (by decide)

/-- Control: a restriction on the spatial profiles may make the past
uniquely determine the entire present, with identical propagation. -/
theorem constantRescue :
    Syncs (fun b : Bool => history pastZero id (fun _ => b))
      (fun b => present pastZero halfLine (fun x => -x) id id (fun _ => b)) := by
  apply (syncCriterion _ _).mpr
  intro b c eq
  have same : b = c := congrFun (congrArg Prod.fst eq) ⟨0,Int.le_refl _⟩
  rw [same]

end RCC.Sync.Wave

#print axioms RCC.Sync.Wave.historiesAgree
#print axioms RCC.Sync.Wave.incomingPair
#print axioms RCC.Sync.Wave.pulseObstruction
#print axioms RCC.Sync.Wave.echoExample
#print axioms RCC.Sync.Wave.constantRescue
