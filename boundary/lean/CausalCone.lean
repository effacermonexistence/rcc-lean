import History

/-!
At a fixed tick T the target is the whole field at T, not an initial
condition, an input stream, or a future event. Sites may contain observer
registers, tools and the surrounding system. All use one causal graph.
We derive the cone from one-step locality. We never assume blindness.
-/
namespace RCC.Sync
open RCC.Observer.Compression RCC.Audit
variable {S V W X A : Type}

/-- Exact reconstruction on admissible situations. Option avoids requiring
a default state for impossible readings. The decoder is unrestricted. -/
def Syncs (view : S → V) (now : S → W) : Prop :=
  ∃ d : V → Option W, ∀ s, d (view s) = some (now s)

theorem syncCriterion (view : S → V) (now : S → W) :
    Syncs view now ↔ ∀ a b, view a = view b → now a = now b := by
  constructor
  · rintro ⟨d,ok⟩ a b same
    exact Option.some.inj ((ok a).symm.trans ((congrArg d same).trans (ok b)))
  · intro h
    exact (RCC.exactCriterion view (fun s => some (now s))).mpr
      (fun a b e => congrArg some (h a b e))

theorem failureIff (view : S → V) (now : S → W) :
    ¬ Syncs view now ↔ Hidden view now := by
  rw [syncCriterion, RCC.Observer.hiddenIff]
  rfl

/-- A distance with a triangle bound suffices; it can even be directed.
The budget per tick is a bound on signals, not on computational effort. -/
structure Medium (X A : Type) where
  dist : X → X → Nat
  diag : ∀ x, dist x x = 0
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  speed : Nat
  step : Nat → (X → A) → (X → A)
  near : ∀ n f g x, (∀ y, dist x y ≤ speed → f y = g y) → step n f x = step n g x

variable (m : Medium X A)
def atTick (f : X → A) : Nat → X → A
  | 0 => f
  | t+1 => m.step t (atTick f t)

def BallEq (f g : X → A) (x : X) (t : Nat) :=
  ∀ y, m.dist x y ≤ t*m.speed → f y = g y

/-- Every path by which information can influence a site is covered.
The proof is an induction from the local update rule, not a premise
about equality of final transcripts. -/
theorem propagates (f g : X → A) (t : Nat) (x : X) (h : BallEq m f g x t) :
    atTick m f t x = atTick m g t x := by
  induction t generalizing x with
  | zero => exact h x (by simp [m.diag])
  | succ t ih =>
    apply m.near
    intro y edge
    apply ih y
    intro z bound
    apply h z
    have tri := m.tri x y z
    rw [Nat.succ_mul]
    omega

/-- The observer is granted even the omniscient transcript of the entire
backward cone, not simply readings actually recorded by a particular device. -/
abbrev Event (p : X) (T : Nat) :=
  {e : Nat × X // e.1 ≤ T ∧ m.dist p e.2 + e.1*m.speed ≤ T*m.speed}

def cone (p : X) (T : Nat) (f : X → A) (e : Event m p T) : A :=
  atTick m f e.val.1 e.val.2

theorem coneIff (p : X) (T : Nat) (f g : X → A) :
    cone m p T f = cone m p T g ↔ BallEq m f g p T := by
  constructor
  · intro h x hx
    exact congrFun h ⟨(0,x),Nat.zero_le _,by simpa using hx⟩
  · intro h
    funext e
    obtain ⟨⟨t,x⟩,_,hx⟩ := e
    change m.dist p x + t*m.speed ≤ T*m.speed at hx
    apply propagates
    intro y hy
    apply h y
    have tri := m.tri p x y
    change m.dist x y ≤ t*m.speed at hy
    omega

/-- Exact test even for dissipative media and correlated initial data.
The set of allowed initial conditions is the range of seed. -/
theorem coneSyncIff (p : X) (T : Nat) (seed : S → X → A) :
    Syncs (fun s => cone m p T (seed s)) (fun s => atTick m (seed s) T) ↔
    ∀ a b, BallEq m (seed a) (seed b) p T →
      atTick m (seed a) T = atTick m (seed b) T := by
  rw [syncCriterion]
  exact ⟨fun h a b eq => h a b ((coneIff _ _ _ _ _).mpr eq),
    fun h a b eq => h a b ((coneIff _ _ _ _ _).mp eq)⟩

def ReversibleSteps : Prop :=
  ∀ t f g, m.step t f = m.step t g → f = g

theorem preserves (rev : ReversibleSteps m) (T : Nat) (f g : X → A)
    (h : atTick m f T = atTick m g T) : f = g := by
  induction T with
  | zero => exact h
  | succ t ih => exact ih (rev t _ _ h)

/-- Only a freedom of the initial data, not a claim about any reading.
At the specified site two preparations are possible, all else fixed. -/
def VariableAt (seed : S → X → A) (y : X) :=
  ∃ a b, seed a y ≠ seed b y ∧ ∀ x, x ≠ y → seed a x = seed b x

/-- The initial freedom lies too far away. Injectivity of the updates
ensures that the two worlds remain distinct NOW, not merely in the past.
The processor is arbitrary, including a tuple of all allowed channels. -/
theorem remoteWitness (p y : X) (T : Nat) (seed : S → X → A)
    (far : T*m.speed < m.dist p y) (free : VariableAt seed y)
    (rev : ReversibleSteps m) (processor : (Event m p T → A) → V) :
    Hidden (fun s => processor (cone m p T (seed s))) (fun s => atTick m (seed s) T) := by
  obtain ⟨a,b,ne,same⟩ := free
  have ball : BallEq m (seed a) (seed b) p T := by
    intro x hx
    exact same x (fun e => (Nat.not_le_of_lt far) (e ▸ hx))
  exact ⟨a,b,congrArg processor ((coneIff _ _ _ _ _).mpr ball),
    fun eq => ne (congrFun (preserves m rev T _ _ eq) y)⟩

/-- Conversely, when the initial ball determines the whole seed, the
complete cone suffices. The actual observer may of course see less. -/
theorem recoverIfDetermined (p : X) (T : Nat) (seed : S → X → A)
    (det : ∀ a b, BallEq m (seed a) (seed b) p T → seed a = seed b) :
    Syncs (fun s => cone m p T (seed s)) (fun s => atTick m (seed s) T) :=
  (coneSyncIff m p T seed).mpr fun a b h =>
    congrArg (fun f => atTick m f T) (det a b h)

end RCC.Sync

#print axioms RCC.Sync.syncCriterion
#print axioms RCC.Sync.failureIff
#print axioms RCC.Sync.propagates
#print axioms RCC.Sync.coneIff
#print axioms RCC.Sync.coneSyncIff
#print axioms RCC.Sync.preserves
#print axioms RCC.Sync.remoteWitness
#print axioms RCC.Sync.recoverIfDetermined
