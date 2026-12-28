import CausalCone

/-!
The observer at p is a site in the very field to be decoded. PhysicalCut
tests the *existing* RCC BoundaryAxiom. No A1-A4, indistinguishable pair
of transcripts or impossibility assumption is a field of the structure.
-/
namespace RCC.Sync.Physical
open RCC.Sync RCC.Observer.Compression
variable {S V X A : Type}

theorem allFieldsVariable (a b : A) (different : a ≠ b) (y : X) :
    VariableAt (id : (X → A) → X → A) y := by
  classical
  exact ⟨fun _ => a,fun x => if x = y then b else a,by simp [different],
    fun x ne => by simp [ne]⟩

/-- Exact radius for the upper envelope of accessible evidence, for
full-product input and stepwise injective dynamics. Not a sufficiency
claim for a particular actual device with less information. -/
theorem exactRadius (m : Medium X A) (p : X) (T : Nat)
    (rev : ReversibleSteps m) (a b : A) (ne : a ≠ b) :
    Syncs (cone m p T) (fun f => atTick m f T) ↔
      ∀ y, m.dist p y ≤ T*m.speed := by
  constructor
  · intro yes y
    apply Nat.le_of_not_lt
    intro far
    have h := remoteWitness m p y T id far (allFieldsVariable a b ne y) rev id
    exact (failureIff _ _).mpr h yes
  · intro cover
    exact recoverIfDetermined m p T id (fun _ _ eq => funext fun y => eq y (cover y))

structure Cut (o : ObserverSpec) where
  Site : Type
  Cell : Type
  medium : Medium Site Cell
  here : Site
  there : Site
  T : Nat
  init : o.State → Site → Cell
  selfPart : Cell → o.Internal
  environment : (Site → Cell) → o.External
  innerNow : ∀ s, o.inner s = selfPart (atTick medium (init s) T here)
  outerNow : ∀ s, o.outer s = environment (atTick medium (init s) T)
  faithful : RCC.Embedding.Parts o
  extract : (Event medium here T → Cell) → (∀ j, o.Reading j)
  observer : ∀ s, total o s = extract (cone medium here T (init s))
  distance : T*medium.speed < medium.dist here there
  freelyPrepared : VariableAt init there
  injectiveSteps : ReversibleSteps medium

def InScope (o : ObserverSpec) : Prop := Nonempty (Cut o)

/-- Bring the collision all the way to the actual tuple of channels. -/
theorem currentCollision (o : ObserverSpec) (c : Cut o) :
    RCC.Audit.Hidden (total o) (fun s => atTick c.medium (c.init s) c.T) := by
  obtain ⟨a,b,eq,ne⟩ := remoteWitness c.medium c.here c.there c.T c.init
    c.distance c.freelyPrepared c.injectiveSteps c.extract
  exact ⟨a,b,(c.observer a).trans (eq.trans (c.observer b).symm),ne⟩

/-- No change of target from current field to initial condition: labels
are faithful indices of the reachable present, not of old histories. -/
theorem stateLabels (o : ObserverSpec) (c : Cut o) (s t : o.State) :
    atTick c.medium (c.init s) c.T = atTick c.medium (c.init t) c.T ↔ s = t := by
  constructor
  · intro h
    apply c.faithful
    · rw [c.innerNow,c.innerNow,h]
    · rw [c.outerNow,c.outerNow,h]
  · rintro rfl
    rfl

/-- Not just any past distinction: the observer location has exactly
the same current contents and an external distinction still remains. -/
theorem sameSelfDifferentOutside (o : ObserverSpec) (c : Cut o) :
    ∃ s t, o.inner s = o.inner t ∧ o.outer s ≠ o.outer t ∧ total o s = total o t := by
  obtain ⟨s,t,eq,ne⟩ := remoteWitness c.medium c.here c.there c.T c.init
    c.distance c.freelyPrepared c.injectiveSteps id
  have atHere : atTick c.medium (c.init s) c.T c.here =
      atTick c.medium (c.init t) c.T c.here :=
    congrFun eq ⟨(c.T,c.here),Nat.le_refl _,by simp [c.medium.diag]⟩
  have hi : o.inner s = o.inner t :=
    (c.innerNow s).trans ((congrArg c.selfPart atHere).trans (c.innerNow t).symm)
  refine ⟨s,t,hi,?_,(c.observer s).trans ((congrArg c.extract eq).trans (c.observer t).symm)⟩
  exact fun he => ne ((stateLabels o c s t).mpr (c.faithful s t hi he))

theorem derivedBoundary : BoundaryAxiom InScope := by
  intro o witness
  obtain ⟨c⟩ := witness
  obtain ⟨s,t,_,d,e⟩ := sameSelfDifferentOutside o c
  exact ⟨s,t,fun h => d (congrArg o.outer h),fun j => congrFun e j⟩

theorem noUniversal : ∀ o, InScope o → ¬ GloballyExact (total o) :=
  (singleAxiomIff _).mp derivedBoundary

/-- Quantitative robustness. N preparations with the same initial data
inside the radius. Even if k possible side labels bypass the entire cone,
the pair (cone,side) can decode all current fields only when n <= k.
The side channel can be any function, including perfect advance information. -/
theorem sideBound (m : Medium X A) (p : X) (T n k : Nat)
    (seed : Fin n → X → A) (different : ∀ i j, seed i = seed j → i = j)
    (cluster : ∀ i j, BallEq m (seed i) (seed j) p T)
    (rev : ReversibleSteps m) (side : Fin n → Fin k)
    (ok : Syncs (fun i => (cone m p T (seed i),side i))
                (fun i => atTick m (seed i) T)) : n ≤ k := by
  apply RCC.Battery.injectionSize k n side
  intro i j eq
  have e : cone m p T (seed i) = cone m p T (seed j) :=
    (coneIff _ _ _ _ _).mpr (cluster i j)
  exact different i j (preserves m rev T _ _
    ((syncCriterion _ _).mp ok i j (Prod.ext e eq)))

/-- Tight on the stated class when the extra label can be freely designed.
The converse constructs a label, not a physical channel to transmit it. -/
theorem sideThreshold (m : Medium X A) (p : X) (T n k : Nat)
    (seed : Fin n → X → A) (different : ∀ i j, seed i = seed j → i = j)
    (cluster : ∀ i j, BallEq m (seed i) (seed j) p T)
    (rev : ReversibleSteps m) :
    (∃ side : Fin n → Fin k,
      Syncs (fun i => (cone m p T (seed i),side i))
            (fun i => atTick m (seed i) T)) ↔ n ≤ k := by
  constructor
  · rintro ⟨side,ok⟩
    exact sideBound m p T n k seed different cluster rev side ok
  · intro enough
    let code : Fin n → Fin k := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt enough⟩
    refine ⟨code,(syncCriterion _ _).mpr ?_⟩
    intro i j eq
    have e : code i = code j := congrArg Prod.snd eq
    have values := congrArg Fin.val e
    have indices : i = j := Fin.ext values
    rw [indices]

end RCC.Sync.Physical

#print axioms RCC.Sync.Physical.allFieldsVariable
#print axioms RCC.Sync.Physical.exactRadius
#print axioms RCC.Sync.Physical.currentCollision
#print axioms RCC.Sync.Physical.stateLabels
#print axioms RCC.Sync.Physical.sameSelfDifferentOutside
#print axioms RCC.Sync.Physical.derivedBoundary
#print axioms RCC.Sync.Physical.noUniversal
#print axioms RCC.Sync.Physical.sideBound
#print axioms RCC.Sync.Physical.sideThreshold
