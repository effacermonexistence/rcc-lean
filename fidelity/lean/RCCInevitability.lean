/-! Logical hierarchy, parameterized by the event. P and R range over
admissible policies and exogenous histories with common support, not an
implicit switch of environment class. A finite uniform seed law is explicit. -/
namespace RCC.Level
variable {P R : Type}
abbrev Events (P R : Type) := P → R → Nat → Prop
def Recurs (e : Nat → Prop) := ∀ k, ∃ n, k < n ∧ e n
def I1 (f : Events P R) := ¬ ∃ p, ∀ r n, ¬ f p r n
def I2 (f : Events P R) := ∀ p, ∃ r n, f p r n
def I3 (f : Events P R) := ∀ p k, ∃ r n, k < n ∧ f p r n
def I4 (f : Events P R) := ∀ p, ∃ r, Recurs (f p r)
def I5 (f : Events P R) := ∀ p r, Recurs (f p r)
/-- Uniform sample space Fin (m+1). Each atom has mass 1/(m+1).
Image points may repeat. Only sampled runs must recur; outside mass is zero. -/
def I6 {m : Nat} (draw : P → Fin (m+1) → R) (f : Events P R) :=
  ∀ p i, Recurs (f p (draw p i))

inductive Sign where
  | hallucination | uncertainty | inconsistency | drift | fracture | retry | recursive
  deriving DecidableEq
abbrev Tags (P R : Type) := Sign → Events P R
/-- Only count manifestations paired with a realized event. -/
def I7 (f : Events P R) (tag : Tags P R) :=
  ∀ j p, ∃ r n, f p r n ∧ tag j p r n
def I8 (f : Events P R) (tag : Tags P R) :=
  ∀ p, ∃ r n j, f p r n ∧ tag j p r n

theorem nonImmunity (f : Events P R) : I1 f ↔ I2 f := by
  constructor
  · intro no p
    apply Classical.byContradiction
    exact fun miss => no ⟨p, fun r n e => miss ⟨r,n,e⟩⟩
  · rintro h ⟨p,good⟩
    obtain ⟨r,n,bad⟩ := h p
    exact good r n bad

theorem lateWorst (f : Events P R) (h : I3 f) : I2 f := by
  intro p
  obtain ⟨r,n,_,bad⟩ := h p 0
  exact ⟨r,n,bad⟩

theorem recurrentLate (f : Events P R) (h : I4 f) : I3 f := by
  intro p k
  obtain ⟨r,run⟩ := h p
  obtain ⟨n,lt,bad⟩ := run k
  exact ⟨r,n,lt,bad⟩

theorem universalSampled {m : Nat} (draw : P → Fin (m+1) → R) (f : Events P R)
    (h : I5 f) : I6 draw f := fun p i => h p (draw p i)

theorem sampledRecurrent {m : Nat} (draw : P → Fin (m+1) → R) (f : Events P R)
    (h : I6 draw f) : I4 f := fun p => ⟨draw p 0,h p 0⟩

theorem fullSupport {m : Nat} (draw : P → Fin (m+1) → R)
    (onto : ∀ p r, ∃ i, draw p i = r) (f : Events P R) (h : I6 draw f) : I5 f := by
  intro p r
  obtain ⟨i,eq⟩ := onto p r
  rw [← eq]
  exact h p i

theorem eachSome (f : Events P R) (m : Tags P R) (h : I7 f m) : I8 f m := by
  intro p
  obtain ⟨r,n,bad,tag⟩ := h .drift p
  exact ⟨r,n,.drift,bad,tag⟩

theorem someWorst (f : Events P R) (m : Tags P R) (h : I8 f m) : I2 f := by
  intro p
  obtain ⟨r,n,_,bad,_⟩ := h p
  exact ⟨r,n,bad⟩

theorem withCoverage (f : Events P R) (m : Tags P R)
    (cover : ∀ p r n, f p r n → ∃ j, m j p r n) (h : I2 f) : I8 f m := by
  intro p
  obtain ⟨r,n,bad⟩ := h p
  obtain ⟨j,tag⟩ := cover p r n bad
  exact ⟨r,n,j,bad,tag⟩

theorem oneShot :
    ∃ f : Events Unit Unit, I2 f ∧ ¬ I3 f := by
  refine ⟨fun _ _ n => n = 0, fun _ => ⟨(),0,rfl⟩, ?_⟩
  intro h
  obtain ⟨_,n,lt,e⟩ := h () 0
  exact (Nat.ne_of_lt lt) e.symm

theorem movingPulse :
    ∃ f : Events Unit Nat, I3 f ∧ ¬ I4 f := by
  refine ⟨fun _ r n => n = r, fun _ k => ⟨k+1,k+1,Nat.lt_succ_self _,rfl⟩, ?_⟩
  intro h
  obtain ⟨r,bad⟩ := h ()
  obtain ⟨n,lt,e⟩ := bad r
  exact (Nat.ne_of_lt lt) e.symm

theorem stochasticGaps :
    ∃ f : Events Unit Bool, I4 f ∧ ¬ I6 (m:=0) (fun _ _ => false) f ∧
      I6 (m:=0) (fun _ _ => true) f ∧ ¬ I5 f := by
  let f : Events Unit Bool := fun _ r _ => r = true
  have yes : Recurs (f () true) := fun k => ⟨k+1,Nat.lt_succ_self _,rfl⟩
  have no : ¬ Recurs (f () false) := by
    intro h
    obtain ⟨_,_,e⟩ := h 0
    exact Bool.false_ne_true e
  exact ⟨f,fun _ => ⟨true,yes⟩,fun h => no (h () 0),fun _ _ => yes,fun h => no (h () false)⟩

theorem tagGaps :
    ∃ f : Events Unit Unit, I5 f ∧
    (∃ m, I8 f m ∧ ¬ I7 f m) ∧ (∃ m, ¬ I8 f m) := by
  refine ⟨fun _ _ _ => True,fun _ _ k => ⟨k+1,Nat.lt_succ_self _,trivial⟩,
    ⟨fun j _ _ _ => j = .drift,fun _ => ⟨(),0,.drift,trivial,rfl⟩,?_⟩,
    ⟨fun _ _ _ _ => False,?_⟩⟩
  · intro h
    obtain ⟨_,_,_,e⟩ := h .retry ()
    contradiction
  · intro h
    obtain ⟨_,_,_,_,e⟩ := h ()
    exact e

theorem eachNotTogether :
    ∃ (f : Events Unit Sign) (m : Tags Unit Sign), I7 f m ∧ ¬ I3 f ∧
    ¬ ∃ r n, ∀ j, m j () r n := by
  refine ⟨fun _ _ n => n = 0,fun j _ r _ => j = r,
    fun j _ => ⟨j,0,rfl,rfl⟩,?_,?_⟩
  · intro h
    obtain ⟨_,_,lt,e⟩ := h () 0
    exact (Nat.ne_of_lt lt) e.symm
  · rintro ⟨_,_,h⟩
    have ne : Sign.retry ≠ Sign.drift := by decide
    exact ne ((h .retry).trans (h .drift).symm)

theorem quantifierOrder :
    (∃ f : Bool → Bool → Prop, (∀ p, ∃ s, f p s) ∧ ¬ ∃ s, ∀ p, f p s) ∧
    (∃ f : Bool → Bool → Prop, (∃ s, ∀ p, f p s) ∧ ¬ ∀ p s, f p s) := by
  refine ⟨⟨fun p s => p ≠ s, fun p => ⟨!p,by cases p <;> decide⟩,?_⟩,
    ⟨fun _ s => s = true,⟨true,fun _ => rfl⟩,fun h => Bool.false_ne_true (h false false)⟩⟩
  rintro ⟨s,h⟩
  exact h s rfl

end RCC.Level
#print axioms RCC.Level.nonImmunity
#print axioms RCC.Level.lateWorst
#print axioms RCC.Level.recurrentLate
#print axioms RCC.Level.universalSampled
#print axioms RCC.Level.sampledRecurrent
#print axioms RCC.Level.fullSupport
#print axioms RCC.Level.eachSome
#print axioms RCC.Level.someWorst
#print axioms RCC.Level.withCoverage
#print axioms RCC.Level.oneShot
#print axioms RCC.Level.movingPulse
#print axioms RCC.Level.stochasticGaps
#print axioms RCC.Level.tagGaps
#print axioms RCC.Level.eachNotTogether
#print axioms RCC.Level.quantifierOrder
