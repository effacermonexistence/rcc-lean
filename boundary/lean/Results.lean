import Robust

/-! Main connections, countermodels and exact combined family. -/
namespace RCC.Observer.Results
open RCC.Observer RCC.Observer.Robustness RCC.Observer.Work
open RCC.Observer.Calibration RCC.Audit
variable {S V W P M I E Q : Type}

/-- A1 or A2 on the pooled view is sufficient, regardless of the computing
class and its mode behavior, if at least one mode is common to all states. -/
theorem robustHidden (v : S → V) (inside : S → I) (outside : S → E)
    (can : S → M → Prop) (run : P → M → V → Bool)
    (m₀ : M) (base : ∀ s, can s m₀) (h : Hidden v inside ∨ Hidden v outside) :
    ∃ q : S → Bool, ∀ p, ∃ s m, can s m ∧ run p m (v s) ≠ q s := by
  apply (robustFailure v id can run).mp
  rintro ⟨compile,ok⟩
  exact Bridges.oneHiddenEnough v inside outside (nominal run m₀) h
    ⟨compile,fun q s => ok q s m₀ (base s)⟩

/-- Specialization to the frozen four-premise predicate and the new
execution quantifiers. The old commitment witness is not needed in the
argument; the programs being evaluated already return a bit. -/
theorem fourToRobust (v : S → V) (inside : S → I) (outside : S → E)
    (p : Local Q V) (four : Four v inside outside p)
    (can : S → M → Prop) (run : P → M → V → Bool)
    (m₀ : M) (base : ∀ s, can s m₀) :
    ¬ Robust v id can run := by
  rintro ⟨compile,ok⟩
  exact Bridges.oldFourSuffices v inside outside p four (nominal run m₀)
    ⟨compile,fun q s => ok q s m₀ (base s)⟩

/-- If the world is fully supplied, a single fixed budget still fails a
specific, finite-prefix question. The construction never needs a query
about infinitely many coordinates or a noncomputable Boolean task. -/
theorem fullInputThreshold (n b : Nat) :
    Exact id (report n) (budget b) ↔ n ≤ b := by
  constructor
  · rintro ⟨p,ok⟩
    have tight : Exact (view n full) target (budget b) :=
      ⟨p,fun x => (ok (view n full x)).trans (decode n full (fun _ _ => rfl) x)⟩
    exact ((exactThreshold _ _ _).mp tight).2
  · intro bound
    exact ⟨⟨adjust n,by rw [adjustCost]; exact bound⟩,adjustValue n⟩

/-- Same view, same finite question: one more binary operation is
necessary AND sufficient. No claim about one more token. -/
theorem nextBudget (b : Nat) :
    ¬ Exact id (report (b+1)) (budget b) ∧
    Exact id (report (b+1)) (budget (b+1)) :=
  ⟨fun yes => Nat.not_succ_le_self b ((fullInputThreshold _ _).mp yes),
   (fullInputThreshold _ _).mpr (Nat.le_refl _)⟩

/-- Each distinct pair can be told apart by a zero-cost projection.
That does not supply a low-cost solver of every question. -/
theorem pairwiseZero (x y : Input) (ne : x ≠ y) :
    ∃ p : Program 0, budget 0 p x ≠ budget 0 p y := by
  apply Classical.byContradiction
  intro no
  have eq : ∀ i, coord x i = coord y i := fun i =>
    Classical.byContradiction fun diff => no ⟨⟨.wire i,Nat.le_refl 0⟩,diff⟩
  exact ne (Prod.ext (eq none) (funext (fun i => eq (some i))))

/-- Computation obstruction without any A1, A2 or A3 raw-data obstruction.
The world consists precisely of the two supplied components. -/
theorem notConversely (b : Nat) :
    let v : Input → Input := id
    ¬ Hidden v Prod.fst ∧ ¬ Hidden v Prod.snd ∧ ¬ NoDecoder v ∧
    ¬ Universal v id (budget b) := by
  refine ⟨?_,?_,fun no => no ⟨id,fun _ => rfl⟩,
    Bridges.infeasibleFeature id (report (b+1)) (budget b) (nextBudget b).1⟩
  · rintro ⟨a,c,e,d⟩
    exact d (congrArg Prod.fst e)
  · rintro ⟨a,c,e,d⟩
    exact d (congrArg Prod.snd e)

/-- An encoding derived entirely from raw data can move work upstream.
At the downstream boundary its first bit is now a zero-gate projection.
The upstream calculation is deliberately NOT called free end-to-end. -/
theorem freeDownstreamOnly (b : Nat) :
    ¬ Exact id (report (b+1)) (budget b) ∧
    Exact (view (b+1) full) (report (b+1)) (budget 0) ∧
    (∀ x, view (b+1) full (view (b+1) full x) = x) :=
  ⟨(nextBudget b).1,⟨⟨.wire none,Nat.le_refl 0⟩,fun _ => rfl⟩,invertible _⟩

/-- The separation component is independently necessary. -/
theorem infoOnly :
    let v : Bool → Unit := fun _ => ()
    let r := staticRun (fun f : Unit → Bool => f)
    ¬ Separates v id ∧ Capacity v id (nominal r false) ∧
      Stabilizable v id anyMode r false :=
  ⟨fun sep => Bool.false_ne_true (sep false true rfl),
   fun g _ => ⟨g,fun _ => rfl⟩,staticStable _ _ _⟩

/-- The computation component is independently necessary. -/
theorem workOnly (b : Nat) :
    let v := view (b+1) full
    let r := staticRun (budget b)
    Separates v target ∧ ¬ Capacity v target (nominal r false) ∧
      Stabilizable v target anyMode r false :=
  ⟨(pureWork _ b (Nat.lt_succ_self _)).1,(pureWork _ b (Nat.lt_succ_self _)).2,
   staticStable _ _ _⟩

/-- The third independent witness is instabilityOnly in Robust.lean.
Here the same concrete family turns each failure on or off. -/
def channel (b : Nat) (p : Program b) (m : Bool) (x : Input) :=
  Bool.xor (budget b p x) m

def modes (flipPossible : Bool) (_ : Input) (m : Bool) : Prop :=
  m = false ∨ flipPossible = true

/-- No information, computing power or stability gap is assumed on either
side. This threshold holds for every mask, length and gate budget. -/
theorem jointThreshold (n b : Nat) (mask : Modes) (flipPossible : Bool) :
    Robust (view n mask) target (modes flipPossible) (channel b) ↔
      complete n mask ∧ n ≤ b ∧ flipPossible = false := by
  constructor
  · rintro ⟨c,ok⟩
    have u : Universal (view n mask) target (budget b) := by
      refine ⟨c,?_⟩
      intro q s
      have h := ok q s false (Or.inl rfl)
      simpa only [channel,Bool.xor_false] using h
    obtain ⟨allBits,enough⟩ := (sharp n b mask).mp u
    refine ⟨allBits,enough,?_⟩
    cases e : flipPossible with
    | false => rfl
    | true =>
      have h0 := ok id (false,off) false (Or.inl rfl)
      have h1 := ok id (false,off) true (Or.inr e)
      have h := h0.trans h1.symm
      unfold channel at h
      exact False.elim (Bool.false_ne_true (Bool.xor_right_inj.mp h))
  · rintro ⟨allBits,enough,rfl⟩
    obtain ⟨c,ok⟩ := (sharp n b mask).mpr ⟨allBits,enough⟩
    refine ⟨c,?_⟩
    intro q x m legal
    rcases legal with e | e
    · subst m
      exact (Bool.xor_false _).trans (ok q x)
    · contradiction

end RCC.Observer.Results

#print axioms RCC.Observer.Results.robustHidden
#print axioms RCC.Observer.Results.fourToRobust
#print axioms RCC.Observer.Results.fullInputThreshold
#print axioms RCC.Observer.Results.nextBudget
#print axioms RCC.Observer.Results.pairwiseZero
#print axioms RCC.Observer.Results.notConversely
#print axioms RCC.Observer.Results.freeDownstreamOnly
#print axioms RCC.Observer.Results.infoOnly
#print axioms RCC.Observer.Results.workOnly
#print axioms RCC.Observer.Results.jointThreshold
