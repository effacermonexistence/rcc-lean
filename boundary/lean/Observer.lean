import MenuCriterion
import RCCConditions

/-!
RCC: observers, joint information, and admissible computation.
S = admissible situations, including observer modes and histories.
W = the object of the questions. V = the joint transcript at decision time.
P = available procedures, fixed independently of which situation obtains.
Compilation is per question; the observation and the program's execution
are not allowed to consult the hidden situation. No runtime for compilation
is claimed. Identity as the target includes the entire situation.
-/
namespace RCC.Observer
open RCC.Audit
variable {S V W P I E Q : Type}

def Pool {J : Type} {D : J → Type} (channels : ∀ j, S → D j) (s : S) :=
  fun j => channels j s

def Separates (v : S → V) (t : S → W) : Prop :=
  ∀ a b, v a = v b → t a = t b

def Exact (v : S → V) (y : S → Bool) (run : P → V → Bool) : Prop :=
  ∃ p, ∀ s, run p (v s) = y s

def Universal (v : S → V) (t : S → W) (run : P → V → Bool) : Prop :=
  ∃ compile : (W → Bool) → P, ∀ q s, run (compile q) (v s) = q (t s)

/-- Only labelings on reachable transcripts matter. A labeling must be
constant across observer modes describing the same target. For t = id,
every labeling qualifies. This is a capacity test, not an assumption. -/
def Capacity (v : S → V) (t : S → W) (run : P → V → Bool) : Prop :=
  ∀ g : V → Bool, (∀ a b, t a = t b → g (v a) = g (v b)) →
    ∃ p, ∀ s, run p (v s) = g (v s)

theorem poolCriterion {J : Type} {D : J → Type}
    (channels : ∀ j, S → D j) (t : S → W) :
    Hidden (Pool channels) t ↔
      ∃ a b, (∀ j, channels j a = channels j b) ∧ t a ≠ t b := by
  constructor
  · rintro ⟨a,b,eq,ne⟩
    exact ⟨a,b,fun j => congrFun eq j,ne⟩
  · rintro ⟨a,b,eq,ne⟩
    exact ⟨a,b,funext eq,ne⟩

theorem hiddenIff (v : S → V) (t : S → W) :
    Hidden v t ↔ ¬ Separates v t := by
  constructor
  · rintro ⟨a,b,h,d⟩ sep
    exact d (sep a b h)
  · intro no
    exact Classical.byContradiction fun absent =>
      no (fun a b h => Classical.byContradiction fun d => absent ⟨a,b,h,d⟩)

/-- Exact positive characterization. First factor the observation labeling
through the target, then (in the reverse direction) the question through
the observation. Neither direction postulates an unanswerable task. -/
theorem universalIff (v : S → V) (t : S → W) (run : P → V → Bool) :
    Universal v t run ↔ Separates v t ∧ Capacity v t run := by
  classical
  constructor
  · rintro ⟨pick,ok⟩
    constructor
    · intro a b eq
      let q := fun w => decide (w = t a)
      have same : q (t a) = q (t b) :=
        (ok q a).symm.trans ((congrArg (run (pick q)) eq).trans (ok q b))
      exact (of_decide_eq_true (show decide (t b = t a) = true from
        same.symm.trans (decide_eq_true rfl))).symm
    · intro g consistent
      obtain ⟨q,h⟩ := (RCC.exactCriterion t (fun s => g (v s))).mpr consistent
      exact ⟨pick q, fun s => (ok q s).trans (h s)⟩
  · rintro ⟨sep,cap⟩
    have localExact : ∀ q : W → Bool, Exact v (fun s => q (t s)) run := by
      intro q
      obtain ⟨g,h⟩ := (RCC.exactCriterion v (fun s => q (t s))).mpr
        (fun a b eq => congrArg q (sep a b eq))
      obtain ⟨p,works⟩ := cap g (fun a b eq =>
        (h a).trans ((congrArg q eq).trans (h b).symm))
      exact ⟨p,fun s => (works s).trans (h s)⟩
    exact ⟨fun q => Classical.choose (localExact q),
      fun q => Classical.choose_spec (localExact q)⟩

/-- In the second branch the data suffice but the procedure class does not.
If both checks fail, report the information obstruction first. -/
theorem obstructionIff (v : S → V) (t : S → W) (run : P → V → Bool) :
    ¬ Universal v t run ↔
      Hidden v t ∨ (Separates v t ∧ ¬ Capacity v t run) := by
  rw [universalIff,hiddenIff]
  constructor
  · intro h
    by_cases s : Separates v t
    · exact Or.inr ⟨s,fun c => h ⟨s,c⟩⟩
    · exact Or.inl s
  · rintro (h | h) ⟨s,c⟩
    · exact h s
    · exact h.2 c

/-- One fixed question defeats every forced procedure. Not one fixed
world that defeats all procedures, nor a recurrence claim. -/
theorem commonQuestion (v : S → V) (t : S → W) (run : P → V → Bool) :
    ¬ Universal v t run ↔
      ∃ q : W → Bool, ∀ p, ∃ s, run p (v s) ≠ q (t s) := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro notBad
    have solve : ∀ q : W → Bool, Exact v (fun s => q (t s)) run := by
      intro q
      apply Classical.byContradiction
      intro fail
      exact notBad ⟨q,fun p => Classical.byContradiction fun h =>
        fail ⟨p,fun s => Classical.byContradiction fun d => h ⟨s,d⟩⟩⟩
    exact no ⟨fun q => Classical.choose (solve q),
      fun q => Classical.choose_spec (solve q)⟩
  · rintro ⟨q,bad⟩ ⟨c,ok⟩
    obtain ⟨s,h⟩ := bad (c q)
    exact h (ok q s)

/-- The semantic distinction between feasible and unrestricted decoding
is the one used in the frozen study. No extra cost for unrealized inputs. -/
theorem feasibleBridge (v : S → V) (y : S → Bool) (run : P → V → Bool) :
    Exact v y run ↔ RCC.Fidelity.Feasible v y (fun f => ∃ p, f = run p) := by
  constructor
  · rintro ⟨p,ok⟩
    exact ⟨run p,⟨p,rfl⟩,ok⟩
  · rintro ⟨f,⟨p,rfl⟩,ok⟩
    exact ⟨p,ok⟩

theorem unrestrictedIff (v : S → V) (t : S → W) :
    Universal v t (fun f : V → Bool => f) ↔ Separates v t := by
  rw [universalIff]
  exact ⟨And.left,fun sep => ⟨sep,fun g _ => ⟨g,fun _ => rfl⟩⟩⟩

/-- A verified resource gap cannot be inferred from one program's mistake.
This criterion quantifies over all programs and is for a particular task. -/
theorem taskSplit (v : S → V) (y : S → Bool) (run : P → V → Bool) :
    ¬ Exact v y run ↔ Hidden v y ∨
      (RCC.Fidelity.Reconstruct v y ∧ ∀ p, ∃ s, run p (v s) ≠ y s) := by
  constructor
  · intro fail
    by_cases h : Hidden v y
    · exact Or.inl h
    · have sep : Separates v y :=
        Classical.byContradiction fun no => h ((hiddenIff v y).mpr no)
      exact Or.inr ⟨(RCC.exactCriterion v y).mpr sep,fun p =>
        Classical.byContradiction fun absent =>
          fail ⟨p,fun s => Classical.byContradiction fun ne => absent ⟨s,ne⟩⟩⟩
  · rintro (h|h) ⟨p,ok⟩
    · exact (hiddenIff v y).mp h ((RCC.exactCriterion v y).mp ⟨_,ok⟩)
    · obtain ⟨s,ne⟩ := h.2 p
      exact ne (ok s)

/-- No deterministic processing of the joint view can split a collision.
The processor may include a transcript of any number of internal steps. -/
theorem recodeBarrier {U : Type} (v : S → V) (t : S → W)
    (h : Hidden v t) (f : V → U) (run : P → U → Bool) :
    ¬ Universal (fun s => f (v s)) t run := by
  obtain ⟨a,b,eq,d⟩ := h
  exact (obstructionIff _ _ _).mpr (Or.inl ⟨a,b,congrArg f eq,d⟩)

/-- An unrestricted decoding of the goal does not imply its feasibility.
Giving a larger class of procedures cannot break existential solvability. -/
theorem enlargeClass {P' : Type} (v : S → V) (t : S → W)
    (r : P → V → Bool) (r' : P' → V → Bool)
    (sim : ∀ p, ∃ p', ∀ s, r' p' (v s) = r p (v s))
    (h : Universal v t r) : Universal v t r' := by
  obtain ⟨c,ok⟩ := h
  exact ⟨fun q => Classical.choose (sim (c q)),
    fun q s => (Classical.choose_spec (sim (c q)) s).trans (ok q s)⟩

end RCC.Observer

#print axioms RCC.Observer.poolCriterion
#print axioms RCC.Observer.hiddenIff
#print axioms RCC.Observer.universalIff
#print axioms RCC.Observer.obstructionIff
#print axioms RCC.Observer.commonQuestion
#print axioms RCC.Observer.feasibleBridge
#print axioms RCC.Observer.unrestrictedIff
#print axioms RCC.Observer.taskSplit
#print axioms RCC.Observer.recodeBarrier
#print axioms RCC.Observer.enlargeClass
