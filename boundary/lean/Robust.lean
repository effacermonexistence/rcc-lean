import Calibration

/-!
The *executor itself* can change mode after the program is fixed. The mode
can represent time or an internal execution state, not an extra input that
a program is entitled to read. Only the supplied run function fixes how
the mode acts. A common nominal mode is a hypothesis for the three-part
criterion, NOT for the general lifted criterion.
-/
namespace RCC.Observer.Robustness
open RCC.Observer

variable {S V W P M : Type}
variable (v : S → V) (t : S → W) (can : S → M → Prop) (run : P → M → V → Bool)

/-- The compiler has one program per question, not one per mode. -/
def Robust : Prop :=
  ∃ compile : (W → Bool) → P, ∀ q s m, can s m → run (compile q) m (v s) = q (t s)

/-- Legal executions only. Giving the mode to the fixed machine is not
an instruction for the compiler to observe or choose that mode. -/
abbrev Trial := {x : S × M // can x.1 x.2}

def delivered (x : Trial can) := (v x.val.1,x.val.2)
def goal (x : Trial can) := t x.val.1
def machine (p : P) (input : V × M) := run p input.2 input.1

theorem liftExact :
    Robust v t can run ↔ Universal (delivered v can) (goal t can) (machine run) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,fun q x => h q _ _ x.property⟩
  · rintro ⟨c,h⟩
    exact ⟨c,fun q s m legal => h q ⟨(s,m),legal⟩⟩

/-- Exact fallback for mode sets with no common reference. A hidden
distinction obstructs the effective input precisely when the SAME mode
is possible on both sides. The capacity test is over legal trials. -/
theorem generalIff :
    Robust v t can run ↔
      (∀ a b, v a = v b → (∃ m, can a m ∧ can b m) → t a = t b) ∧
      Capacity (delivered v can) (goal t can) (machine run) := by
  rw [liftExact,universalIff]
  constructor
  · rintro ⟨sep,cap⟩
    refine ⟨?_,cap⟩
    rintro a b same ⟨m,ha,hb⟩
    exact sep ⟨(a,m),ha⟩ ⟨(b,m),hb⟩ (Prod.ext same rfl)
  · rintro ⟨ok,cap⟩
    refine ⟨?_,cap⟩
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ same
    have e : i = j := congrArg Prod.snd same
    subst j
    exact ok a b (congrArg Prod.fst same) ⟨i,ha,hb⟩

/-- No common reference mode needed: an error witness is an admissible
situation AND an admissible execution mode. -/
theorem robustFailure :
    ¬ Robust v t can run ↔
      ∃ q : W → Bool, ∀ p, ∃ s m, can s m ∧ run p m (v s) ≠ q (t s) := by
  rw [liftExact, commonQuestion]
  constructor
  · rintro ⟨q,bad⟩
    refine ⟨q,fun p => ?_⟩
    obtain ⟨x,ne⟩ := bad p
    exact ⟨_,_,x.property,ne⟩
  · rintro ⟨q,bad⟩
    refine ⟨q,fun p => ?_⟩
    obtain ⟨s,m,legal,ne⟩ := bad p
    exact ⟨⟨(s,m),legal⟩,ne⟩

def nominal (m₀ : M) (p : P) := run p m₀

/-- Preserve every target-consistent behavior the machine can *already*
implement in the common nominal mode. The replacement may be a different
program of the same class. No global expressiveness is assumed here. -/
def Stabilizable (m₀ : M) : Prop :=
  ∀ p, (∀ a b, t a = t b → run p m₀ (v a) = run p m₀ (v b)) →
    ∃ p', ∀ s m, can s m → run p' m (v s) = run p m₀ (v s)

/-- The exact three-way criterion when one nominal mode is always possible.
The first condition concerns the view, the second expressivity of the
nominal executor, the third preservation across legal executor states. -/
theorem robustIff (m₀ : M) (base : ∀ s, can s m₀) :
    Robust v t can run ↔ Separates v t ∧ Capacity v t (nominal run m₀) ∧
      Stabilizable v t can run m₀ := by
  constructor
  · rintro ⟨c,h⟩
    have u : Universal v t (nominal run m₀) := ⟨c,fun q s => h q s m₀ (base s)⟩
    obtain ⟨sep,cap⟩ := (universalIff _ _ _).mp u
    refine ⟨sep,cap,?_⟩
    intro p consistent
    obtain ⟨q,ok⟩ := (RCC.exactCriterion t (fun s => run p m₀ (v s))).mpr consistent
    exact ⟨c q,fun s m legal => (h q s m legal).trans (ok s)⟩
  · rintro ⟨sep,cap,stable⟩
    obtain ⟨c,ok⟩ := (universalIff v t (nominal run m₀)).mpr ⟨sep,cap⟩
    have liftQ := fun q => stable (c q) (fun a b eq =>
      (ok q a).trans ((congrArg q eq).trans (ok q b).symm))
    exact ⟨fun q => Classical.choose (liftQ q),
      fun q s m legal => (Classical.choose_spec (liftQ q) s m legal).trans (ok q s)⟩

/-- Reference-mode counterexample: disjoint mode supports can encode a
target bit that the displayed transcript alone omits. -/
theorem noCommonMode :
    let r : (Bool → Bool) → Bool → Unit → Bool := fun p m _ => p m
    let u : Bool → Unit := fun _ => ()
    Robust u id (fun s m => s = m) r ∧ ¬ Separates u id := by
  exact ⟨⟨id,fun q _ _ eq => congrArg q eq.symm⟩,fun sep =>
    Bool.false_ne_true (sep false true rfl)⟩

/-- Two modes change a delivered bit after computation, with no feedback
or mode preview. Each fixed mode alone can implement every question. -/
def flip (p : Bool → Bool) (m v : Bool) := Bool.xor (p v) m
def anyMode {X : Type} (_ : X) (_ : Bool) : Prop := True

theorem instabilityOnly :
    Separates (id : Bool → Bool) id ∧
    (∀ m, Universal id id (nominal flip m)) ∧
    ¬ Stabilizable id id anyMode flip false ∧
    ¬ Robust id id anyMode flip := by
  have single : ∀ m, Universal id id (nominal flip m) := fun m =>
    ⟨fun q b => Bool.xor (q b) m,fun q b => Calibration.xorCancel (q b) m⟩
  have no : ¬ Robust id id anyMode flip := by
    rintro ⟨c,h⟩
    have same : flip (c id) false false = flip (c id) true false :=
      (h id false false trivial).trans (h id false true trivial).symm
    unfold flip at same
    cases e : c id false <;> rw [e] at same <;> contradiction
  obtain ⟨sep,cap⟩ := (universalIff _ _ _).mp (single false)
  exact ⟨sep,single,fun st => no ((robustIff _ _ _ _ false
    (fun _ => trivial)).mpr ⟨sep,cap,st⟩),no⟩

/-- A changing implementation can preserve correctness: the same program
is allowed to compensate the very same flip in the execution path. -/
def compensated (p : Bool → Bool) (m v : Bool) :=
  Bool.xor (flip p m v) m

theorem compensationWorks : Robust id id anyMode compensated :=
  ⟨id,fun q x m _ => Calibration.xorCancel (q x) m⟩

/-- Static execution is the neutral embedding of the earlier model. -/
def staticRun (r : P → V → Bool) (c : P) (_ : Bool) := r c

theorem staticStable (r : P → V → Bool) :
    Stabilizable v t anyMode (staticRun r) false :=
  fun p _ => ⟨p,fun _ _ _ => rfl⟩

end RCC.Observer.Robustness

#print axioms RCC.Observer.Robustness.liftExact
#print axioms RCC.Observer.Robustness.generalIff
#print axioms RCC.Observer.Robustness.robustFailure
#print axioms RCC.Observer.Robustness.robustIff
#print axioms RCC.Observer.Robustness.noCommonMode
#print axioms RCC.Observer.Robustness.instabilityOnly
#print axioms RCC.Observer.Robustness.compensationWorks
#print axioms RCC.Observer.Robustness.staticStable
