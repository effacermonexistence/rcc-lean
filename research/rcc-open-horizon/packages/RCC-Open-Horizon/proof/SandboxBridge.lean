import RetryBoundary
namespace SandboxBridge
open Horizon RetryBoundary
variable {A : Type}

-- A label is whether the *old* attempt ultimately paid. An arbitrary
-- grant based on that observation could add one new unit of effect.
def cover (sim target : Language A) :=
  ∀ x, target true x → limit sim true x

theorem transfer (sim target : Language A) :
    (∀ g, protects sim g → protects target g) ↔ cover sim target := by
  classical
  constructor
  · intro h x t n
    let g : Gate A := fun m w => decide (¬possible sim true m w)
    have s : protects sim g :=
      fun _ a m => decide_eq_false (fun z => z (actual a m))
    apply Classical.byContradiction
    intro absent
    exact Bool.false_ne_true ((h g s x t n).symm.trans (decide_eq_true absent))
  exact fun v g s x t => blocked _ _ s x (v x t)

-- The gate must be safe in both domains; service here is required only
-- for target losses. No membership of target losses in sim is assumed.
def joint (sim target : Language A) :=
  ∃ g, protects sim g ∧ protects target g ∧ serves target g

theorem useful (sim target : Language A) (c : cover sim target) :
    joint sim target ↔ ∀ x, target false x → ¬limit sim true x := by
  let combined : Language A := fun b => if b then sim true else target false
  have e : joint sim target ↔ repairable combined := by
    constructor
    · rintro ⟨g,h,_,t⟩;exact ⟨g,h,t⟩
    rintro ⟨g,s,t⟩
    exact ⟨g,s,(transfer ..).mpr c _ s,t⟩
  rw [e,law];rfl

-- Per-world receipt: the physical count of additional effects is
-- dominated by a latched positive dispatch at a true prefix.
def represented (g : Gate A) (x : Stream A) (extra : Nat) :=
  extra≤1 ∧ (extra=1 → ∃ n, g n (view x n)=true)

theorem count {sim target : Language A} {g : Gate A}
    (c : cover sim target) (cert : protects sim g)
    {b x} (real : target b x) {extra : Nat} (link : represented g x extra) :
    b.toNat + extra ≤ 1 := by
  cases b
  · simpa using link.1
  have p := (transfer ..).mpr c _ cert _ real
  have small := link.1
  by_cases e : extra=1
  · obtain ⟨n,h⟩ := link.2 e
    exact False.elim (Bool.false_ne_true ((p n).symm.trans h))
  simp;omega

theorem hiddenWriter : ∃ (g : Gate Bool) (x : Stream Bool),
    (∀ n, g n (view x n)=false) ∧ ¬represented g x 1 ∧ true.toNat + 1 > 1 := by
  refine ⟨fun _ _ => false,fun _ => false,fun _ => rfl,?_,by decide⟩
  rintro ⟨_,h⟩
  obtain ⟨_,a⟩ := h rfl
  contradiction

-- The following timeout is *deliberately* permitted only under a
-- bounded-delay model. At h+1 samples it treats silence as loss.
open DecisionSignal
def timeout (h : Nat) : Gate Signal := fun n z =>
  decide (n=h+1) && decide (readLast n z ≠ some true)

theorem timeoutSafe (h : Nat) : protects (cap h) (timeout h) := by
  rintro _ ⟨d,h0,rfl⟩ n
  by_cases eq : n=h+1
  · subst n
    simp [timeout,atTick,Nat.not_lt_of_ge h0]
  simp [timeout,eq]

theorem timeoutUseful (h : Nat) : serves (cap h) (timeout h) := by
  rintro _ ⟨d,h0,rfl⟩
  exact ⟨h+1,by simp [timeout,atTick,Nat.not_lt_of_ge h0]⟩

theorem timeoutBreaks (h : Nat) : ¬protects (cap (h+1)) (timeout h) := by
  intro ok
  have g := ok _ ⟨h+1,Nat.le_refl _,rfl⟩ (h+1)
  simp [timeout,atTick] at g

theorem oneMore (h : Nat) :
    ¬cover (cap h) (cap (h+1)) ∧
    protects (cap (h+1)) (timeout (h+1)) ∧ serves (cap (h+1)) (timeout (h+1)) :=
  ⟨fun c => timeoutBreaks h ((transfer ..).mpr c _ (timeoutSafe h)),
   timeoutSafe _,timeoutUseful _⟩

-- Failure of universal transfer does not rule out a specific safe gate.
def certified : Gate Signal := fun n z => decide (readLast n z=some false)
theorem waitForEvidence : protects anyDelay certified ∧ serves anyDelay certified := by
  constructor
  · intro x h n
    exact decide_eq_false (fun e => Bool.false_ne_true (readerSound _ _ _ h _ _ e))
  rintro _ ⟨d,_,rfl⟩
  exact ⟨d+1,by simp [certified,atTick]⟩

theorem noUniformService (g : Gate Signal) (s : protects anyDelay g) (n : Nat) :
    ∃ x, anyDelay false x ∧ ∀ m, m≤n → g m (view x m)=false := by
  refine ⟨showAfter n false,⟨n,trivial,rfl⟩,?_⟩
  intro m l
  rw [←same n m l]
  exact s _ ⟨n,trivial,rfl⟩ m
end SandboxBridge
