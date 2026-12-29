import Shared
namespace Capability
variable {X A H : Type}
-- X is a model configuration, H a human policy and A a whole possible trace.
-- Same interface, same safety criteria. No assumption about intentions.
def contained (P Q : A → Prop) := ∀ a, P a → Q a
def holds (P good : A → Prop) := contained P good

theorem allTests (P Q : A → Prop) :
    contained P Q ↔ ∀ good, holds Q good → holds P good := by
  constructor
  · exact fun sub _ h a p => h a (sub a p)
  · exact fun h => h Q (fun _ x => x)

def controllable (out : X → H → A → Prop) (good : A → Prop) (x : X) :=
  ∃ h, holds (out x h) good

-- With the same policy menu, the exact order for ALL trace criteria.
-- Policy can be chosen anew for each system.
theorem redesign (out : X → H → A → Prop) (x y : X) :
    (∀ k, ∃ h, contained (out x h) (out y k)) ↔
    ∀ good, controllable out good y → controllable out good x := by
  constructor
  · rintro a g ⟨k,b⟩
    obtain ⟨h,c⟩ := a k
    exact ⟨h,(allTests _ _).mp c g b⟩
  · intro a k
    exact a (out y k) ⟨k,fun _ z => z⟩

theorem retained (out : X → H → A → Prop) (x y : X)
    (r : ∀ h, contained (out x h) (out y h)) (good : A → Prop) :
    ¬controllable out good x → ¬controllable out good y :=
  fun n b => n ((redesign out x y).mp (fun h => ⟨h,r h⟩) good b)

-- A scalar benchmark may fail to distinguish configurations with opposite
-- control status even when ALL previously possible outcomes are retained.
def toy (x : Nat × Bool) (_ : Unit) (a : Bool) := a = true ∨ x.2 = true
def safe (a : Bool) := a = true
theorem sameScore (i : Nat) :
    controllable toy safe (i,false) ∧ ¬controllable toy safe (i,true) := by
  constructor
  · refine ⟨(),?_⟩
    rintro a (h|h)
    · exact h
    · cases h
  · rintro ⟨h,z⟩
    exact Bool.false_ne_true (z false (Or.inr rfl))

theorem noForcedLoss (i : Nat) :
    contained (toy (i,false) ()) (toy (i+1,false) ()) ∧
    controllable toy safe (i+1,false) :=
  ⟨fun _ a => a,(sameScore _).1⟩

-- A fixed safety criterion admits an exact scalar cutoff, with the never-lost case.
theorem cutoff (score : X → Nat) (lost : X → Prop) :
    (∀ x y, score x ≤ score y → lost x → lost y) ↔
    (∀ x, ¬lost x) ∨ ∃ k, (∃ x, score x = k ∧ lost x) ∧
      ∀ x, lost x ↔ k ≤ score x := by
  classical
  constructor
  · intro up
    by_cases none : ∀ x, ¬lost x
    · exact Or.inl none
    right
    have least : ∀ n, (∃ x, score x = n ∧ lost x) →
        ∃ k, (∃ x, score x = k ∧ lost x) ∧ ∀ x, lost x → k ≤ score x := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro ex
        by_cases z : ∃ y, score y < n ∧ lost y
        · obtain ⟨y,l,a⟩ := z
          exact ih _ l ⟨y,rfl,a⟩
        · exact ⟨n,ex,fun x a => Nat.le_of_not_lt fun b => z ⟨x,b,a⟩⟩
    obtain ⟨x,h⟩ := Classical.not_forall.mp none
    obtain ⟨k,⟨y,e,l⟩,b⟩ := least (score x) ⟨x,rfl,Classical.byContradiction h⟩
    exact ⟨k,⟨y,e,l⟩,fun z => ⟨b z,fun t => up y z (e.symm ▸ t) l⟩⟩
  · rintro (a|⟨k,_,a⟩) x y e h
    · exact (a x h).elim
    · exact (a y).mpr (Nat.le_trans ((a x).mp h) e)

-- Even with increasing cumulative abilities, unbounded finite successes
-- need not be achievable by a single controller chosen once.
theorem noUniformPolicy :
    (∀ i : Nat, ∃ h : Nat, ∀ j, j ≤ i → j ≤ h) ∧
    ¬(∃ h : Nat, ∀ i : Nat, i ≤ h) :=
  ⟨fun i => ⟨i,fun _ e => e⟩,fun ⟨h,a⟩ => Nat.not_succ_le_self h (a (h+1))⟩
end Capability
