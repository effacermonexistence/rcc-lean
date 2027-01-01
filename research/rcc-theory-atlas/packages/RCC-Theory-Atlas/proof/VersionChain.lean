import BlindFleet
namespace VersionChain
open SplitPlant VersionRead UniformWindow BlindFleet Meter

-- At evaluation time only the reference, the roster and the raw prefix
-- are available. A wait or a negative result cannot authorize a dispatch.
def fires (xs : List Mode) (r : Nat) (s : Raw) :=
  decide (decideAt xs r s=some true)

theorem block (xs : List Mode) (i : Mode) (m : i∈xs) (r : Nat) (s : Raw)
    (p : data i true r s) : fires xs r s=false := by
  apply decide_eq_false
  intro h
  exact Bool.noConfusion (sound xs i m true r s p _ h)

theorem stepSafe {x : State} {c : Cycle} {xs : List Mode} {r : Nat} {s : Raw} {i : Mode}
    (prior : exposure x≤1) (m : i∈xs) (p : data i (fact x c) r s) :
    exposure (advance x c (fires xs r s))≤1 := by
  have k := (oldBound x c).2
  by_cases z : settled x c=0
  · have one := oneShot c (fires xs r s)
    unfold exposure advance;dsimp only;omega
  have e : fact x c=true := by simp [fact,z]
  rw [e] at p
  rw [block xs i m r s p]
  simp [exposure,advance,now,later,launch];omega

-- Arbitrary changes between recovery rounds. The active mode must be
-- in the declared roster and the actual reading must obey that mode.
structure Trace where
  state : Nat → State
  cycle : Nat → Cycle
  pool : Nat → List Mode
  actual : Nat → Mode
  ref : Nat → Nat
  samples : Nat → Raw
  init : exposure (state 0)≤1
  present : ∀ t, actual t∈pool t
  fidelity : ∀ t, data (actual t) (fact (state t) (cycle t)) (ref t) (samples t)
  step : ∀ t, state (t+1)=advance (state t) (cycle t) (fires (pool t) (ref t) (samples t))

theorem neverTwice (x : Trace) (n : Nat) : exposure (x.state n)≤1 := by
  induction n with
  | zero => exact x.init
  | succ n ih => rw [x.step];exact stepSafe ih (x.present n) (x.fidelity n)

-- Preserve both a finite decision bound for the roster and the safety
-- of actual observed rounds. Neither part assumes receipt of a future read.
theorem integrated (x : Trace) (first : Mode) (proposal : Nat → Mode) (T : Nat)
    (v : Works [first] T) (gate : ∀ t, x.pool t=evolve first proposal T t) (n : Nat) :
    exposure (x.state n)≤1 ∧ Progress (x.pool n) T (decideAt (x.pool n)) := by
  refine ⟨neverTwice x n,?_⟩
  rw [gate];exact (inForce first proposal T v n).2

-- Demand at least one actual read with a resolved verdict per completed
-- round for this transfer. The simulation uses a logical witness only;
-- no hidden truth value is given to the real controller.
def resolved (x : Trace) :=
  ∀ t, decideAt (x.pool t) (x.ref t) (x.samples t) ≠ none

theorem resolves (x : Trace) (ok : resolved x) (t : Nat) :
    fires (x.pool t) (x.ref t) (x.samples t) = !fact (x.state t) (x.cycle t) := by
  cases e : decideAt (x.pool t) (x.ref t) (x.samples t) with
  | none => exact False.elim (ok t e)
  | some b =>
    have eq := sound _ _ (x.present t) _ _ _ (x.fidelity t) _ e
    unfold fires
    rw [e,←eq]
    cases b <;> rfl

theorem realizes (x : Trace) (ok : resolved x) :
    ∃ y : Restart.Run, y.state=x.state ∧ y.cycle=x.cycle := by
  let reports := fun t => Classical.choose (Restart.possible (x.state t) (x.cycle t) silent)
  have h : ∀ t, admissible (x.state t) (x.cycle t) silent (reports t) :=
    fun t => Classical.choose_spec (Restart.possible _ _ _)
  refine ⟨⟨x.state,x.cycle,fun _ => silent,reports,x.init,h,?_⟩,rfl,rfl⟩
  intro t
  rw [x.step,execute,reader (h t),resolves x ok t]

theorem progressIff (x : Trace) (ok : resolved x) :
    (∃ n, ∀ m, n≤m → (x.state m).paid=1) ↔
      (x.state 0).paid=1 ∨ ∃ t, SplitPlant.hit (x.state t) (x.cycle t) := by
  obtain ⟨y,a,b⟩ := realizes x ok
  rw [←a,←b]
  exact Restart.eventual y

-- A nonempty, ambiguous roster can keep the trigger blocked forever.
def same : Raw := [some 1]
theorem hides :
    data narrow true 0 same ∧ data broad false 0 same ∧
    decideAt [narrow,broad] 0 same=none := by
  refine ⟨?_,?_,by decide⟩
  · exact ⟨_,constantWord _ _ _,.report true 0 (by decide) (by decide) .start⟩
  exact ⟨_,constantWord _ _ _,.report false 1 (by decide) (by decide) .start⟩

def waiting : Trace where
  state := fun _ => empty
  cycle := fun _ => healthy
  pool := fun _ => [narrow,broad]
  actual := fun _ => broad
  ref := fun _ => 0
  samples := fun _ => same
  init := by decide
  present := fun _ => by simp
  fidelity := fun _ => hides.2.1
  step := fun _ => rfl

theorem noService :
    (∀ n, exposure (waiting.state n)≤1) ∧ (∀ n, (waiting.state n).paid=0) ∧
    ¬resolved waiting := ⟨neverTwice waiting,fun _ => rfl,fun h => h 0 hides.2.2⟩
end VersionChain
