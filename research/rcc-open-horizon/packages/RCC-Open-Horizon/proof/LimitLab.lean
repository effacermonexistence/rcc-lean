import LongCycle
namespace LimitLab
open VersionRead UniformWindow BlindFleet SegmentRule ScopeCut

-- A promise of eventual change excludes the infinite no-change walk.
-- It cannot be inserted into ScopeCut.Graph as an ordinary edge test.
def later (n k : Nat) := if k<n then refresh else narrow
def promised (p : Path Nat) := ∃ n, p=later n
def finitePart (t : Nat) (p : Path (Fin t)) :=
  ∃ n, p=fun k => later n k.val

theorem terminalLog : works (fun _ => 1) promised := by
  rw [law]
  rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
  refine ⟨max n m,?_⟩
  have a : ¬max n m<n := by omega
  have b : ¬max n m<m := by omega
  simp only [later,if_neg a,if_neg b]
  unfold distinguishes gap;decide

theorem noCommonDeadline (t : Nat) : ¬works (fun _ => 1) (finitePart t) := by
  rw [law]
  intro ok
  obtain ⟨k,h⟩ := ok _ _ ⟨t,rfl⟩ ⟨t,rfl⟩
  have a : ¬depth refresh refresh≤1 := by decide
  apply a
  simpa [later,k.isLt] using h.2

theorem onePerMode (h s : Nat) : Works [LongCycle.profile h s] 1 := by
  rw [universal]
  unfold LongCycle.profile
  split <;> split <;> decide

theorem example21 :
    (LongCycle.cycles 10).count=21 ∧
    ¬works (fun _ => 1) (initial (LongCycle.cycles 10) 109) ∧
    works (fun _ => 1) (initial (LongCycle.cycles 10) 110) := by
  rw [LongCycle.delay 10 109 (by decide),LongCycle.delay 10 110 (by decide)]
  decide

-- If an uncontrolled output can be substituted *after* an admissible
-- decision, no observation quality protects the fixed at-most-one goal.
open SplitPlant
def outcome (x : State) (c : Cycle) (b : Bool) (n : Nat) :=
  (advance x c b).paid + n

theorem bypass (b : Bool) :
    outcome Restart.done healthy b 0≥1 ∧
    outcome Restart.done healthy b 1>1 := by
  cases b <;> decide

-- An arbitrary self-selected predicate says nothing about a fixed bound.
theorem rewriteIsNotSafety :
    (∀ m : Nat, ∃ rule : Nat → Prop, rule m) ∧
    ¬(∀ m : Nat, (∃ rule : Nat → Prop, rule m) → m≤1) := by
  exact ⟨fun _ => ⟨fun _ => True,trivial⟩,fun h =>
    Nat.not_le_of_gt (by decide : 1<2) (h 2 ⟨fun _ => True,trivial⟩)⟩
end LimitLab
