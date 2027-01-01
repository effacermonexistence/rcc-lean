import Calibrated
namespace SplitLab
open SplitPlant ReadCut Meter SampleClock
structure Plant where
  state : Nat → State
  cycle : Nat → Cycle
  budget : Nat → Budget
  gain : Nat → Nat
  drift : Nat → Nat
  reference : Nat → Nat
  raw : Nat → Raw
  seed : exposure (state 0)≤1
  gap : ∀ i, 2*drift i < gain i
  measured : ∀ i, Calibrated.history (budget i) (cost (budget i)) (gain i)
    (drift i) (reference i) (fact (state i) (cycle i)) (raw i)
  step : ∀ i, state (i+1) = execute (state i) (cycle i) (budget i)
    ((raw i).map (sense (reference i + drift i)))

def device (p : Plant) : Interface.Device where
  state := p.state
  cycle := p.cycle
  budget := p.budget
  gain := p.gain
  span i := 2*p.drift i
  raw i := (p.raw i).map (Calibrated.adjust (p.drift i) (p.reference i))
  seed := p.seed
  gap := p.gap
  observed i := by
    obtain ⟨w,h,z⟩ := p.measured i
    exact ⟨w,h,Calibrated.normalize z⟩
  next i := by
    have same : sense (2*p.drift i) ∘ Calibrated.adjust (p.drift i) (p.reference i) =
        sense (p.reference i + p.drift i) := by
      funext x
      cases x with
      | none => rfl
      | some n => exact Calibrated.threshold _ _ _
    rw [List.map_map,same];exact p.step i

theorem throughChanges (p : Plant) :
    (∀ i, exposure (p.state i)≤1) ∧
    ((∃ n, ∀ i, n≤i → (p.state i).paid=1) ↔
      (p.state 0).paid=1 ∨ ∃ i, hit (p.state i) (p.cycle i)) ∧
    (∀ n, OneSink.Chain (Restart.project (p.state 0)) (Restart.project (p.state n))) ∧
    (∀ t, (∀ i, t≤i → (p.cycle i).permission=false) →
      Restart.quiet (Interface.realize (device p)) (t+1)) :=
  Interface.guarantee (device p)

-- A changing reported baseline is allowed only with a trustworthy
-- per-round correspondence (the previous effect cannot be rebased away).
def demo : Plant where
  state := Interface.staged
  cycle := Interface.route
  budget := fun _ => silent
  gain := fun _ => 3
  drift := fun _ => 1
  reference := fun _ => 100
  raw := fun n => if n=0 then [some 101] else [some 102]
  seed := by decide
  gap := fun _ => by decide
  measured := by
    intro i
    cases i with
    | zero => exact ⟨_,constantWord _ _ _,.report false 101 (by decide) (by decide) .start⟩
    | succ i =>
      cases i <;> exact ⟨_,constantWord _ _ _,.report true 99 (by decide) (by decide) .start⟩
  step := by
    intro i;cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem enabled :
    (demo.state 1).pending=true ∧ (demo.state 1).paid=0 ∧
    (demo.state 2).paid=1 ∧ (∀ i, exposure (demo.state i)≤1) :=
  ⟨rfl,rfl,rfl,(throughChanges demo).1⟩

-- Aggregate-only read after the event: the wrong reference suppresses
-- a real effect and causes a second dispatch.
def classify (r j x : Nat) : Word := [sense (r+j) (some x)]
theorem rebase :
    let x := Restart.done
    (execute x healthy silent (classify 100 1 103)).paid=1 ∧
    (execute x healthy silent (classify 103 1 103)).paid=2 :=
  ⟨rfl,rfl⟩

-- Simulate a set of possible interruption outcomes. This reader uses
-- the raw value and pre-effect reference; it never tests the journal.
def choose (d : Nat) : Cycle :=
  ⟨decide (d%2=1),decide ((d/2)%2=1),
   match (d/4)%3 with
   | 0 => .lost
   | 1 => .landed
   | _ => .queued,
   decide ((d/12)%2=1)⟩
def physical (x : State) (r : Cycle) (bias : Nat) := 99+bias%3+3*settled x r
def run (code : Nat) : Nat → State
  | 0 => empty
  | n+1 =>
    let x := run code n
    let r := choose ((code/(24^n))%24)
    execute x r silent (classify 100 1 (physical x r (code+n)))

theorem supported (x : State) (r : Cycle) (k : Nat) :
    admissible x r silent (classify 100 1 (physical x r k)) := by
  have eq : classify 100 1 (physical x r k) = List.replicate 1 (some (fact x r)) := by
    have z : (100+1<physical x r k) = (settled x r ≠ 0) := by
      apply propext;unfold physical;omega
    simp [classify,sense,fact,z,List.replicate_succ]
  rw [eq]
  exact ⟨Nat.le_refl _,constantWord _ _ _⟩

theorem allRuns (code n : Nat) : exposure (run code n)≤1 := by
  induction n with
  | zero => show exposure empty ≤ 1;decide
  | succ i ih => rw [run];exact safe ih (supported ..)
end SplitLab
