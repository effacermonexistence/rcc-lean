import Transfer
namespace Fixture
open Link Transfer

def owners (i : Nat) :=
  if i=0 then Owner.arm else if i=9 then .veto else
  if i=10 then .recovery else if i=11 then .arm else
  if i%2=1 then .poll else .commit

-- A worker builds its next proposal by addition from the last
-- committed result. Its progress operation has no branch to the ledger.
def offers (i : Nat) : Option Packet :=
  some (HandoffTest.grow 1 (i/2) ((i/2)*(i/2)))
def modelRun := run owners offers (fun i => i/2)
def model : Machine Nat :=
  ⟨id,owners,offers,fun i => i/2,modelRun.s,
    fun j => (output modelRun j).toList,rfl,fun _ => rfl,fun _ => rfl⟩

theorem productive :
    model.fx 2=[⟨1,1,1,0⟩] ∧ model.fx 4=[⟨1,2,4,0⟩] ∧
    model.fx 6=[⟨1,3,9,0⟩] ∧ model.fx 8=[⟨1,4,16,0⟩] ∧
    (∀ i, 9≤i → model.fx i=[]) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro i h
  exact (allSteps model).2.1 9 i rfl h

-- In the abstract interval [g,g+8), an undelivered remote
-- request cannot invalidate a previously granted authorization.
theorem differentStop :
    emit 4 7 (lastFrame 0) .commit=some m ∧
    emit 4 7 (step 4 8 6 (lastFrame 0) .halt) .commit=none ∧
    emit 4 8 (lastFrame 0) .commit=none := by decide +kernel

-- Even expiry at the same endpoint must not use a rolled-back clock.
theorem clockRollback :
    emit 4 8 (lastFrame 0) .commit=none ∧
    emit 4 6 (lastFrame 0) .commit=some m := by decide +kernel

end Fixture
