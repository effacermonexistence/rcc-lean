import ConeTree
namespace PromiseGap
open Horizon SegmentRule LimitLab VersionRead BlindFleet Meter

-- Reuse the parent's actual admissible paths and its block evidence.
-- A verdict here is the old payment bit; the retry bit is its complement.
abbrev Reading := Nat × Raw
def original : Language Reading := fun b z =>
  ∃ p, promised p ∧ consistent (fun _ => 1) p b z
def low : Reading := (0,[some 0])
def high : Reading := (0,[some 1])
def emptyLog : Stream Reading := fun _ => low
def delayed (n : Nat) : Stream Reading := fun k => if k<n then low else high

theorem completeLog : offline original := by
  obtain ⟨f,h⟩ := terminalLog
  refine ⟨fun z => !(f z),?_⟩
  rintro b z ⟨p,l,g⟩
  simp [h p l b z g]

theorem realLoss : original false emptyLog := by
  refine ⟨later 0,⟨0,rfl⟩,?_⟩
  intro k
  rw [later,if_neg (Nat.not_lt_zero _)]
  exact ⟨rfl,⟨[some false],Meter.constantWord _ 1 _,.report false 0 (Nat.le_refl _) (Nat.le_refl _) .start⟩⟩

theorem realPaid (n : Nat) : original true (delayed n) := by
  refine ⟨later n,⟨n,rfl⟩,?_⟩
  intro k
  unfold later delayed
  by_cases h : k<n
  · rw [if_pos h,if_pos h]
    exact ⟨rfl,⟨[some false],⟨rfl,by decide,0,0,by decide,by decide,by decide⟩,
      .report false 0 (by decide) (by decide) .start⟩⟩
  rw [if_neg h,if_neg h]
  exact ⟨rfl,⟨[some true],Meter.constantWord _ 1 _,.report true 0 (by decide) (by decide) .start⟩⟩

theorem matchAt (n : Nat) : view (delayed n) n=view emptyLog n := by
  funext k
  simp [view,delayed,k.isLt,emptyLog]

theorem foreverPossible : limit original true emptyLog :=
  fun n => ⟨_,realPaid n,matchAt n⟩

-- Stronger than merely lacking a common deadline.
theorem notOnline : ¬online original := by
  intro h
  exact (each original).mp h _ _ realLoss foreverPossible

theorem neverRetry (f : Reader Reading) (s : sound original f) (n : Nat) :
    f n (view emptyLog n)=none := by
  cases h : f n (view emptyLog n) with
  | none => rfl
  | some b =>
    have x := s _ _ realLoss n _ h
    rw [←matchAt n] at h
    have y := s _ _ (realPaid n) n _ h
    exact False.elim (Bool.false_ne_true (x.symm.trans y))

theorem notClosed : ¬closed original := by
  intro h
  exact notOnline ((closedOnline h).mpr completeLog)

-- A one-shot decision at n on the lost trace is necessarily wrong
-- in a legal paid alternative with exactly the same first n readings.
theorem deadlineTrap (f : Reader Reading) (n : Nat)
    (retry : f n (view emptyLog n)=some false) :
    ∃ z, original true z ∧ f n (view z n)=some false :=
  ⟨_,realPaid n,by rw [matchAt];exact retry⟩
end PromiseGap
