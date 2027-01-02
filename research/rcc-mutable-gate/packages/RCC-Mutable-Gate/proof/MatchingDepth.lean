import Histogram
namespace Depth
open ReadGame Panel Inverse Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h m r : Nat}

-- For fixed center and cardinality, the largest sum of agreements
-- gives the strongest constraint. No locations or test tree occur here.
def tails (s : List I) (b h r : Nat) :=
  ∀ x y T, peers C x y T → 0<T.length → T.length*r≤b →
    h+b+weight (agreeCount C s x) (y::T)<s.length+T.length*r

theorem matchLaw (g : thin C s 0) (ne : nontrivial C) (b h r : Nat) :
    can C s b h (2*b+h+1+r) ↔
    enough C s b h ∧ (r=0 → h<count s (fullAt C)) ∧ tails C s b h r := by
  have good := (sameCondition ..).mp (relax C g)
  have d := unpack C g
  constructor
  · intro w
    have z := necessary C w
    refine ⟨necessity C w,?_,?_⟩
    · intro zero
      apply fullNecessary C ne (b:=b)
      simpa [zero] using w
    intro x y T p u e
    have pair := z _ _ _ p e
    rw [noShared C d p u] at pair
    have := hist C good p
    omega
  rintro ⟨ok,openPaid,st⟩
  rw [allSlack C good,priceForm]
  refine ⟨ok,(fun z => paid C d (openPaid z)),?_⟩
  intro x y T p pos
  apply (feeIff _ _ _ _ _ _ pos).mpr
  intro e
  left
  rw [noShared C d p pos]
  have := hist C good p
  have := st _ _ _ p pos e
  omega

-- The entire positive-slack spectrum depends only on cross-label
-- agreement counts. At zero extra slack one more scalar is enough.
theorem compressed (g : thin C s 0) (ne : nontrivial C) (b h m : Nat) :
    can C s b h m ↔
      2*b+h+1≤m ∧ enough C s b h ∧
      (m=2*b+h+1 → h<count s (fullAt C)) ∧
      tails C s b h (m-(2*b+h+1)) := by
  by_cases v : 2*b+h+1≤m
  · have k := matchLaw C g ne b h (m-(2*b+h+1))
    rw [Nat.add_sub_of_le v] at k
    rw [k]
    simp only [v,true_and,show m-(2*b+h+1)=0 ↔ m=2*b+h+1 by omega]
  rw [allBudgets C ((sameCondition ..).mp (relax C g)) ne]
  simp [v]

-- Retire the old one-lie opening test as a separate mechanism.
theorem oldOpening (g : thin C s 0) (ne : nontrivial C) (d : enough C s 1 h) :
    opening C s h ↔ h<count s (fullAt C) ∧ tails C s 1 h 0 := by
  have v := matchLaw C g ne 1 h 0
  rw [show 2*1+h+1+0=h+3 by omega,threeReads C ne g] at v
  simpa [d] using v

-- The earlier one-read-saving predicate is recovered by taking r=b.
theorem oldTriples (g : dispersed C s) (pos : 0<b) (d : enough C s b h) :
    Triangular.robust C s b h ↔ stars C s b h b := by
  have k := allSlack C g b h b
  rw [show 2*b+h+1+b=3*b+h+1 by omega,
    Triangular.exactCost C ((sameCondition ..).mpr g) pos] at k
  have e : b≠0 := by omega
  simpa [d,check,e] using k
end Depth
