import MenuGap
namespace ThresholdMenu
open Assurance Poll Adaptive
-- A physically restricted sensor can only compare a fixed latent scalar
-- to a threshold. Its response can be corrupted on all but one read.
def value (x t : Nat) := decide (t≤x)
def splitAt : Nat → (n : Nat) → Tree Nat n
 | _,0 => .leaf
 | s,n+1 => .ask (s+2^n) (fun z => splitAt (if z then s else s+2^n) n)

theorem path (s n : Nat) (z : Word n) :
    ∃ j,s≤j ∧ j<s+2^n ∧ ¬accurate value (splitAt s n) j z := by
  induction n generalizing s with
  | zero => exact ⟨s,Nat.le_refl _,by simp,fun h => h⟩
  | succ n ih =>
    rw [Nat.pow_succ]
    obtain ⟨j,p,q,e⟩ := ih (if z 0 then s else s+2^n) (tail z)
    refine ⟨j,?_,?_,?_⟩
    · cases h : z 0 <;> simp [h] at p q <;> omega
    · cases h : z 0 <;> simp [h] at p q <;> omega
    rw [splitAt,accurate,not_or]
    refine ⟨?_,e⟩
    cases hz : z 0 <;> simp [hz,value] at p q ⊢ <;> omega

def cutoff (k : Nat) (x : Site) (i : Nat) := value (label k x) i
theorem relabel (k : Nat) {n} (t : Tree Nat n) (z : Word n) (x : Site) :
    accurate (cutoff k) t x z ↔ accurate value t (label k x) z := by
  induction t with
  | leaf => rfl
  | ask _ _ ih => rw [accurate,accurate,ih];rfl

theorem range (k j : Nat) (e : j<2^(k+1)) : ∃ x,block k x ∧ label k x=j := by
  rw [Nat.pow_succ] at e
  refine ⟨(2^k+j/2,decide (j%2=1)),?_,?_⟩
  · unfold block;rw [Nat.pow_succ];dsimp only;omega
  dsimp only [label]
  by_cases t : j%2=1 <;> simp [t] <;> omega

theorem online (k n : Nat) :
    (∃ t : Tree Nat n,cover (risky k) (block k) (accurate (cutoff k) t)) ↔ n≤k+1 := by
  constructor
  · rintro ⟨t,h⟩;rw [packet] at h;exact (boundary k n).mp ⟨_,h⟩
  intro a
  refine ⟨splitAt 0 n,fun z => ?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,_,l,e⟩ := path 0 n z
  rw [Nat.zero_add] at l
  obtain ⟨x,m,v⟩ := range k j (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) a))
  have u := ((riskyIff k _).mp bad x m).2
  rw [relabel,v] at u;exact e u

-- Two fixed tests have nested yes-sets. Some common packet can always
-- agree in at least one coordinate with every world, at any depth ≥ 2.
theorem fixedFails (k n : Nat) (e : 2≤n) (c : Fin n → Nat) :
    ¬cover (risky k) (block k) (accurate (cutoff k) (linear c)) := by
  rw [linearIff]
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have gap : j≠i := fun e => Nat.noConfusion (congrArg Fin.val e)
  intro p
  by_cases le : c i≤c j
  · let z : Word n := fun x => decide (x=i)
    apply (riskyIff k _).mpr _ (p z)
    intro x h
    refine ⟨h,?_⟩
    by_cases m : c i≤label k x
    · exact ⟨i,by simp [cutoff,value,z,m]⟩
    exact ⟨j,by simp [cutoff,value,z,gap];omega⟩
  let z : Word n := fun x => decide (x=j)
  apply (riskyIff k _).mpr _ (p z)
  intro x h
  refine ⟨h,?_⟩
  by_cases m : c j≤label k x
  · exact ⟨j,by simp [cutoff,value,z,m]⟩
  exact ⟨i,by simp [cutoff,value,z,Ne.symm gap];omega⟩

theorem separation (k n : Nat) (a : 2≤n) (b : n≤k+1) :
    ∃ t : Tree Nat n,cover (risky k) (block k) (accurate (cutoff k) t) ∧
      (∀ c : Fin n → Nat,¬cover (risky k) (block k) (accurate (cutoff k) (linear c))) ∧
      ∀ x y,∃ z,accurate (cutoff k) t x z ∧ accurate (cutoff k) t y z := by
  obtain ⟨t,h⟩ := (online k n).mpr b
  exact ⟨t,h,fixedFails k n a,by rw [packet];exact ambiguity a _⟩
end ThresholdMenu
