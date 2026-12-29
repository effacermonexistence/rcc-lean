import MemoryFloor
import Opponent
namespace DriftGuard.Floor
def sites (n : Nat) := List.finRange n
theorem listed {n} (i : Fin n) : i∈sites n := by
  simp [sites,List.finRange,List.mem_ofFn]
theorem number {i j n : Nat} (x : i<2^n) (y : j<2^n)
    (a : ∀ t,t<n → i.testBit t=j.testBit t) : i=j := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases q : t<n
  · exact a t q
  have m := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt q)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x m),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y m)]

theorem positiveAt {I : Type} {A : Mask I} {i : I} {xs : List I}
    (h : i∈xs) (a : A i=true) : 0<card xs A := by
  unfold card
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    rw [mass]
    rcases List.mem_cons.mp h with rfl|k
    · simp [a,ones];omega
    have := ih k;omega

def select {n} (i : Fin (2^n-1)) : Bit (sites n) := by
  let A : Mask (Fin n) := fun j => (i.val+1).testBit j.val
  refine ⟨A,?_⟩
  apply Classical.byContradiction
  intro no
  have l : ∀ j,j<n → (i.val+1).testBit j=Nat.testBit 0 j := by
    intro j h
    have z : A ⟨j,h⟩≠true := fun e => no (positiveAt (listed _) e)
    change (i.val+1).testBit j≠true at z
    simp [Bool.eq_false_iff.mpr z]
  have z := i.isLt
  have := number (n:=n) (i:=i.val+1) (j:=0) (by omega) (by omega) l
  omega

theorem selectEq {n} (i j : Fin (2^n-1)) (e : select i=select j) : i=j := by
  have b (k) (h : k<n) : (i.val+1).testBit k=(j.val+1).testBit k :=
    congrFun (congrArg Subtype.val e) ⟨k,h⟩
  have := number (n:=n) (i:=i.val+1) (j:=j.val+1) (by omega) (by omega) b
  exact Fin.ext (by omega)

def setAt {n : Nat} (x : Fin (2^(2^n-1))) : Bit (sites n) → Prop :=
  fun b => ∃ i : Fin (2^n-1),select i=b ∧ x.val.testBit i.val=true

theorem setAtEq {n} (x y : Fin (2^(2^n-1))) (e : setAt x=setAt y) : x=y := by
  apply Fin.ext;apply number x.isLt y.isLt
  intro t l
  let i : Fin (2^n-1) := ⟨t,l⟩
  have k (z : Fin (2^(2^n-1))) : setAt z (select i) ↔ z.val.testBit t=true := by
    constructor
    · rintro ⟨u,v,w⟩
      rw [selectEq _ _ v] at w;exact w
    intro w;exact ⟨i,rfl,w⟩
  have q := (k x).symm.trans ((congrFun e (select i)).to_iff.trans (k y))
  cases a : x.val.testBit t <;> cases b : y.val.testBit t <;> simp [a,b] at q ⊢

theorem finiteCode {m n : Nat} (f : Fin m → Fin n)
    (u : ∀ i j,f i=f j → i=j) : m≤n := by
  classical
  apply Nat.le_of_not_gt
  intro h
  let g := fun y => if s : ∃ i,f i=y then (s.choose).val else 0
  obtain ⟨i,b⟩ := Drift.spare (d:=n) (l:=(sites n).map g) (by simp [sites])
  let j : Fin m := ⟨i.val,by omega⟩
  apply b
  refine List.mem_map.mpr ⟨f j,listed _,?_⟩
  have s : ∃ z,f z=f j := ⟨j,rfl⟩
  unfold g;rw [dif_pos s,u _ _ s.choose_spec]

open Continuation
-- Exact summaries only for nonempty families under this polynomial budget.
def small (n) (P : Worlds (Fin n)) :=
  (∃ x,P x) ∧ permits (sites n) P all (n*(n+1))
theorem memory (n b : Nat) (encode : Worlds (Fin n) → Fin (2^b))
    (exact : ∀ P Q,small n P → small n Q → encode P=encode Q → tests (sites n) P Q) :
    2^n-1≤b := by
  let samples := fun x : Fin (2^(2^n-1)) => language (sites n) (setAt x)
  have low (x) : small n (samples x) := by
    refine ⟨⟨nilV,.inl rfl⟩,?_⟩
    simpa [sites] using boundedLanguage (sites n) (setAt x)
  have bounded : 2^(2^n-1) ≤ 2^b := by
    apply finiteCode (fun x => encode (samples x))
    intro x y eq
    apply setAtEq
    funext A;apply propext
    have h (i j : Fin (2^(2^n-1))) (u : encode (samples i)=encode (samples j)) :
        setAt i A → setAt j A := by
      intro p
      apply Classical.byContradiction
      intro l
      exact (futureBit _ listed _ A).mp
        (exact _ _ (low i) (low j) u _ _ ((futureBit _ listed _ A).mpr l)) p
    exact ⟨h _ _ eq,h _ _ eq.symm⟩
  apply Nat.le_of_not_gt
  intro l
  have u := Nat.pow_le_pow_right (n:=2) (by decide) (show b+1 ≤ 2^n-1 from l)
  rw [Nat.pow_succ] at u
  have k : 0<2^b := Nat.pow_pos (by decide)
  omega
end DriftGuard.Floor
