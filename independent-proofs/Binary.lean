import Reduction
import RCCRounds
namespace RCC14.Binary
open RCC.Battery

def tri : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + tri n

theorem formula (n : Nat) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

abbrev Edge (m : Nat) := {p : Fin m × Fin m // p.1 ≤ p.2}

def pairs : (m : Nat) → Fin (tri m) → Edge m
  | 0,i => Fin.elim0 i
  | n+1,i =>
    if e : i.val < n+1 then ⟨(0,⟨i.val,e⟩),by simp⟩ else
    let p := pairs n ⟨i.val-(n+1),by have h : i.val < n+1+tri n := i.isLt;omega⟩
    ⟨(p.val.1.succ,p.val.2.succ),by simpa using p.property⟩

theorem onto {n : Nat} (x y : Fin n) (le : x ≤ y) :
    ∃ i, pairs n i = ⟨(x,y),le⟩ := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    cases x using Fin.cases with
    | zero =>
      refine ⟨⟨y.val,by rw [tri];omega⟩,?_⟩
      rw [pairs,dif_pos (show y.val < n+1 from y.isLt)]
    | succ x =>
      cases y using Fin.cases with
      | zero => change x.val+1 ≤ 0 at le; omega
      | succ y =>
        obtain ⟨i,eq⟩ := ih x y (by simpa using le)
        refine ⟨⟨n+1+i.val,by rw [tri];omega⟩,?_⟩
        rw [pairs,dif_neg (by simp)]
        have e : (⟨n+1+i.val-(n+1),by omega⟩ : Fin (tri n)) = i := Fin.ext (by dsimp;omega)
        simp [e,eq]

theorem inject {n : Nat} (i j : Fin (tri n)) (e : pairs n i = pairs n j) : i = j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [pairs,pairs] at e
    split at e <;> split at e
    · simp at e; exact Fin.ext e
    · simp at e;have := congrArg Fin.val e.1;simp at this
    · simp at e;have := congrArg Fin.val e.1;simp at this
    · simp at e
      rename_i a b
      have sz := i.isLt
      have tz := j.isLt
      change i.val < n+1+tri n at sz;change j.val < n+1+tri n at tz
      have q := ih ⟨i.val-(n+1),by omega⟩ ⟨j.val-(n+1),by omega⟩ (Subtype.ext (Prod.ext e.1 e.2))
      have := congrArg Fin.val q
      dsimp at this
      omega

private theorem bitBlock {m} (x y : Fin m) :
    Block (fun z => decide (z = x ∨ z = y)) x y := by
  intro z; simp

def family (m : Nat) (i : Fin (tri m)) (z : Fin m) :=
  decide (z = (pairs m i).val.1 ∨ z = (pairs m i).val.2)

theorem upper (m : Nat) : Universal (family m) := by
  apply (originalFive _).mpr
  intro a b
  rcases Fin.le_total a b with e|e
  · obtain ⟨i,q⟩ := onto a b e
    refine ⟨i,?_⟩
    unfold family
    rw [q]; exact bitBlock _ _
  · obtain ⟨i,q⟩ := onto b a e
    refine ⟨i,?_⟩
    intro z
    simp [family,q,Or.comm]

private theorem spare {m} (big : 5 ≤ m) (x y z t : Fin m) :
    ∃ w : Fin m, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ≠ t := by
  apply Classical.byContradiction
  intro no
  have h (k : Nat) (le : k < m) : k = x.val ∨ k = y.val ∨ k = z.val ∨ k = t.val := by
    apply Classical.byContradiction
    intro neg
    exact no ⟨⟨k,le⟩,fun a => neg (.inl (congrArg Fin.val a)), fun a => neg (.inr (.inl (congrArg Fin.val a))), fun a => neg (.inr (.inr (.inl (congrArg Fin.val a)))),fun a => neg (.inr (.inr (.inr (congrArg Fin.val a))))⟩
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  omega

theorem unique {m} (big : 5 ≤ m) (f : Fin m → Bool) (a b : Edge m)
    (x : Block f a.val.1 a.val.2) (y : Block f b.val.1 b.val.2) : a = b := by
  obtain ⟨w,l,r,s,t⟩ := spare big a.val.1 a.val.2 b.val.1 b.val.2
  have p : f w ≠ f a.val.1 := fun e => ((x w).mp e).elim l r
  have q : f w ≠ f b.val.1 := fun e => ((y w).mp e).elim s t
  have eq : f a.val.1 = f b.val.1 := by
    cases h : f w <;> cases i : f a.val.1 <;> cases j : f b.val.1 <;> first | rfl | exact False.elim (p (h.trans i.symm)) | exact False.elim (q (h.trans j.symm))
  have same (z) := (x z).symm.trans ((iff_of_eq (congrArg (fun bit => f z = bit) eq)).trans (y z))
  have l1 := (same _).mp (.inl rfl)
  have l2 := (same _).mp (.inr rfl)
  have r1 := (same _).mpr (.inl rfl)
  have r2 := (same _).mpr (.inr rfl)
  have ha := a.property
  have hb := b.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem lower {m q} (big : 5 ≤ m) (p : Fin q → Fin m → Bool)
    (ok : Universal p) : tri m ≤ q := by
  have h := (originalFive p).mp ok
  let pick := fun i => Classical.choose (h (pairs m i).val.1 (pairs m i).val.2)
  have works (i) : Block (p (pick i)) (pairs m i).val.1 (pairs m i).val.2 :=
    Classical.choose_spec (h _ _)
  apply injectionSize _ _ pick
  intro i j eq
  have a := works i
  rw [eq] at a
  exact inject i j (unique big _ _ _ a (works j))
end RCC14.Binary

#print axioms RCC14.Binary.formula
#print axioms RCC14.Binary.onto
#print axioms RCC14.Binary.inject
#print axioms RCC14.Binary.upper
#print axioms RCC14.Binary.unique
#print axioms RCC14.Binary.lower
