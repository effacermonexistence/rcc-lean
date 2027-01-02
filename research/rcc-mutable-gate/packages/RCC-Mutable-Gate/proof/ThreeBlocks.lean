import Separation
namespace Nine.Sep
open Nine.ISEI
variable {A : Type} [DecidableEq A] {p q : Nat} {x y : Nat → A}

theorem threeResidues (i p q : Nat) (hi : i<q) (l : 0<p) (h : p<q) (ne : p+p≠q) :
    i ≠ (i+p)%q ∧ (i+p)%q ≠ (i+p+p)%q ∧ i≠(i+p+p)%q := by
  have cases1 (v : Nat) (b : v<q+q) : v%q=v ∨ v%q+q=v := by
    by_cases lt : v<q
    · exact Or.inl (Nat.mod_eq_of_lt lt)
    right
    rw [Nat.mod_eq_sub_mod (by omega : v≥q),Nat.mod_eq_of_lt (by omega : v-q<q)];omega
  have a := cases1 (i+p) (by omega)
  have b : (i+p+p)%q=i+p+p ∨ (i+p+p)%q+q=i+p+p ∨ (i+p+p)%q+q+q=i+p+p := by
    by_cases lt : i+p+p<q
    · exact Or.inl (Nat.mod_eq_of_lt lt)
    rw [Nat.mod_eq_sub_mod (by omega : i+p+p≥q)]
    have k := cases1 (i+p+p-q) (by omega)
    omega
  generalize (i+p)%q = u at *
  generalize (i+p+p)%q = v at *
  rcases a with a|a <;> rcases b with b|b|b <;> omega

theorem tripleBlocks (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (le : p≤q) (diff : x≠y) : 3≤dist x y (q+q+q) := by
  apply Nat.le_of_not_gt
  intro small
  have one := pairBlocks px qy hp le diff
  have two := pairBlocks (translate px q) (translate qy q) hp le
    (shiftedNe px qy hp (by omega) diff q)
  have a := join x y q (q+q)
  rw [←Nat.add_assoc] at a
  have b := join x y (q+q) q
  have early := clean x y (by omega : dist x y q=0)
  have late := clean (skip x (q+q)) (skip y (q+q))
    (by omega : dist (skip x (q+q)) (skip y (q+q)) q=0)
  have middle : dist (skip x q) (skip y q) q<3 := by
    have := join x y q q
    omega
  have per2 : repeats x (q+q) := by
    have e : skip x (q+q) = x := by
      apply block (translate px _) px hp
      intro i k
      have r := late i (by omega)
      unfold skip at r ⊢
      rw [r,←Nat.add_assoc,qy,qy,early i (by omega)]
    exact congrFun e
  have non : ¬repeats x q := fun e => diff (block e qy (by omega) early)
  have notTwice : p+p≠q := by
    intro e;apply non;intro i;rw [←e,←Nat.add_assoc,px,px]
  have less : p<q := Nat.lt_of_le_of_ne le (fun eq => non (eq ▸ px))
  let bad := fun i => x (i+q)≠x i
  have existsBad : ∃ i, i<q ∧ bad i := by
    apply Classical.byContradiction
    intro none
    apply non
    exact congrFun (block (translate px q) px hp (fun i h =>
      Classical.byContradiction (fun d => none ⟨i,by omega,d⟩)))
  obtain ⟨i,l,k⟩ := existsBad
  have go (j) (u : bad j) : bad (j+p) := by
    unfold bad;rw [Nat.add_right_comm,px,px];exact u
  have wraps (j) : bad (j+q) ↔ bad j := by
    unfold bad
    rw [Nat.add_assoc,per2,ne_comm]
  have wrap (j) (u : bad j) : bad (j%q) :=
    (show bad (j%q) = bad j from modulo (x:=bad) (p:=q)
      (fun i => propext (wraps i)) j).symm ▸ u
  have mid (j) (h : j<q) (u : bad j) : skip x q j ≠ skip y q j := by
    unfold skip;rw [qy,←early j h];exact u
  have u : 0<q := by omega
  obtain ⟨e,f,g⟩ := threeResidues i p q l hp less notTwice
  exact Nat.not_le_of_gt middle (triple l (Nat.mod_lt _ u) (Nat.mod_lt _ u)
    e f g (mid i l k) (mid _ (Nat.mod_lt _ u) (wrap _ (go _ k)))
      (mid _ (Nat.mod_lt _ u) (wrap _ (go _ (go _ k)))))

-- Partition any k≥2 into 2s and 3s; offsets preserve inequality.
theorem kBlocks (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (le : p≤q) (diff : x≠y) (k : Nat) (h : 2≤k) :
    k≤dist x y (k*q) := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases l : k=2
    · subst k;rw [Nat.two_mul];exact pairBlocks px qy hp le diff
    by_cases m : k=3
    · subst k;rw [show 3*q=q+q+q by omega];exact tripleBlocks px qy hp le diff
    have a := pairBlocks px qy hp le diff
    have b := ih (k-2) (by omega) (translate px (q+q)) (translate qy (q+q))
      (shiftedNe px qy hp (by omega) diff _) (by omega)
    rw [show k*q=q+q+(k-2)*q by rw [←Nat.two_mul,←Nat.add_mul];congr 1;omega,join]
    omega

theorem separate (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (hq : 0<q) (diff : x≠y) {k n : Nat} (h : 2≤k)
    (a : k*p≤n) (b : k*q≤n) : k≤dist x y n := by
  rcases Nat.le_total p q with l|l
  · exact Nat.le_trans (kBlocks px qy hp l diff k h) (mono _ _ b)
  rw [sym]
  exact Nat.le_trans (kBlocks qy px hq l (Ne.symm diff) k h) (mono _ _ a)
end Nine.Sep
