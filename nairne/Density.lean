import Base
namespace Oxford
theorem density {b e x : S} (r : Run b e x) (B k N H : Nat)
    (hk : 0<k) (room : 2*(2^(k+k)*H) ≤ N) (s phase : S)
    (sch : ∀ i, i<N → phase i < H)
    (same : ∀ i j, i<j → j<N → phase i = phase j → atEq b (s i) (s j) (B*k))
    (distinct : ∀ i j, i<j → j<N → x (s i) ≠ x (s j))
    (small : ∀ i, i<N → x (s i) < 2^(B*k))
    (stride : ∀ i, s (i+1) = s i + B*k) :
    N*k ≤ 2*(B*count e (s 0) (N*(B*k))) := by
  let Z := 2^(k+k)
  let cap := Z*H
  let bill := fun i => B*count e (s 0) (i*(B*k))
  let fee := fun i => B*count e (s i) (B*k)
  have pos (i : Nat) : s i = s 0 + i*(B*k) := by
    induction i with
    | zero => simp
    | succ i ih => rw [stride,ih,Nat.succ_mul,Nat.add_assoc]
  have add (i : Nat) : bill (i+1) = bill i + fee i := by
    unfold bill fee;rw [Nat.succ_mul,addCount,Nat.mul_add,←pos i]
  have inc (i j : Nat) (a : i≤j) : bill i ≤ bill j := by
    induction a with
    | refl => exact Nat.le_refl _
    | @step n _ ih => rw [add];omega
  let code := fun i => zip e B (s i) k
  have bound (i : Nat) (hi : fee i ≤ k) : code i < Z :=
    Nat.lt_of_lt_of_le (zipBound r.bit B (s i) k) (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hi k))
  let f := fun i => if fee i ≤ k then pair Z (code i) (phase i)
                    else cap + bill i/k
  have low (i : Nat) (hi : i<N) (a : fee i ≤ k) : f i < cap := by
    unfold f;rw [if_pos a]; exact pairLt (bound i a) (sch i hi)
  have high (i : Nat) (a : ¬ fee i ≤ k) : f i = cap+bill i/k := by simp [f,a]
  have inj (i j : Nat) (h : i<j) (hj : j<N) : f i ≠ f j := by
    have hi : i<N := by omega
    by_cases a : fee i ≤ k
    · by_cases c : fee j ≤ k
      · intro eq
        unfold f at eq;rw [if_pos a,if_pos c] at eq
        obtain ⟨p,q⟩ := pairInj (bound i a) (bound j c) eq
        have w := same i j h hj q
        have v : atEq e (s i) (s j) (B*k) := zipInj r.bit p
        have flip {f : S} (g : atEq f (s i) (s j) (B*k)) : atEq f (s j) (s i) (B*k) :=
          fun n hn => (g n hn).symm
        have d := liftBits r _ _ _ w v
        have u := liftBits r _ _ _ (flip w) (flip v)
        have := distinct i j h hj
        rcases Nat.lt_or_gt_of_ne this with lh|lh
        · have := Nat.le_of_dvd (by omega) u; have := small j hj;omega
        · have := Nat.le_of_dvd (by omega) d; have := small i hi;omega
      · rw [high j c];exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (low i hi a) (Nat.le_add_right _ _))
    · rw [high i a]
      by_cases c : fee j ≤ k
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (low j hj c) (Nat.le_add_right _ _))
      · rw [high j c]
        have t := inc (i+1) j h
        rw [add] at t
        have q : bill i/k+1 ≤ bill j/k := by
          apply (Nat.le_div_iff_mul_le hk).mpr
          rw [Nat.succ_mul]
          have := Nat.div_mul_le_self (bill i) k;omega
        omega
  have budget : N ≤ cap + bill N/k := by
    apply Classical.byContradiction;intro ne
    have q (i : Nat) (hi : i<N) : f i < cap + bill N/k := by
      by_cases a : fee i ≤ k
      · exact Nat.lt_of_lt_of_le (low i hi a) (Nat.le_add_right _ _)
      · rw [high i a]
        have t := inc (i+1) N hi
        rw [add] at t
        have g : bill i/k+1 ≤ bill N/k := by
          apply (Nat.le_div_iff_mul_le hk).mpr
          rw [Nat.succ_mul]
          have := Nat.div_mul_le_self (bill i) k;omega
        omega
    obtain ⟨i,h,g⟩ := pigeon N f (fun i hi => Nat.lt_trans (q i hi) (by omega)) inj (cap+bill N/k) (by omega)
    have := q i h;omega
  change 2*cap ≤ N at room
  have a := Nat.mul_le_mul_right k (show N ≤ 2*(bill N/k) by omega)
  rw [Nat.mul_assoc] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _))
