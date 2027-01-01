import Policy
namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]
variable (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h m : Nat}

-- Along the truthful x-path at most one of y,z incurs a mismatch per step.
def fork :=
  ∃ x y z, C.value x≠C.value y ∧ C.value x≠C.value z ∧
    ∀ i, C.read i x=C.read i y ∨ C.read i x=C.read i z

theorem lower (x y z : W) (p : C.value x≠C.value y) (q : C.value x≠C.value z)
    (branch : ∀ i, C.read i x=C.read i y ∨ C.read i x=C.read i z)
    (w : win C b m s l h) (zero : l x=0) (small : l y+l z≤2*b+1) :
    3*b+2+h≤m+l y+l z := by
  induction m generalizing s l with
  | zero =>
    have a : l y>b := Nat.lt_of_not_ge fun a => p (w x y (by omega) a)
    have b' : l z>b := Nat.lt_of_not_ge fun a => q (w x z (by omega) a)
    omega
  | succ m ih =>
    by_cases atLimit : l y+l z=2*b+1
    · by_cases a : l y≤b
      · have := (noConfusion C w x y p (by omega) a).2
        omega
      have := (noConfusion C w x z q (by omega) (by omega)).2
      omega
    rw [win] at w
    rcases w with closed|⟨i,t,_,step,_⟩
    · have a : l y>b := Nat.lt_of_not_ge fun a => p (closed x y (by omega) a)
      have b' : l z>b := Nat.lt_of_not_ge fun a => q (closed x z (by omega) a)
      omega
    have bound : bump C l i (C.read i x) y + bump C l i (C.read i x) z ≤ l y+l z+1 := by
      unfold bump miss
      rcases branch i with r|r <;> simp only [r, ↓reduceIte] <;> split <;> omega
    have := ih (step (C.read i x)) (by simp [bump,miss,zero]) (by omega)
    omega

theorem forkBound (f : fork C) (w : can C s b h m) : 3*b+2+h≤m := by
  obtain ⟨x,y,z,p,q,d⟩ := f
  exact lower C x y z p q d w rfl (by simp)

theorem sharp (n : thin C s 0) (f : fork C) (b h m : Nat) :
    can C s b h m ↔ enough C s b h ∧ 3*b+2+h≤m := by
  constructor
  · exact fun w => ⟨necessity C w,forkBound C f w⟩
  rintro ⟨d,r⟩
  exact (budgetIff C n (by omega)).mpr d

end ReadGame
