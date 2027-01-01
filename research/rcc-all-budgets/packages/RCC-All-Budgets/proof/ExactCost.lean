import Star
namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h m : Nat}

-- Attack the deadline, not soundness. Preserve two challengers as long
-- as possible. If the center differs from both, either erase the site,
-- or answer as both challengers and spend a lie against the center.
theorem counter (x y z : W) (a : opposed C x y) (e : opposed C x z)
    (w : win C b m s l h) (live : l x≤b) (notYet : l y+l z≤2*b+1)
    (red : weight (rainbow C x y z) s≤h)
    (blue : weight (outsideBoth C x y z) s+l x≤b+h) :
    3*b+h+2≤m+l x+l y+l z := by
  induction m generalizing s l h with
  | zero =>
    have u : l y>b := Nat.lt_of_not_ge fun j => a (w x y live j)
    have v : l z>b := Nat.lt_of_not_ge fun j => e (w x z live j)
    omega
  | succ m ih =>
    by_cases stop : l y+l z=2*b+1
    · by_cases u : l y≤b
      · have := (noConfusion C w x y a live u).2;omega
      have := (noConfusion C w x z e live (by omega)).2;omega
    rw [win] at w
    rcases w with p|⟨i,t,g,k,r⟩
    · have u : l y>b := Nat.lt_of_not_ge fun j => a (p x y live j)
      have v : l z>b := Nat.lt_of_not_ge fun j => e (p x z live j)
      omega
    rw [weightPerm _ g,weight] at red blue
    by_cases same : C.read i x=C.read i y ∨ C.read i x=C.read i z
    · have bound : bump C l i (C.read i x) y + bump C l i (C.read i x) z ≤ l y+l z+1 := by
        unfold bump miss
        rcases same with q|q <;> simp only [q, ↓reduceIte] <;> split <;> omega
      have stay : bump C l i (C.read i x) x=l x := by simp [bump,miss]
      have := ih (k (C.read i x)) (by omega) (by omega) (by omega) (by omega)
      omega
    have d : outsideBoth C x y z i=1 := if_neg same
    by_cases u : C.read i y=C.read i z ∧ l x<b
    · have uy : bump C l i (C.read i y) y=l y := by simp [bump,miss]
      have uz : bump C l i (C.read i y) z=l z := by simp [bump,miss,u.1]
      have ux : bump C l i (C.read i y) x=l x+1 := by
        simp [bump,miss,show C.read i x≠C.read i y from fun p => same (.inl p)]
      have := ih (k (C.read i y)) (by omega) (by omega) (by omega) (by omega)
      omega
    by_cases p : C.read i y=C.read i z
    · have kx : ¬l x<b := fun j => u ⟨p,j⟩
      have eq : l x=b := by omega
      have sub (u : List I) : weight (rainbow C x y z) u ≤ weight (outsideBoth C x y z) u := by
        apply Geometry.weightLE
        intro j; unfold rainbow;split <;> omega
      have := sub t
      have := ih (r (by omega)) live notYet (by omega) (by omega)
      omega
    have : rainbow C x y z i=1 := by rw [rainbow,if_neg p,d]
    have := ih (r (by omega)) live notYet (by omega) (by omega)
    omega

theorem forced (w : can C s b h (3*b+h+1)) : robust C s b h := by
  intro x y z a e _
  by_cases v : h<weight (rainbow C x y z) s
  · exact .inl v
  right
  apply Nat.lt_of_not_ge
  intro no
  have := counter C x y z a e w (Nat.zero_le _) (by simp) (by omega) (by simpa)
  omega

theorem exactCost (v : sparse C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧ robust C s b h :=
  ⟨fun w => ⟨necessity C w,forced C w⟩,fun k =>
     finish C (init C ((sameCondition C s).mp v) k.1 k.2) pos (by omega)⟩

theorem endpoint (v : sparse C s 0) (pos : 0<b) (d : enough C s b h) :
    (can C s b h (3*b+h+2) ∧ ¬can C s b h (3*b+h+1)) ↔ ¬robust C s b h := by
  have w : can C s b h (3*b+h+2) := (tripleLaw C v (by omega)).mpr d
  rw [exactCost C v pos]
  simp [w,d]
end Triangular
