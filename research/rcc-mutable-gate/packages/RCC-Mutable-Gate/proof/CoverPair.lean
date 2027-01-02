import Three
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h t m : Nat}

def outsideBoth (x y z : W) (i : I) :=
  if C.read i x=C.read i y ∨ C.read i x=C.read i z then 0 else 1

def escape (s : List I) (h : Nat) :=
  ∀ x y z, opposed C x y → opposed C x z → y≠z → h<weight (outsideBoth C x y z) s

-- Erase only unsupported columns. Else charge at most one opponent
-- while telling the central truth, then use the live-pair obstruction.
theorem erasedLower (x y z : W) (p : opposed C x y) (q : opposed C x z)
    (w : win C b m s l h) (zero : l x=0) (small : l y+l z≤2*b+1)
    (bad : weight (outsideBoth C x y z) s≤h) : 3*b+2+h≤m+l y+l z := by
  induction m generalizing s l h with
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
    rcases w with closed|⟨i,u,r,step,drop⟩
    · have a : l y>b := Nat.lt_of_not_ge fun a => p (closed x y (by omega) a)
      have b' : l z>b := Nat.lt_of_not_ge fun a => q (closed x z (by omega) a)
      omega
    rw [weightPerm _ r, weight] at bad
    by_cases agree : C.read i x=C.read i y ∨ C.read i x=C.read i z
    · have bound : bump C l i (C.read i x) y + bump C l i (C.read i x) z ≤ l y+l z+1 := by
        unfold bump miss
        rcases agree with e|e <;> simp only [e, ↓reduceIte] <;> split <;> omega
      have := ih (step (C.read i x)) (by simp [bump,miss,zero]) (by omega) (by omega)
      omega
    rw [outsideBoth,if_neg agree] at bad
    have := ih (drop (by omega)) zero small (by omega)
    omega

theorem necessaryEscape (w : can C s b h (3*b+h+1)) : escape C s h := by
  intro x y z p q _
  apply Nat.lt_of_not_ge
  intro bad
  have k := erasedLower C x y z p q w rfl (by simp) bad
  omega

def distinctAt (s : List I) :=
  ∀ x y, C.value x=C.value y → x≠y → ∀ i ∈ s, C.read i x≠C.read i y

theorem unpack (v : thin C s 0) : distinctAt C s := by
  intro x y e ne j mem same
  obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp mem
  have p : (a++j::d).Perm (j::(a++d)) := List.perm_middle
  have k := v x y e ne
  rw [permutation C x y p,p.length_eq,List.length_cons,dist,miss,if_pos same] at k
  have := lengthCap C x y (a++d)
  omega

omit [DecidableEq Y] in
theorem otherLabel {x y z : W} (p : opposed C x y) (q : opposed C x z) :
    C.value y=C.value z := by
  unfold opposed at p q
  cases a : C.value x <;> cases b : C.value y <;> cases c : C.value z <;>
    simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true]

theorem sumIdentity (v : distinctAt C s) (x y z : W) (p : opposed C x y)
    (q : opposed C x z) (ne : y≠z) :
    weight (outsideBoth C x y z) s + s.length=dist C x y s+dist C x z s := by
  induction s with
  | nil => rfl
  | cons i u ih =>
    have k := ih (fun a b e t j m => v a b e t j (by simp [m]))
    have d := v y z (otherLabel C p q) ne i (by simp)
    have a : outsideBoth C x y z i+1=
        miss (C.read i x) (C.read i y)+miss (C.read i x) (C.read i z) := by
      by_cases r : C.read i x=C.read i y
      · simp [outsideBoth,r,miss,d]
      by_cases j : C.read i x=C.read i z <;> simp [outsideBoth,miss,r,j,d.symm]
    rw [weight,List.length_cons,dist,dist]
    omega
end Inverse
