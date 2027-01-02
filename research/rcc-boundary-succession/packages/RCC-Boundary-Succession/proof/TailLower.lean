import Rivals
namespace Depth
open ReadGame Inverse Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h r m t o : Nat} {x y : W} {T : List W}

-- t counts center-truth replies, o the subset of those on outside tests.
-- l x counts the center lies spent on unanimous challenger replies.
theorem sustain {k : Nat} (u : t≤b+r+1) (v : o+k*r≤b) :
    k*t+o<(k+1)*(b+1) := by
  have e := Nat.mul_le_mul_left k u
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at e
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one];omega

theorem stalled (p : peers C x y T) (w : win C b m s l h)
    (clock : m+t+l x=2*b+h+1+r) (live : l x≤b)
    (age : t≤b+r+1) (spent : o+T.length*r≤b)
    (mass : total l y T≤T.length*t+o)
    (a : count s (mixed C x y T)+o+T.length*r≤h+b)
    (d : count s (away C x y T)+o+T.length*r+l x≤h+2*b) :
    False := by
  classical
  induction m generalizing s l h o t with
  | zero =>
    obtain ⟨j,q,u⟩ := survives l b (Nat.lt_of_le_of_lt mass (sustain age spent))
    exact p.2 j q (w _ _ live u)
  | succ m ih =>
    obtain ⟨j,q,u⟩ := survives l b (Nat.lt_of_le_of_lt mass (sustain age spent))
    have bound := (noConfusion C w x j (p.2 j q) live u).2
    have step : t+1≤b+r+1 := by omega
    rw [win] at w
    obtain ⟨i,f,g,resp,erase⟩ := w.resolve_left (fun k => p.2 _ q (k _ _ live u))
    rw [cut g _] at a d
    have keep : bump C l i (C.read i x) x=l x := by simp [bump,miss]
    by_cases e : away C x y T i
    · rw [hit e] at d
      by_cases z : (∀ w ∈ y::T, C.read i w=C.read i y) ∧ l x<b
      · have l1 : bump C l i (C.read i y) x=l x+1 := by
          simp [bump,miss,e y (by simp)]
        have t1 := zeroCharge C (C.read i y) z.1
        exact ih (resp (C.read i y)) (t:=t) (o:=o) (by omega) (by omega) age spent
          (by rw [updateTotal,t1];omega) (by omega) (by omega)
      have inc := fullCharge C (C.read i x) (fun y h => Ne.symm (e y h))
      have a1 : count f (mixed C x y T)+o+T.length*r+1≤h+b := by
        by_cases a' : mixed C x y T i
        · rw [hit a'] at a;omega
        have all : ∀ w ∈ y::T, C.read i w=C.read i y :=
          Classical.byContradiction fun j => a' ⟨e,j⟩
        have endL : ¬l x<b := fun j => z ⟨all,j⟩
        have sm : count f (mixed C x y T)≤count f (away C x y T) := by
          apply Geometry.weightLE
          intro k
          by_cases m1 : mixed C x y T k
          · rw [hit m1,hit m1.1];omega
          rw [fail m1];omega
        omega
      by_cases holes : 0<h
      · exact ih (erase holes) (t:=t) (o:=o) (by omega) live age spent mass (by omega) (by omega)
      exact ih (resp (C.read i x)) (t:=t+1) (o:=o+1) (by omega) (by omega) step (by omega)
        (by rw [updateTotal,inc,Nat.mul_succ];omega) (by omega) (by omega)
    have pair : ∃ z ∈ y::T, C.read i z=C.read i x := by
      apply Classical.byContradiction
      intro no
      exact e fun z h k => no ⟨z,h,k.symm⟩
    have low := hitCharge C _ pair
    exact ih (resp (C.read i x)) (t:=t+1) (o:=o) (by omega) (by omega) step spent
      (by rw [updateTotal,Nat.mul_succ];omega) (by omega) (by omega)

theorem necessary (w : can C s b h (2*b+h+1+r)) : stars C s b h r := by
  intro x y T p v
  by_cases e : h+b<count s (mixed C x y T)+T.length*r
  · exact .inl e
  right
  apply Nat.lt_of_not_ge
  intro z
  have mass : total (fun _ : W => 0) y T=0 := by
    change weight (fun _ : W => 0) (y::T)=0
    rw [constant _ _ 0 (fun _ _ => rfl),Nat.mul_zero]
  exact stalled C p w (r:=r) (t:=0) (o:=0) (by simp) (Nat.zero_le _) (by omega)
    (by omega) (by simp [mass]) (by omega) (by omega)
end Depth
