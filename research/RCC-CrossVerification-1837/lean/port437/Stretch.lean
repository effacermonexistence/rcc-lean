module
public import Bridge
public import RunBound
@[expose] public section
namespace Cross.Stretch
open Cross.Run
open Cross.Stream (pack bounded src liftPath letter prefixRank tree)
open RCC16 (Mono Gap tiny factorC)
open RCC18.Time (smooth inc)
open RCC18.Raw (Timely Sent recordAt distinctRecords)
open RCC17 (Path)
variable {g : Nat → Nat} {a H : Nat}

theorem priceEq (flat : ∀ i, a≤i → i≤H → g i=g a)
    {i} (l : a≤i) (u : i≤H) : price g H i=price g H a := by
  simp [price,flat _ l u]

theorem interval (mo : Mono (smooth g)) (flat : ∀ i, a≤i → i≤H → g i=g a)
    (A : Nat) (sep : Gap A) (i : Nat) (l : a≤i) (u : i≤H) :
    price g H a * (H-i) ≤ 6*factorC A*F g H i + price g H a*((tiny A+3)*U g H a) := by
  suffices t : ∀ fuel j : Nat, a≤j → j≤H → H≤j+fuel →
      price g H a * (H-j) ≤ 6*factorC A*F g H j + price g H a*((tiny A+3)*U g H a) from
    t H i l u (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro j _ _ f;rw [Nat.sub_eq_zero_of_le (show H≤j by omega),Nat.mul_zero];exact Nat.zero_le _
  | succ m ih =>
    intro j p v f
    obtain ⟨n,pn,b,c⟩ := bulk mo A sep j H
    have eq := priceEq flat p v
    by_cases y : j+n≤H
    · have q := c y (fun r le => (flat (j+r) (by omega) (by omega)).trans (flat _ p v).symm)
      rw [eq] at q
      have t := ih (j+n) (by omega) y (by omega)
      rw [show H-j=n+(H-(j+n)) by omega,Nat.mul_add]
      omega
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_left
    have r : 0<U g H a := RCC18.Raw.live ..
    rcases b with b|b
    · have := Nat.le_mul_of_pos_right (tiny A+3) r;omega
    have h := Nat.mul_le_mul_right (U g H j) (envelope mo v).2
    rw [eq,Nat.mul_assoc] at h
    have h' := Nat.le_trans h (Nat.mul_le_mul_left 3 (down mo p v))
    have q := Nat.mul_le_mul_right (U g H a) (envelope mo (Nat.le_trans p v)).1
    have z := Nat.le_trans h' (Nat.mul_le_mul_left 3 q)
    rw [Nat.mul_left_comm 3] at z
    have m := Nat.le_of_mul_le_mul_left z (show 0<price g H a from Nat.two_pow_pos _)
    have t := Nat.le_mul_of_pos_right n pn
    rw [Nat.add_mul];omega

theorem localCost (mo : Mono (smooth g)) (l : a≤H) (flat : ∀ i, a≤i → i≤H → g i=g a)
    (A : Nat) (sep : Gap A) :
    H-a ≤ (6*factorC A+(tiny A+3))*U g H a := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<price g H a from Nat.two_pow_pos _)
  apply Nat.le_trans (interval mo flat A sep a (Nat.le_refl _) l)
  rw [Nat.add_mul (6*factorC A),Nat.mul_add]
  apply Nat.add_le_add_right
  unfold F; rw [Nat.mul_left_comm (price g H a)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (envelope mo l).1)

theorem radius {k L : Nat} (e : Path → Fin k) (s : Path → Sent (inc (smooth g)))
    (t : Timely id e s H) (l : a≤H)
    (short : ∀ x y, (∀ i,i<a+L → x i=y i) → recordAt e s a x=recordAt e s a y) :
    U g H a ≤ src.n a (a+L) := by
  have q := distinctRecords (fun x => ⟨x,rfl⟩) e s t (H-a) a (by omega) RCC17.blank
  apply RCC17.packBound q
  refine ⟨fun x _ => ⟨pack (liftPath x) a (a+L),bounded _ (by omega)⟩,?_⟩
  intro x y hx hy eq
  apply short
  intro i p
  by_cases m : i<a
  · exact (hx i m).trans (hy i m).symm
  have b : pack (liftPath x) a (a+L)=pack (liftPath y) a (a+L) := congrArg Fin.val eq
  have r : a≤i := by omega
  have w := letter (liftPath x) r
  rw [←prefixRank (liftPath x) (show a≤i+1 by omega) p,b,
    prefixRank (liftPath y) (show a≤i+1 by omega) p,letter (liftPath y) r] at w
  have v : (x i).val=(y i).val := w.symm
  exact Fin.ext v
theorem widthBound (a L : Nat) : src.n a (a+L) ≤ 3*2^L := by
  apply Nat.le_of_mul_le_mul_left _ (src.pos 0 a)
  rw [←src.chain 0 a (a+L) (by omega) (by omega),tree,tree]
  have v := Nat.mul_le_mul_right (2^L) (RCC14.Deadline.band a).2
  rw [←Nat.pow_add,Nat.mul_comm 3 (RCC14.Deadline.width a),Nat.mul_assoc] at v
  exact Nat.le_trans (RCC14.Deadline.band _).1 v
theorem lower {k L : Nat} (mo : Mono (smooth g)) (l : a≤H)
    (flat : ∀ i, a≤i → i≤H → g i=g a)
    (e : Path → Fin k) (s : Path → Sent (inc (smooth g))) (t : Timely id e s H)
    (short : ∀ x y, (∀ i,i<a+L → x i=y i) → recordAt e s a x=recordAt e s a y)
    (A : Nat) (sep : Gap A) :
    H-a ≤ (6*factorC A+(tiny A+3))*(3*2^L) :=
  Nat.le_trans (localCost mo l flat A sep)
    (Nat.mul_le_mul_left _ (Nat.le_trans (radius e s t l short) (widthBound a L)))
end Cross.Stretch

#print axioms Cross.Stretch.priceEq
#print axioms Cross.Stretch.interval
#print axioms Cross.Stretch.localCost
#print axioms Cross.Stretch.radius
#print axioms Cross.Stretch.widthBound
#print axioms Cross.Stretch.lower
