import Delay
namespace Reveal.Delay
def delta (R p q : Nat) := loss R p (q+1)-loss R p q
theorem step (R p q) : loss R p (q+1)=loss R p q+delta R p q := by
  unfold delta loss;rw [Nat.succ_mul (q+1)];omega

theorem convex (R p) {i j : Nat} (l : i≤j) : delta R p i≤delta R p j := by
  have a := Nat.mul_le_mul_right R (Nat.add_le_add_right l 1)
  unfold delta loss
  rw [Nat.succ_mul (i+1),Nat.succ_mul (j+1)]
  omega

theorem line (R p q x : Nat) :
    (x+1)*delta R p q+loss R p q ≤ loss R p x+(q+1)*delta R p q := by
  rcases Nat.le_total q x with h|h
  · induction h with
    | refl => omega
    | @step i l ih =>
      have u := convex R p l
      rw [Nat.succ_mul (i+1),step R p i];omega
  have aux (i) (b : x≤i) (z : i≤q) :
      (x+1)*delta R p q+loss R p i ≤ loss R p x+(i+1)*delta R p q := by
    induction b with
    | refl => omega
    | @step j a ih =>
      have l : j≤q := Nat.le_trans (Nat.le_succ _) z
      have := ih l
      have := convex R p l
      rw [Nat.succ_mul (j+1),step R p j];omega
  exact aux q h (Nat.le_refl _)

theorem reserve (R p q) : loss R p q≤(q+1)*delta R p q := by
  by_cases l : (q+1)*R≤p
  · have : loss R p q=0 := by unfold loss;omega
    rw [this];omega
  have e : delta R p q=R := by
    unfold delta loss;rw [Nat.succ_mul (q+1)];omega
  rw [e];unfold loss;omega

def size (xs : List Nat) := xs.length+xs.sum
theorem sizeCons (x xs) : size (x::xs)=size xs+(x+1) := by
  unfold size;rw [List.length_cons,List.sum_cons];omega

theorem bound (R p q) (xs : List Nat) :
    size xs*delta R p q ≤ bill R p xs+xs.length*((q+1)*delta R p q-loss R p q) := by
  induction xs with
  | nil => simp [size]
  | cons x xs ih =>
    rw [sizeCons,Nat.add_mul,charge,List.length_cons,Nat.succ_mul xs.length]
    have := line R p q x;omega

theorem addSum (c v : Nat) (l : List Nat) :
    (List.replicate c v ++ l).sum=c*v+l.sum := by
  induction c with
  | zero => simp
  | succ c ih => rw [List.replicate_succ,List.cons_append,List.sum_cons,ih,Nat.succ_mul];omega

theorem repSum (c v : Nat) : (List.replicate c v).sum=c*v := by
  have h := addSum c v []
  rw [List.append_nil,List.sum_nil,Nat.add_zero] at h;exact h

def plan (k q r : Nat) :=
  List.replicate (k-r) q ++ List.replicate r (q+1)
theorem optimalSize {k r} (q : Nat) (e : r≤k) :
    (plan k q r).length=k ∧ size (plan k q r)=k*(q+1)+r := by
  have l : (plan k q r).length=k := by simp [plan];omega
  refine ⟨l,?_⟩
  unfold size;rw [l,plan,addSum,repSum]
  rw [Nat.sub_mul,Nat.mul_succ,Nat.mul_succ]
  have := Nat.mul_le_mul_right q e;omega

theorem optimalBill (R p k q r : Nat) (e : r≤k) :
    bill R p (plan k q r)=k*loss R p q+r*delta R p q := by
  simp only [bill,plan,List.map_append,List.map_replicate,addSum,repSum]
  rw [step,Nat.sub_mul,Nat.mul_add r]
  have := Nat.mul_le_mul_right (loss R p q) e;omega

theorem minimal (R p k q r) (e : r≤k) {xs : List Nat}
    (l : xs.length≤k) (s : size xs=k*(q+1)+r) :
    bill R p (plan k q r)≤bill R p xs := by
  have u := bound R p q xs
  rw [s,Nat.add_mul,Nat.mul_assoc] at u
  have a := Nat.mul_le_mul_right ((q+1)*delta R p q-loss R p q) l
  rw [Nat.mul_sub k] at a
  have := Nat.mul_le_mul_left k (reserve R p q)
  rw [optimalBill _ _ _ _ _ e];omega

-- Number of usable signals k is positive and at most the lane count;
-- q+1 is the smaller group size. Unused signals are allowed.
def achievable (N k B H w p : Nat) :=
  ∃ xs : List Nat,xs≠[] ∧ xs.length≤k ∧ size xs=N ∧
    ∃ policy,(opened w p xs).protects (fun _ => B) H policy

theorem exactCode (N k B H w p : Nat) (pos : 0<k) (cap : k≤N) :
    achievable N k B H w p ↔
    B≤p+w ∧ bill (B-H) (p-(min B H-w)) (plan k ((N-k)/k) ((N-k)%k))≤w-min B H := by
  let q := (N-k)/k
  let r := (N-k)%k
  have l : r≤k := Nat.le_of_lt (Nat.mod_lt _ pos)
  have count : N=k*(q+1)+r := by
    rw [Nat.mul_succ];unfold q r;have := Nat.mod_add_div (N-k) k;omega
  obtain ⟨a,b⟩ := optimalSize q l
  have ne : plan k q r≠[] := by
    intro z;rw [z,List.length_nil] at a;omega
  constructor
  · rintro ⟨xs,n,u,s,h⟩
    obtain ⟨v,y⟩ := (exact xs n _ _ _ _).mp h
    exact ⟨v,Nat.le_trans (minimal _ _ _ _ _ l u (s.trans count)) y⟩
  intro h
  exact ⟨plan k q r,ne,Nat.le_of_eq a,b.trans count.symm,(exact _ ne _ _ _ _).mpr h⟩
end Reveal.Delay
