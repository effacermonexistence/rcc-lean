import Rhythm
namespace Nine.Sep
open Nine.ISEI
variable {A : Type}
def skip (x : Nat → A) (k : Nat) := fun i => x (i+k)
theorem translate {x : Nat → A} {p} (per : repeats x p) (k : Nat) :
    repeats (skip x k) p := by
  intro i
  unfold skip;rw [Nat.add_right_comm,per]

theorem cycles {x : Nat → A} {p} (per : repeats x p) (n j : Nat) :
    x (n+j*p)=x n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

theorem modulo {x : Nat → A} {p} (per : repeats x p) (n : Nat) :
    x (n%p)=x n := by
  have e := cycles per (n%p) (n/p)
  rw [Nat.mul_comm (n/p),Nat.mod_add_div] at e
  exact e.symm

theorem shiftedNe {x y : Nat → A} {p q} (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (hq : 0<q) (diff : x≠y) (k : Nat) : skip x k ≠ skip y k := by
  intro e
  apply diff
  funext i
  have pos : 0<p*q := Nat.mul_pos hp hq
  have le := Nat.mul_le_mul_left k pos
  rw [Nat.mul_one] at le
  have t := congrFun e (i+k*(p*q)-k)
  unfold skip at t
  rw [Nat.sub_add_cancel (by omega : k≤i+k*(p*q)),←Nat.mul_assoc k p q,cycles qy,
    show k*p*q=k*q*p by ac_rfl,cycles px] at t
  exact t

variable [DecidableEq A]
def err (x y : Nat → A) (i : Nat) := if x i = y i then 0 else 1
def dist (x y : Nat → A) : Nat → Nat
  | 0 => 0
  | n+1 => dist x y n + err x y n

theorem sym (x y : Nat → A) (n) : dist x y n = dist y x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dist,dist,ih];simp [err,eq_comm]

theorem join (x y : Nat → A) (m n : Nat) :
    dist x y (m+n)=dist x y m + dist (skip x m) (skip y m) n := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [←Nat.add_assoc,dist,ih,dist.eq_2 (skip x m) (skip y m) n]
    simp [err,skip,Nat.add_assoc,Nat.add_comm m n]

theorem mono (x y : Nat → A) {m n : Nat} (h : m≤n) :
    dist x y m≤dist x y n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [join]
  exact Nat.le_add_right ..

theorem charge (x y : Nat → A) {i} (bad : x i≠y i) :
    dist x y (i+1)=dist x y i+1 := by simp [dist,err,bad]

theorem clean (x y : Nat → A) {n} (h : dist x y n=0) :
    prefixEq x y n := by
  intro i l
  by_cases eq : x i=y i
  · exact eq
  have k := mono x y (by omega : i+1≤n)
  rw [charge x y eq] at k;omega

theorem double {x y : Nat → A} {i j n}
    (hi : i<n) (hj : j<n) (dif : i≠j) (a : x i≠y i) (b : x j≠y j) :
    2≤dist x y n := by
  have ii := charge x y a
  have jj := charge x y b
  rcases Nat.lt_or_gt_of_ne dif with l|l
  · have := mono x y (show i+1≤j from l)
    have := mono x y (show j+1≤n from hj)
    omega
  have := mono x y (show j+1≤i from l)
  have := mono x y (show i+1≤n from hi)
  omega

theorem triple {x y : Nat → A} {i j k n}
    (hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (jk : j≠k) (ik : i≠k)
    (a : x i≠y i) (b : x j≠y j) (c : x k≠y k) : 3≤dist x y n := by
  have last {u} (m : u<n) (v : x u≠y u) (ge : 2≤dist x y u) : 3≤dist x y n := by
    have := mono x y (show u+1≤n from m)
    rw [charge x y v] at this;omega
  by_cases p : i<k ∧ j<k
  · exact last hk c (double p.1 p.2 ij a b)
  by_cases q : i<j
  · exact last hj b (double q (by omega) ik a c)
  exact last hi a (double (by omega) (by omega) jk b c)

-- A period block and a rotation cannot disagree at just one site.
theorem rotate {x : Nat → A} {p q} (px : repeats x p)
    (hp : 0<p) (notq : ¬repeats x q) : 2≤dist x (skip x q) p := by
  have ex : ∃ i, i<p ∧ x i≠x (i+q) := by
    apply Classical.byContradiction
    intro no
    apply notq
    intro j
    have a : x (j%p)=skip x q (j%p) :=
      Classical.byContradiction (fun d => no ⟨j%p,Nat.mod_lt _ hp,d⟩)
    rw [modulo px,modulo (translate px q)] at a
    exact a.symm
  obtain ⟨i,h,ne⟩ := ex
  apply Nat.le_of_not_gt
  intro small
  have back (k : Nat) : x (i+(k+1)*q)=x (i+q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let j := i+(k+1)*q
      have mismatch : x j≠x i := by rw [show x j=x (i+q) from ih];exact Ne.symm ne
      have d : i≠j%p := by
        intro eq
        exact mismatch ((modulo px j).symm.trans (congrArg x eq.symm))
      have eq : x (j%p)=skip x q (j%p) := by
        apply Classical.byContradiction
        intro a
        exact Nat.not_le_of_gt small (double h (Nat.mod_lt j hp) d ne a)
      rw [modulo px,modulo (translate px q)] at eq
      rw [Nat.succ_mul (k+1),←Nat.add_assoc]
      exact eq.symm.trans ih
  have z := back (p-1)
  rw [show p-1+1=p by omega,Nat.mul_comm p q,cycles px] at z
  contradiction

theorem pairBlocks {x y : Nat → A} {p q} (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (le : p≤q) (diff : x≠y) : 2≤dist x y (q+q) := by
  have e : skip y q=y := funext qy
  rw [join,e]
  by_cases k : repeats x q
  · rw [show skip x q=x from funext k]
    have ne : dist x y q≠0 := fun h => diff (block k qy (by omega) (clean x y h))
    omega
  have d := Nat.le_trans (rotate px hp k) (mono _ _ le)
  by_cases z : dist x y q=0
  · have h : dist x (skip x q) q=dist y (skip x q) q := by
      suffices ∀ m, m≤q → dist x (skip x q) m=dist y (skip x q) m from this _ (by omega)
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro b;rw [dist,dist,ih (by omega)];unfold err;rw [clean x y z m b]
    rw [h,sym] at d;omega
  by_cases v : dist (skip x q) y q=0
  · have h : dist x (skip x q) q=dist x y q := by
      suffices ∀ m, m≤q → dist x (skip x q) m=dist x y m from this _ (by omega)
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro b;rw [dist,dist,ih (by omega)];unfold err;rw [clean (skip x q) y v m b]
    rw [h] at d;omega
  omega
end Nine.Sep
