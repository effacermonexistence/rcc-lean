import Mind

/- DLCA-U: nonlinear maps with a local comparison bound. The state at
   tick n is a numerator at scale m^n; no integer division is used. -/
namespace Nine.DLCA
open AtlasMind.DLCA
abbrev Pair := Nat × Nat
def inside (m x y n : Nat) (z : Pair) :=
  z.1≤m^n*x ∧ z.2≤m^n*y
def controlled (m a d u v x y : Nat) (f : Nat → Pair → Pair) :=
  ∀ n z, inside m x y n z →
    (f n z).1≤a*z.1+u*z.2 ∧ (f n z).2≤v*z.1+d*z.2
def orbit (f : Nat → Pair → Pair) (z : Pair) : Nat → Pair
  | 0 => z
  | n+1 => f n (orbit f z n)
def law (m a d u v : Nat) :=
  ∃ x y c k : Nat, 0<x ∧ 0<y ∧ 0<c ∧ k<c*m ∧
    ∀ f, controlled m a d u v x y f → ∀ z, inside m x y 0 z → ∀ n,
      c^n*(orbit f z n).1≤k^n*x ∧ c^n*(orbit f z n).2≤k^n*y

theorem within {m c k s n x : Nat} (cp : 0<c) (lt : k<c*m)
    (h : c^n*s≤k^n*x) : s≤m^n*x := by
  have e := Nat.le_trans h (Nat.mul_le_mul_right x (Nat.pow_le_pow_left (Nat.le_of_lt lt) n))
  rw [Nat.mul_pow,Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.pow_pos cp)

theorem robust (m a d u v : Nat) (ha : a<m) (hd : d<m) :
    law m a d u v ↔ u*v < (m-a)*(m-d) := by
  rw [show (u*v < (m-a)*(m-d)) = contracts m a d u v from
    propext (threshold m a d u v ha hd).symm]
  constructor
  · rintro ⟨x,y,c,k,hx,hy,cp,lt,h⟩
    have r := h (fun _ => step a d u v) (fun _ _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩)
      (x,y) (by simp [inside]) 1
    simp only [orbit,step,Nat.pow_one] at r
    refine ⟨x,y,hx,hy,?_,?_⟩
    · have e := Nat.lt_of_le_of_lt r.1 (Nat.mul_lt_mul_of_pos_right lt hx)
      rw [Nat.mul_assoc c m x] at e
      exact Nat.lt_of_mul_lt_mul_left e
    have e := Nat.lt_of_le_of_lt r.2 (Nat.mul_lt_mul_of_pos_right lt hy)
    rw [Nat.mul_assoc c m y] at e
    exact Nat.lt_of_mul_lt_mul_left e
  rintro ⟨x,y,hx,hy,h1,h2⟩
  obtain ⟨k,lt,c1,c2⟩ := common_factor m a d u v x y hx hy h1 h2
  have cp := Nat.mul_pos hx hy
  refine ⟨x,y,x*y,k,hx,hy,cp,lt,?_⟩
  intro f dom z start n
  induction n with
  | zero => simpa [inside,orbit] using start
  | succ n ih =>
    have e := dom n (orbit f z n) ⟨within cp lt ih.1,within cp lt ih.2⟩
    rw [Nat.add_comm (v*x)] at c2
    rw [Nat.add_comm (v*_)] at e
    rw [Nat.pow_succ,Nat.pow_succ,orbit]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ e.1) (row_bound _ _ _ _ _ _ _ _ _ _ ih.1 ih.2 c1),
      Nat.le_trans (Nat.mul_le_mul_left _ e.2) (row_bound _ _ _ _ _ _ _ _ _ _ ih.2 ih.1 c2)⟩

-- Scale 2, unit box. The second map doubles both coordinates outside.
def mild (_ : Nat) (z : Pair) := z
def abrupt (n : Nat) (z : Pair) :=
  if z.1≤2^n ∧ z.2≤2^n then z else (4*z.1,4*z.2)

theorem indistinguishable (n : Nat) (z : Pair) (h : inside 2 1 1 n z) :
    abrupt n z=mild n z := by
  simp [inside] at h
  exact if_pos h

theorem localOnly : controlled 2 1 1 0 0 1 1 abrupt := by
  intro n z h
  rw [indistinguishable n z h]
  simp [mild]

theorem outside (n : Nat) :
    orbit mild (2,0) n=(2,0) ∧ orbit abrupt (2,0) n=(4^n*2,0) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have gt : 2^n < 4^n*2 := by
      have a := Nat.pow_le_pow_left (by decide : 2≤4) n
      have b : 0<2^n := Nat.pow_pos (by decide)
      omega
    rw [orbit,orbit,ih.1,ih.2]
    constructor
    · rfl
    unfold abrupt
    rw [if_neg (by intro h;exact Nat.not_le_of_gt gt h.1)]
    simp only [Nat.pow_succ,Nat.mul_zero,Prod.mk.injEq]
    exact ⟨by ac_rfl,trivial⟩

-- Homology needs a specified intertwining map, not a similar plot.
theorem transfer {X Y : Type} (a : X → X) (b : Y → Y) (p : X → Y)
    (h : ∀ x, p (a x)=b (p x)) (x : X) (n : Nat) :
    p (Nat.rec x (fun _ y => a y) n) = Nat.rec (p x) (fun _ y => b y) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans (congrArg b ih)
end Nine.DLCA
