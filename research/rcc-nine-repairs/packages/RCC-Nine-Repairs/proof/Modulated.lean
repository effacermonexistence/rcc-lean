import Carrier
namespace Nine.UCT
open Nine.UCEQ
open AtlasMotion
-- Each of three samples carries an unobserved multiplier j/d,
-- chosen independently in [lo/d,hi/d]. Endpoints are attainable.
def forcedRise (A a p q n lo hi : Nat) :=
  ∀ x y z : Nat, lo≤x → x≤hi → lo≤y → y≤hi → lo≤z → z≤hi →
    middle A a p q n*(y*y) < outer A a p n*(x*z)
def forcedFall (A a p q n lo hi : Nat) :=
  ∀ x y z : Nat, lo≤x → x≤hi → lo≤y → y≤hi → lo≤z → z≤hi →
    outer A a p n*(x*z) < middle A a p q n*(y*y)

theorem riseIff (A a p q n lo hi : Nat)
    (hA : 0<A) (hp : 0<p) (hn : 0<n) (bounds : lo≤hi) :
    forcedRise A a p q n lo hi ↔ q^n*(hi*hi)<p^n*(lo*lo) := by
  unfold forcedRise outer middle
  simp only [geom,Nat.mul_assoc]
  have z := pos A a p n hA hp hn
  have c : 0<E A a p (2*n) := Nat.pos_of_mul_pos_right z
  simp only [Nat.mul_lt_mul_left c]
  constructor
  · exact fun h => h lo hi lo (Nat.le_refl _) bounds bounds (Nat.le_refl _) (Nat.le_refl _) bounds
  intro ok x y v x0 _ _ y1 v0 _
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul y1 y1))
    (Nat.lt_of_lt_of_le ok (Nat.mul_le_mul_left _ (Nat.mul_le_mul x0 v0)))

theorem fallIff (A a p q n lo hi : Nat)
    (hA : 0<A) (hp : 0<p) (hn : 0<n) (bounds : lo≤hi) :
    forcedFall A a p q n lo hi ↔ p^n*(hi*hi)<q^n*(lo*lo) := by
  unfold forcedFall outer middle
  simp only [geom,Nat.mul_assoc]
  have z := pos A a p n hA hp hn
  have c : 0<E A a p (2*n) := Nat.pos_of_mul_pos_right z
  simp only [Nat.mul_lt_mul_left c]
  constructor
  · exact fun h => h hi lo hi bounds (Nat.le_refl _) (Nat.le_refl _) bounds bounds (Nat.le_refl _)
  intro ok x y v _ x1 y0 _ _ v1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul x1 v1))
    (Nat.lt_of_lt_of_le ok (Nat.mul_le_mul_left _ (Nat.mul_le_mul y0 y0)))

-- Positive exponential base ratio 2, multiplier in [1/2,3/2].
-- The first guaranteed positive contrast occurs at n=4, not n=3.
theorem transition :
    (¬forcedRise 1 2 2 1 3 1 3) ∧ forcedRise 1 2 2 1 4 1 3 := by
  rw [riseIff 1 2 2 1 3 1 3 (by decide) (by decide) (by decide) (by decide),
    riseIff 1 2 2 1 4 1 3 (by decide) (by decide) (by decide) (by decide)]
  decide

-- Arbitrary positive rational envelope E(n)/q(n), B(n)=b(n)/d(n).
-- Compare cross products instead of rounding. The uniform worst phase
-- is itself a path; no exchange of limit and quantifier is assumed.
def escapes (num : Nat → Int) (den : Nat → Nat) :=
  ∀ M : Nat, ∃ N, ∀ n≥N, ((M*den n:Nat):Int)<num n

theorem phaseLimit (e b d q : Nat → Nat) :
    (∀ path : Nat → Nat,
      escapes (fun n => lifted (e n) (b n) (d n) (path n)) (fun n => d n*q n)) ↔
    escapes (fun n => (e n : Int)*((d n:Int)-b n)) (fun n => d n*q n) := by
  constructor
  · intro h
    simpa only [lifted_min] using h (fun _ => 3)
  intro h path M
  obtain ⟨N,k⟩ := h M
  exact ⟨N,fun n t => Int.lt_of_lt_of_le (k n t) (lifted_band ..).1⟩

-- Discrete sufficient version of phase III. q,d are positive,
-- the envelope dominates n and modulation is at most one half.
theorem phaseIII (e b d q : Nat → Nat)
    (amp : ∀ n, 2*b n≤d n) (env : ∀ n, n*q n≤e n)
    (den : ∀ n, 0<d n ∧ 0<q n) :
    ∀ path : Nat → Nat,
      escapes (fun n => lifted (e n) (b n) (d n) (path n)) (fun n => d n*q n) := by
  rw [phaseLimit]
  intro M
  refine ⟨2*M+1,?_⟩
  intro n t
  have k := amp n
  have p := den n
  have a : 2*(M*(d n*q n)) < n*q n*d n := by
    rw [show 2*(M*(d n*q n))=2*M*(q n*d n) by ac_rfl,Nat.mul_assoc n]
    exact Nat.mul_lt_mul_of_pos_right t (Nat.mul_pos p.2 p.1)
  have c := Nat.le_trans (Nat.mul_le_mul_right (d n) (env n))
    (Nat.mul_le_mul_left (e n) (by omega : d n≤2*(d n-b n)))
  rw [show e n*(2*(d n-b n))=2*(e n*(d n-b n)) by ac_rfl] at c
  have z : M*(d n*q n)<e n*(d n-b n) := by omega
  have l := Int.ofNat_lt.mpr z
  rw [Int.ofNat_mul (e n),Int.ofNat_sub (by omega : b n≤d n)] at l
  exact l

-- Being positive at each t does not imply retaining the history.
theorem positiveCollision :
    (∀ j, 0<lifted 2 1 2 j) ∧ (∀ j, 0<lifted 1 1 2 j) ∧
    lifted 2 1 2 3 = lifted 1 1 2 0 :=
  ⟨(all_positive_iff 2 1 2 (by decide)).mpr (by decide),
   (all_positive_iff 1 1 2 (by decide)).mpr (by decide),by decide⟩
end Nine.UCT
