import Motion
namespace Nine.UCEQ
open AtlasMotion

-- Added measurement: two quadrature channels sharing the same envelope.
-- For the quarter-turn samples exactly one has unit absolute factor.
def paired (a p w f n : Nat) :=
  (raw a p w f n).natAbs + (raw a p w (f+1) n).natAbs

theorem quadrature (j : Nat) : (wave j).natAbs+(wave (j+1)).natAbs=1 := by
  have h : (j+1)%4=(j%4+1)%4 := by omega
  unfold wave
  rw [h]
  have l : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases l with l|l|l|l <;> rw [l] <;> decide

theorem recover (a p w f n : Nat) : paired a p w f n=n^a*p^n := by
  unfold paired raw
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_ofNat,←Nat.mul_add,
      ←Nat.add_assoc,quadrature,Nat.mul_one]

def E (A a p t : Nat) := A*t^a*p^t

theorem observed (A a p w f n : Nat) :
    A*paired a p w f n=E A a p n := by rw [recover];unfold E;ac_rfl

theorem geom (A a p n : Nat) :
    E A a p n * E A a p (4*n) = E A a p (2*n) * E A a p (2*n) * p^n := by
  unfold E
  have base : n^a*(4*n)^a=(2*n)^a*(2*n)^a := by
    rw [←Nat.mul_pow,←Nat.mul_pow]
    congr 1
    rw [show 4=2*2 by decide];ac_rfl
  have exp : p^n*p^(4*n)=p^(2*n)*p^(2*n)*p^n := by
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,show n+4*n=2*n+2*n+n by omega]
  calc
    _ = A*A*(n^a*(4*n)^a)*(p^n*p^(4*n)) := by ac_rfl
    _ = _ := by rw [base,exp];ac_rfl

-- Compare the product of the two outer measurements to the square
-- of the middle one after multiplying BOTH sides by q^(5*n).
def outer (A a p n : Nat) := E A a p n * E A a p (4*n)
def middle (A a p q n : Nat) := E A a p (2*n)*E A a p (2*n)*q^n

theorem pos (A a p n : Nat) (hA : 0<A) (hp : 0<p) (hn : 0<n) :
    0<E A a p (2*n)*E A a p (2*n) := by
  have u : 0<E A a p (2*n) :=
    Nat.mul_pos (Nat.mul_pos hA (Nat.pow_pos (by omega))) (Nat.pow_pos hp)
  exact Nat.mul_pos u u

theorem power (p q n : Nat) (hn : 0<n) : p^n<q^n ↔ p<q := by
  constructor
  · intro lt
    exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt lt (Nat.pow_le_pow_left h _))
  exact fun h => Nat.pow_lt_pow_left h (by omega)

theorem sign (A a p q n : Nat) (hA : 0<A) (hp : 0<p) (hn : 0<n) :
    (outer A a p n < middle A a p q n ↔ p<q) ∧
    (outer A a p n = middle A a p q n ↔ p=q) ∧
    (outer A a p n > middle A a p q n ↔ q<p) := by
  have z := pos A a p n hA hp hn
  unfold outer middle
  rw [geom]
  refine ⟨(Nat.mul_lt_mul_left z).trans (power _ _ _ hn),?_,
    (Nat.mul_lt_mul_left z).trans (power _ _ _ hn)⟩
  exact ⟨fun h => (Nat.pow_left_inj (by omega : n≠0)).mp (Nat.mul_left_cancel z h),
    fun e => by rw [e]⟩

-- Two samples alone can agree for opposite signs. A,a,p,q are
-- (1,0,2,1) and (4,2,1,2), giving 2,4 vs 2,4 at t=1,2.
theorem twoNotEnough :
    E 1 0 2 1*2^1=E 4 2 1 1 ∧ E 1 0 2 2*2^2=E 4 2 1 2 ∧
    E 1 0 2 4*2^4≠E 4 2 1 4 := by decide
theorem silentPositive : (∀ t, raw 2 2 0 0 t=0) ∧
    (∀ t, 0<t → 0<paired 2 2 0 0 t) := by
  constructor
  · intro t; simp [raw,wave]
  intro t h
  rw [recover]
  exact Nat.mul_pos (Nat.pow_pos h) (Nat.pow_pos (by decide))

theorem neutralPlateau (A a : Nat) (hA : 0<A) :
    (∀ n, 0<n → E A a 1 n=A) ↔ a=0 := by
  constructor
  · intro h
    have p := h 2 (by decide)
    simp only [E,Nat.one_pow,Nat.mul_one] at p
    by_cases z : a=0
    · exact z
    have k : 2^0 < 2^a := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    have s := Nat.mul_lt_mul_of_pos_left k hA
    simp [p] at s
  rintro rfl n _
  simp [E]
end Nine.UCEQ
