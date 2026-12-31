import Tail
/- Values in slot i have denominator q^i. No lower rounding or
   floating point; the model is a rational grid. Stock is already
   post-isolation. The quantity retained is energy, not voltage. -/
namespace Geometric
structure Law where
  first : Nat
  p : Nat
  q : Nat
  scale : 0<q
  passive : p≤q

structure Run (g : Law) where
  energy : Nat → Nat
  draw : Nat → Nat
  init : energy 0 ≤ g.first
  spend : ∀ t, draw t ≤ energy t
  decay : ∀ t, energy (t+1) ≤ (energy t - draw t)*g.p

def total (q : Nat) (use : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (total q use t n + use (t+n))*q

theorem closed (g : Law) (r : Run g) (t : Nat) :
    r.energy t ≤ g.first*g.p^t := by
  induction t with
  | zero => simpa using r.init
  | succ t ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    exact Nat.le_trans (r.decay t)
      (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le ..) ih))

theorem sumBound (g : Law) (r : Run g) (t n : Nat) :
    total g.q r.draw t n + r.energy (t+n) ≤ r.energy t*g.q^n := by
  induction n with
  | zero => simp [total]
  | succ n h =>
    have f : r.draw (t+n)*g.q + r.energy (t+n+1) ≤ r.energy (t+n)*g.q := by
      apply Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (r.decay _)
        (Nat.mul_le_mul_left _ g.passive)) _)
      exact (by rw [←Nat.add_mul,Nat.add_sub_of_le (r.spend _)];exact Nat.le_refl _)
    have multiply := Nat.mul_le_mul_right g.q h
    rw [Nat.add_mul] at multiply
    rw [total,Nat.add_mul,Nat.pow_succ,← Nat.mul_assoc,show t+(n+1)=t+n+1 by omega]
    omega

theorem tail (g : Law) (r : Run g) (t n : Nat) :
    total g.q r.draw t n ≤ g.first*g.p^t*g.q^n :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (sumBound g r t n))
    (Nat.mul_le_mul_right _ (closed g r t))

def release (g : Law) (i : Nat) : Run g where
  energy t := if t≤i then g.first*g.p^t else 0
  draw t := if t=i then g.first*g.p^t else 0
  init := by simp
  spend := by intro t;by_cases h : t=i <;> simp [h]
  decay := by
    intro t
    by_cases z : t+1≤i
    · simp [z,show t≤i by omega,show t≠i by omega,Nat.pow_succ,Nat.mul_assoc]
    simp [z]

def below (g : Law) (d h : Nat) :=
  ∀ r : Run g, ∀ n, total g.q r.draw d n < h * g.q^(d+n)

theorem cutoff (g : Law) (d h : Nat) :
    below g d h ↔ g.first*g.p^d < h*g.q^d := by
  constructor
  · intro b
    have t := b (release g d) 1
    simp only [total,release,Nat.add_zero,if_true,eq_self_iff_true,Nat.zero_add,
      Nat.pow_succ,← Nat.mul_assoc] at t
    exact Nat.lt_of_mul_lt_mul_right t
  intro e r n
  have a := Nat.mul_lt_mul_of_pos_right e (show 0<g.q^n from Nat.pow_pos g.scale)
  rw [Nat.pow_add,← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (tail g r d n) a

theorem alwaysPositive (g : Law) (nonzero : 0<g.first) (keeps : 0<g.p) (d : Nat) :
    ∃ r : Run g, 0<r.draw d := by
  refine ⟨release g d,?_⟩
  simpa [release] using Nat.mul_pos nonzero (show 0<g.p^d from Nat.pow_pos keeps)

theorem staysBelow (g : Law) (d h t : Nat) (hit : below g d h) (later : d≤t) :
    below g t h := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le later
  apply (cutoff ..).mpr
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g.passive _))
    (Nat.mul_lt_mul_of_pos_right ((cutoff ..).mp hit)
      (show 0<g.q^i from Nat.pow_pos g.scale))

-- Any load that can collect at most the eligible releases after the
-- earliest contributing tick inherits the bound. Here each unit of
-- draw is delivered once with bounded lag.
def gated (g : Law) (r : Run g) (d : Nat) (a : Arrival.Travel lag) (i : Nat) :=
  if d≤a.atTime i then r.draw i else 0
theorem compare (q : Nat) (u v : Nat → Nat) (t n : Nat)
    (h : ∀ i, u i≤v i) : total q u t n≤total q v t n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.mul_le_mul_right _ (Nat.add_le_add ih (h _))

theorem terminal (g : Law) (d lag h : Nat) :
    (∀ r : Run g, ∀ a : Arrival.Travel lag, ∀ n,
      total g.q (gated g r d a) (d-lag) n < h*g.q^(d-lag+n)) ↔
    g.first*g.p^(d-lag) < h*g.q^(d-lag) := by
  constructor
  · intro b
    apply (cutoff ..).mp
    intro r n
    have c := b r (Arrival.align d lag) n
    have eq (k : Nat) :
        total g.q (gated g r d (Arrival.align d lag)) (d-lag) k =
        total g.q r.draw (d-lag) k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have g1 : d ≤ (Arrival.align d lag).atTime (d-lag+k) := by dsimp [Arrival.align];omega
        rw [total,total,ih];simp only [gated,if_pos g1]
    rw [eq] at c;exact c
  intro e r a n
  have lim := (cutoff g _ _).mpr e r n
  exact Nat.lt_of_le_of_lt (compare _ _ _ _ _ (by intro i;unfold gated;split <;> omega)) lim

theorem tooEarly (lag d : Nat) (a : Arrival.Travel lag) (j : Nat) (before : j<d-lag) :
    a.atTime j < d := by have := a.latest j;omega
end Geometric
