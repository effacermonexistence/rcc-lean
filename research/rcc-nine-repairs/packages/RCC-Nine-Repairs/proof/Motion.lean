import Std

/-! Exact positive-integer-time slices of the two distinct equations on
/uceq-1 (§1, §2) and /uceq-1-3 (§1, §2, §5). No floating point.
The translation of real transcendental values at special arguments is
mathematical interpretation, not a Lean theorem about real functions. -/
namespace AtlasMotion

/-- Units: one quarter turn. At quarter turns sine takes exactly 0,1,0,-1. -/
def wave (j : Nat) : Int :=
  if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0

theorem wave_range (j : Nat) : -1 ≤ wave j ∧ wave j ≤ 1 := by
  unfold wave
  split
  · decide
  · split <;> decide

/-- UCEQ numerator, normalized A=1, α=a, k=log(p/q) with p,q>0.
    Divide by q^t. Frequency w, offset f both measured in quarter turns. -/
def raw (a p w f t : Nat) : Int :=
  ((t ^ a * p ^ t : Nat) : Int) * wave (w * t + f)

def denominator (q t : Nat) : Nat := q ^ t

theorem denominator_pos (q t : Nat) (hq : 0 < q) : 0 < denominator q t :=
  Nat.pow_pos hq

theorem raw_abs_bound (a p w f t : Nat) :
    (raw a p w f t).natAbs ≤ t ^ a * p ^ t := by
  unfold raw
  rw [Int.natAbs_mul, Int.natAbs_ofNat]
  unfold wave
  split
  · simp
  · split <;> simp

/-- Fix w=1, f=0. In every four-sample block there is a zero between
    opposite signed samples whose magnitudes dominate their time indices
    when a,p≥1 (actual values on the q=1 slice). -/
theorem raw_block (a p n : Nat) (ha : 1 ≤ a) (hp : 1 ≤ p) :
    ((4 * n + 1 : Nat) : Int) ≤ raw a p 1 0 (4 * n + 1) ∧
    raw a p 1 0 (4 * n + 2) = 0 ∧
    raw a p 1 0 (4 * n + 3) ≤ -((4 * n + 3 : Nat) : Int) := by
  have h : ∀ t : Nat, 0 < t → t ≤ t ^ a * p ^ t := by
    intro t ht
    have ht' := Nat.pow_le_pow_right ht ha
    rw [Nat.pow_one] at ht'
    exact Nat.le_trans ht' (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
  have h₁ : wave (4 * n + 1) = 1 := by unfold wave; split <;> omega
  have h₂ : wave (4 * n + 2) = 0 := by unfold wave; split <;> first | omega | split <;> omega
  have h₃ : wave (4 * n + 3) = -1 := by unfold wave; split <;> first | omega | split <;> omega
  simp only [raw, Nat.one_mul, Nat.add_zero, h₁, h₂, h₃,
    Int.mul_one, Int.mul_zero, Int.mul_neg_one]
  have hp₁ := h (4 * n + 1) (by omega)
  have hp₃ := h (4 * n + 3) (by omega)
  exact ⟨Int.ofNat_le.mpr hp₁, True.intro, Int.neg_le_neg (Int.ofNat_le.mpr hp₃)⟩

/-- No bounded tail and no eventual strict positivity, including p=1
    (k=0) and p=2 (k>0), with q=1. -/
theorem raw_tail (a p N M : Nat) (ha : 1 ≤ a) (hp : 1 ≤ p) :
    ∃ t ≥ N, (M : Int) < raw a p 1 0 t ∧ raw a p 1 0 (t+1) = 0 ∧
      raw a p 1 0 (t+2) < -(M : Int) := by
  obtain ⟨h₁, h₂, h₃⟩ := raw_block a p (N+M) ha hp
  exact ⟨4*(N+M)+1, by omega, by omega, h₂, by change raw a p 1 0 (4 * (N+M) + 3) < _; omega⟩

theorem quadratic_bound (n : Nat) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 4 ≤ n
    · have h' := ih h
      have hh := Nat.mul_le_mul_left n h
      rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
      omega
    · have he : n = 3 := by omega
      subst n
      decide

/-- A ratio q/p > 1 gains at least a factor of two every p ticks. -/
theorem doubling (p q : Nat) (hp : 0 < p) (hq : p < q) : 2 * p^p ≤ q^p := by
  have hb (n : Nat) : (p+n) * p^n ≤ p * q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (p+(n+1)) * p ≤ (p+n)*q := by
        apply Nat.le_trans _ (Nat.mul_le_mul_left (p+n) hq)
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.succ_mul]
        omega
      rw [Nat.pow_succ, Nat.pow_succ]
      calc
        _ = (p+(n+1))*p * p^n := by rw [Nat.mul_assoc, Nat.mul_comm p (p^n)]
        _ ≤ (p+n)*q * p^n := Nat.mul_le_mul_right _ h
        _ = (p+n)*p^n*q := Nat.mul_right_comm _ _ _
        _ ≤ p*q^n*q := Nat.mul_le_mul_right _ ih
        _ = _ := Nat.mul_assoc _ _ _
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← Nat.mul_assoc, Nat.mul_two]
  exact hb p

/-- An explicit polynomial-versus-exponential cutoff; no asymptotic
    assumptions or transcendental library are required. -/
theorem poly_ratio_bound (p q d t : Nat) (hp : 0 < p) (hq : p < q)
    (hd : 0 < d) (ht : (2*(p*d)+4)*(p*d) ≤ t) : t^d * p^t ≤ q^t := by
  let u := p*d
  let n := t/u
  have hu : 0 < u := Nat.mul_pos hp hd
  have hn : 2*u+4 ≤ n := (Nat.le_div_iff_mul_le hu).mpr ht
  have hnu : n*u ≤ t := Nat.div_mul_le_self t u
  have ht' : t < (n+1)*u := by
    apply Nat.lt_of_not_ge
    intro h
    have hh : n+1 ≤ n := (Nat.le_div_iff_mul_le hu).mpr (by omega)
    omega
  have hb : t ≤ 2^n := by
    apply Nat.le_trans _ (quadratic_bound n (by omega))
    have hh := Nat.mul_le_mul_left n (show 2*u ≤ n by omega)
    have hu' := Nat.le_mul_of_pos_left u (show 0 < n by omega)
    rw [Nat.succ_mul] at ht'
    rw [Nat.mul_left_comm] at hh
    omega
  have he : t * p^(n*p) ≤ q^(n*p) := by
    rw [Nat.mul_comm n p, Nat.pow_mul, Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hb)
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (doubling p q hp hq) n
  have he' := Nat.pow_le_pow_left he d
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc n p d] at he'
  have hs : n*(p*d)+(t-n*(p*d)) = t := Nat.add_sub_of_le hnu
  have hh := Nat.mul_le_mul he' (Nat.pow_le_pow_left (Nat.le_of_lt hq) (t-n*(p*d)))
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, hs] at hh
  exact hh

/-- All natural exponents, all negative rates log(p/q), p,q positive
    integers. For each precision M>0 eventually |F(t)| < 1/M,
    uniformly in frequency and offset on this grid. -/
theorem raw_decay (a p q M : Nat) (hp : 0 < p) (hq : p < q) :
    ∃ N, ∀ t ≥ N, ∀ w f, M * (raw a p w f t).natAbs < denominator q t := by
  refine ⟨(2*(p*(a+1))+4)*(p*(a+1)) + M + 1, ?_⟩
  intro t ht w f
  have h := poly_ratio_bound p q (a+1) t hp hq (by omega) (by omega)
  rw [Nat.pow_succ, Nat.mul_comm (t^a) t, Nat.mul_assoc] at h
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le (show M < t by omega) (raw_abs_bound a p w f t)
      (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hp))) h

/-- UCT numerator in denominator d>0. E is a nonnegative envelope;
    b/d is the relative amplitude. The angle index can vary over time. -/
def lifted (E b d j : Nat) : Int :=
  (E : Int) * ((d : Int) + (b : Int) * wave j)

theorem lifted_band (E b d j : Nat) :
    (E : Int) * ((d : Int) - b) ≤ lifted E b d j ∧
    lifted E b d j ≤ (E : Int) * ((d : Int) + b) := by
  obtain ⟨h₁, h₂⟩ := wave_range j
  have low := Int.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (b : Int) by omega)
  have high := Int.mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (b : Int) by omega)
  rw [Int.mul_neg_one] at low
  rw [Int.mul_one] at high
  exact ⟨Int.mul_le_mul_of_nonneg_left (by omega) (by omega),
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)⟩

theorem lifted_min (E b d : Nat) :
    lifted E b d 3 = (E : Int) * ((d : Int) - b) := by
  change (E : Int) * ((d : Int) + (b : Int) * -1) = _
  rw [Int.mul_neg_one, Int.sub_eq_add_neg]

theorem lifted_max (E b d : Nat) :
    lifted E b d 1 = (E : Int) * ((d : Int) + b) := by
  change (E : Int) * ((d : Int) + (b : Int) * 1) = _
  rw [Int.mul_one]

/-- Positive in every admissible phase iff the modulation depth is <1. -/
theorem all_positive_iff (E b d : Nat) (hE : 0 < E) :
    (∀ j, 0 < lifted E b d j) ↔ b < d := by
  constructor
  · intro h
    have hu := h 3
    rw [lifted_min] at hu
    have hc := Int.lt_of_mul_lt_mul_left
      (a := (E : Int)) (b := 0) (c := (d : Int) - b)
      (by rw [Int.mul_zero]; exact hu) (by omega)
    omega
  · intro h j
    exact Int.lt_of_lt_of_le (Int.mul_pos (Int.ofNat_pos.mpr hE) (by omega))
      (lifted_band E b d j).1

theorem exact_reset (E d : Nat) : lifted E d d 3 = 0 := by
  rw [lifted_min, Int.sub_self, Int.mul_zero]

/-- Sharp phase-independent growth criterion, not a claim that particular
    time-varying phases must hit both endpoints. The denominators are common. -/
theorem robust_step_iff (E E' b b' d : Nat) :
    (∀ i j, lifted E b d i < lifted E' b' d j) ↔
      (E : Int) * ((d : Int) + b) < (E' : Int) * ((d : Int) - b') := by
  constructor
  · intro h
    have h' := h 1 3
    rw [lifted_max, lifted_min] at h'
    exact h'
  · intro h i j
    exact Int.lt_of_le_of_lt (lifted_band E b d i).2
      (Int.lt_of_lt_of_le h (lifted_band E' b' d j).1)

/-- Phase III specialization: A=1, α(t)=2, k(t)=r(t) log 2. -/
def envelope (r t : Nat) : Nat := t^2 * 2^(t*r)

def alternatingRate (t : Nat) : Nat := if t % 2 = 1 then 4 else 1

def trend (t : Nat) : Nat := envelope (alternatingRate t) t

theorem rate_pos (t : Nat) : 0 < alternatingRate t := by
  unfold alternatingRate
  split <;> decide

theorem trend_grows_unbounded (M : Nat) : ∀ t ≥ M+1, M < trend t := by
  intro t ht
  have h : 0 < t := by omega
  have h' : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h
  exact Nat.lt_of_lt_of_le (show M < t by omega)
    (Nat.le_trans h' (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))))

/-- Even with B=ω=φ=0, pointwise positive k(t) and α(t)>1 do
    not guarantee monotonicity, even after an arbitrary transient. -/
theorem trend_recurring_drop (N : Nat) :
    ∃ t ≥ N, trend (t+1) < trend t := by
  let t := 2*N+3
  have ht : 3 ≤ t := by dsimp [t]; omega
  have h₁ : alternatingRate t = 4 := by unfold alternatingRate; split <;> dsimp [t] at * <;> omega
  have h₂ : alternatingRate (t+1) = 1 := by unfold alternatingRate; split <;> dsimp [t] at * <;> omega
  refine ⟨t, by dsimp [t]; omega, ?_⟩
  unfold trend envelope
  rw [h₁, h₂, Nat.mul_one]
  have hs : (t+1)^2 ≤ t^2 * 4 := by
    calc
      _ ≤ (t*2)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by rw [Nat.mul_pow]
  calc
    _ ≤ (t^2 * 4) * 2^(t+1) := Nat.mul_le_mul_right _ hs
    _ = t^2 * 2^(2+(t+1)) := by rw [Nat.mul_assoc, Nat.pow_add 2 2]
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_of_lt (by decide) (by omega))
      (Nat.pow_pos (by omega))

/-- B(t)=2^(-t), phase index 1, E=t² 2^t. The relative modulation tends
    to zero but the absolute discrepancy from E equals t², not zero. -/
theorem fading_residual (t : Nat) :
    lifted (envelope 1 t) 1 (2^t) 1 =
      ((envelope 1 t : Nat) : Int) * ((2^t : Nat) : Int) +
      ((t^2 : Nat) : Int) * ((2^t : Nat) : Int) := by
  rw [lifted_max, Int.mul_add]
  simp only [envelope, Nat.mul_one, Int.ofNat_mul, Int.ofNat_one, Int.mul_one]

theorem fading_depth (M : Nat) : ∀ t ≥ M+4, M < 2^t := by
  intro t ht
  have h := quadratic_bound t (by omega)
  have h' := Nat.le_mul_of_pos_right t (m := t) (by omega)
  omega

/-- §5 proxy introduced here: total unsigned mass under equal per-observer
    amplitude. New amplitude a, old a+loss. Not Shannon information. -/
def gross (n a : Nat) : Nat := n * a

theorem gross_step_iff (n a loss : Nat) :
    gross n (a+loss) < gross (n+1) a ↔ n*loss < a := by
  unfold gross
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

theorem gross_counterfamily (n : Nat) (hn : 2 ≤ n) :
    1 < 2 ∧ gross (n+1) 1 < gross n 2 := by
  unfold gross
  omega

end AtlasMotion
