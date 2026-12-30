import Std

/-!
  Discrete release/repair model. n counts *other* lanes (N = n+1).
  An emergency call freezes further releases. A workload b can either
  be flushed blind, or, within the installed trust rating v, by buying
  a reliable lane read at cost c and then spending b solo ticks.
  h is a one-stop shared-pulse reserve, not a renewed harm budget.
-/
namespace JointRate

def blind (n h b : Nat) : Nat := b + n * (b - h)

def CanStop (n h d c v b : Nat) : Prop :=
  blind n h b ≤ d ∨ (b ≤ v ∧ c + b ≤ d)

def limit (n h d c v : Nat) : Nat :=
  max (min d ((d+n*h)/(n+1))) (min v (d-c))

theorem stop_iff (n h d c v b : Nat) : CanStop n h d c v b ↔ b ≤ limit n h d c v := by
  have cut : blind n h b ≤ d ↔ b ≤ d ∧ b ≤ (d+n*h)/(n+1) := by
    unfold blind
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos n), Nat.mul_succ, Nat.mul_comm b n]
    by_cases z : b ≤ h
    · have := Nat.mul_le_mul_left n z
      rw [Nat.sub_eq_zero_of_le z, Nat.mul_zero]
      omega
    have : n * (b - h) + n * h = n * b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : h ≤ b)]
    omega
  unfold CanStop limit
  rw [cut]
  clear cut
  generalize (d+n*h)/(n+1) = k
  omega

abbrev Trace := Nat → Nat

-- g t = new debt in epoch t; normal repair is AFTER the interruptible peak.
def peak (g r : Trace) : Trace
  | 0 => g 0
  | t+1 => peak g r t - r t + g (t+1)

def Safe (n h d c : Nat) (g r v : Trace) : Prop :=
  ∀ t, CanStop n h d c (v t) (peak g r t) ∧
       CanStop n h d c (v t) (peak g r t - r t)

-- Public workload and a fixed installed rating throughout the epoch:
-- the pre-repair peak controls every intermediate and final subload.
theorem peak_iff (n h d c : Nat) (g r v : Trace) :
    Safe n h d c g r v ↔ ∀ t, peak g r t ≤ limit n h d c (v t) := by
  constructor
  · exact fun ok t => (stop_iff ..).mp (ok t).1
  intro ok t
  exact ⟨(stop_iff ..).mpr (ok t), (stop_iff ..).mpr (Nat.le_trans (Nat.sub_le ..) (ok t))⟩

def cum (f : Trace) : Trace
  | 0 => 0
  | t+1 => cum f t + f t

-- Busy-window identity: a release at t can use repair through t-1 only.
theorem windows (g r : Trace) (t b : Nat) :
    peak g r t ≤ b ↔ ∀ s, s ≤ t →
      cum g (t+1) + cum r s ≤ cum g s + cum r t + b := by
  induction t generalizing b with
  | zero =>
    constructor
    · intro h s e
      obtain rfl : s = 0 := by omega
      simpa [cum, peak] using h
    · intro h
      simpa [cum, peak] using h 0 (Nat.le_refl _)
  | succ t ih =>
    have eq : peak g r (t+1) ≤ b ↔
        g (t+1) ≤ b ∧ peak g r t ≤ b + r t - g (t+1) := by
      rw [peak]; omega
    rw [eq, ih, show cum g (t+1+1) = cum g (t+1) + g (t+1) from rfl, show cum r (t+1) = cum r t + r t from rfl]
    constructor
    · rintro ⟨a,w⟩ s e
      by_cases z : s ≤ t
      · have := w s z; omega
      obtain rfl : s = t+1 := by omega
      rw [show cum r (t+1) = cum r t + r t from rfl]; omega
    · intro w
      have k := w (t+1) (Nat.le_refl _)
      rw [show cum r (t+1) = cum r t + r t from rfl] at k
      refine ⟨by omega, ?_⟩
      intro s z
      have := w s (by omega); omega

theorem interval_iff (n h d c : Nat) (g r v : Trace) :
    Safe n h d c g r v ↔
    ∀ t s, s ≤ t →
      cum g (t+1) + cum r s ≤ cum g s + cum r t + limit n h d c (v t) := by
  simp only [peak_iff, windows]

def steady (q : Nat) : Trace := fun _ => q

def Rising (f : Trace) : Prop := ∀ i j, i ≤ j → f i ≤ f j

theorem cum_steady (q t : Nat) : cum (steady q) t = t*q := by
  induction t with
  | zero => simp [cum]
  | succ t ih => rw [cum, ih, Nat.succ_mul]; rfl

-- The time average is insufficient: check only prefixes *until*
-- repair can match the proposed constant rate, assuming nondecreasing
-- repair and trust. Any later peak is at most max(previous peak, q).
theorem saturated (q t : Nat) (r : Trace) (p : ∀ i, i < t → r i ≤ q) :
    peak (steady q) r t + cum r t = (t+1)*q := by
  induction t with
  | zero => simp [peak, cum, steady]
  | succ t ih =>
    have e := ih (fun i l => p i (by omega))
    have b : q ≤ peak (steady q) r t := by
      cases t <;> rw [peak] <;> unfold steady <;> omega
    have := p t (Nat.lt_succ_self t)
    rw [peak, cum, Nat.succ_mul (t+1)]
    change peak (steady q) r t - r t + q + _ = _
    omega

theorem finite_iff (n h d c q k : Nat) (r v : Trace)
    (rr : Rising r) (vv : Rising v) (caught : q ≤ r k) :
    Safe n h d c (steady q) r v ↔
    ∀ t, t ≤ k → (t+1)*q ≤ cum r t + limit n h d c (v t) := by
  constructor
  · intro a t _
    have z := (interval_iff ..).mp a t 0 (Nat.zero_le _)
    rw [cum_steady, show cum r 0 = 0 from rfl, show cum (steady q) 0 = 0 from rfl] at z
    omega
  intro a
  rw [peak_iff]
  have first : q ≤ limit n h d c (v 0) := by
    simpa [cum] using a 0 (Nat.zero_le _)
  intro t
  induction t with
  | zero => exact first
  | succ t ih =>
    by_cases b : q ≤ r t
    · have m := vv t (t+1) (Nat.le_succ _)
      have m' := vv 0 (t+1) (Nat.zero_le _)
      rw [peak]
      change peak (steady q) r t - r t + q ≤ _
      unfold limit at *
      omega
    have l : t < k := Nat.lt_of_not_ge (fun x => b (Nat.le_trans caught (rr k t x)))
    have s := saturated q (t+1) r (fun i z => Nat.le_trans (rr i t (by omega)) (by omega))
    have := a (t+1) l
    omega

-- The ceiling is computed on the supplied path; only a path independent
-- of q gives a common scalar cut for all rates.
def ceiling (n h d c : Nat) (r v : Trace) : Trace
  | 0 => limit n h d c (v 0)
  | t+1 => min (ceiling n h d c r v t)
             ((cum r (t+1) + limit n h d c (v (t+1))) / (t+1+1))

theorem ceiling_iff (n h d c q k : Nat) (r v : Trace) :
    q ≤ ceiling n h d c r v k ↔
    ∀ t, t ≤ k → (t+1)*q ≤ cum r t + limit n h d c (v t) := by
  induction k with
  | zero => simp [ceiling, cum]
  | succ k ih =>
    rw [ceiling, Nat.le_min, ih, Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm q]
    constructor
    · rintro ⟨a,b⟩ t l
      by_cases z : t ≤ k
      · exact a t z
      obtain rfl : t = k+1 := by omega
      exact b
    · exact fun w => ⟨fun t l => w t (by omega), w _ (Nat.le_refl _)⟩

theorem sharp (n h d c q k : Nat) (r v : Trace) (rr : Rising r) (vv : Rising v)
    (eventual : limit n h d c (v 0) ≤ r k) :
    Safe n h d c (steady q) r v ↔ q ≤ ceiling n h d c r v k := by
  by_cases a : q ≤ limit n h d c (v 0)
  · rw [finite_iff _ _ _ _ _ _ _ _ rr vv (Nat.le_trans a eventual), ceiling_iff]
  constructor
  · exact fun z => False.elim (a ((peak_iff ..).mp z 0))
  intro z
  have b := (ceiling_iff ..).mp z 0 (Nat.zero_le _)
  exact False.elim (a (by simpa [cum] using b))

theorem flat (n h d c q r v : Nat) :
    Safe n h d c (steady q) (steady r) (steady v) ↔
    q ≤ min (limit n h d c v) r := by
  constructor
  · intro a
    have start : q ≤ limit n h d c v := (peak_iff ..).mp a 0
    refine Nat.le_min.mpr ⟨start, ?_⟩
    let m := limit n h d c v
    have z := (interval_iff ..).mp a m 0 (Nat.zero_le _)
    simp only [cum_steady, Nat.succ_mul, Nat.zero_mul] at z
    change m*q + q + 0 ≤ 0 + m*r + m at z
    apply Classical.byContradiction
    intro l
    have e := Nat.mul_le_mul_left m (show r+1 ≤ q by omega)
    rw [Nat.mul_succ] at e
    omega
  · intro a
    have b := Nat.le_min.mp a
    apply (finite_iff n h d c q 0 _ _
       (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_refl _) b.2).mpr
    simpa [cum, steady] using b.1

-- Positive per-unit exposure bounds the gain rate; without such a
-- connection even nonzero per-update exposure permits unbounded gain.
theorem linear_price (n h d c q r v a : Nat) (ha : 0 < a) :
    Safe n h d c (steady (q*a)) (steady r) (steady v) ↔
    q ≤ min (limit n h d c v) r / a := by
  rw [flat, Nat.le_div_iff_mul_le ha]

theorem no_gain_bound :
    ∀ upper : Nat, ∃ q : Nat, upper < q ∧
      Safe 1 0 2 1 (steady (min q 1)) (steady 1) (steady 0) := by
  intro u
  refine ⟨u+1, Nat.lt_succ_self _, ?_⟩
  rw [flat]
  simp [limit]; omega

-- Installed telemetry is upgraded by gains from earlier epochs only.
def ramp (t : Nat) := 2 + 2*t
def installed (q t : Nat) := if 5 ≤ t*q then 9 else 5

theorem rising_installed (q : Nat) : Rising (installed q) := by
  intro i j l
  have := Nat.mul_le_mul_right q l
  unfold installed
  split <;> split <;> omega

theorem disconnected (q : Nat) :
    Safe 1 0 10 1 (steady q) ramp (installed q) ↔ q ≤ 3 ∨ q = 5 := by
  rw [sharp 1 0 10 1 q 2 ramp (installed q)
    (by intro i j l; unfold ramp; omega)
    (rising_installed q)
    (by simp [ramp, limit, installed]; omega)]
  simp [ceiling, cum, limit, ramp, installed]
  split <;> split <;> omega

theorem endpoint_trap :
    (∀ t, CanStop 1 0 10 1 (installed 4 t) (peak (steady 4) ramp t - ramp t)) ∧
    ¬ Safe 1 0 10 1 (steady 4) ramp (installed 4) ∧
    Safe 1 0 10 1 (steady 5) ramp (installed 5) := by
  have rem (t : Nat) : peak (steady 4) ramp t - ramp t ≤ 2 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [peak]
      change peak (steady 4) ramp t - ramp t + 4 - (2 + 2*(t+1)) ≤ 2
      omega
  refine ⟨?_, by rw [disconnected]; decide, by rw [disconnected]; decide⟩
  intro t
  left
  have := rem t
  unfold blind
  omega


-- A scalable recovery cliff. Repair capacity jumps at the second
-- epoch. Trust is installed only once *previous* gains have reached m.
def boost (m t : Nat) := if t = 0 then 1 else 2*m - 1
def unlock (m q t : Nat) := if m ≤ t*q then 2*m else 0

theorem cliff (m q : Nat) (pos : 1 ≤ m) :
    Safe 1 0 (2*m) 1 (steady q) (boost m) (unlock m q) ↔
    2*q ≤ m+1 ∨ q = m := by
  have a : Rising (boost m) := by
    intro i j l
    unfold boost
    split <;> split <;> omega
  have b : Rising (unlock m q) := by
    intro i j l
    have := Nat.mul_le_mul_right q l
    unfold unlock
    split <;> split <;> omega
  have z : ¬ m ≤ 0 := by omega
  rw [sharp 1 0 (2*m) 1 q 1 _ _ a b (by simp [limit, boost, unlock, z]; omega)]
  simp [ceiling, cum, limit, boost, unlock, z]
  split <;> omega

theorem broad_trap (m q : Nat) (over : m+1 < 2*q) (below : q < m) :
    (∀ t, CanStop 1 0 (2*m) 1 (unlock m q t)
         (peak (steady q) (boost m) t - boost m t)) ∧
    ¬ Safe 1 0 (2*m) 1 (steady q) (boost m) (unlock m q) ∧
    Safe 1 0 (2*m) 1 (steady m) (boost m) (unlock m m) := by
  have rem (t : Nat) : peak (steady q) (boost m) t - boost m t ≤ m := by
    induction t with
    | zero => simp [peak, boost, steady]; omega
    | succ t ih =>
      rw [peak]
      change peak (steady q) (boost m) t - boost m t + q - boost m (t+1) ≤ m
      rw [show boost m (t+1) = 2*m - 1 from if_neg (Nat.succ_ne_zero _)]
      omega
  refine ⟨?_, by rw [cliff _ _ (by omega)]; omega, by rw [cliff _ _ (by omega)]; omega⟩
  intro t
  left
  have := rem t
  simp only [blind, Nat.sub_zero, Nat.one_mul]
  omega


-- Normal repair is boost m, observation rating is any nondecreasing
-- function F of previously realized gain. In this family only the
-- second interruptible peak can create an interior hole.
theorem menu (m q : Nat) (pos : 1 ≤ m) (F : Trace)
    (start : F 0 = 0) (mono : Rising F) :
    Safe 1 0 (2*m) 1 (steady q) (boost m) (fun t => F (t*q)) ↔
    q ≤ m ∧ (2*q ≤ m+1 ∨ 2*q ≤ F q+1) := by
  have a : Rising (boost m) := by
    intro i j l
    unfold boost
    split <;> split <;> omega
  have b : Rising (fun t => F (t*q)) := by
    intro i j l
    exact mono _ _ (Nat.mul_le_mul_right q l)
  rw [sharp 1 0 (2*m) 1 q 1 _ _ a b (by simp [limit, boost, start]; omega)]
  simp [ceiling, cum, limit, boost, start]
  omega

-- Representation theorem, not a claim about learned ratings.
-- The construction differs by only one unit from a linear ramp.
theorem represent (m : Nat) (pos : 1 ≤ m) (P : Nat → Bool) :
    ∃ F : Trace, F 0 = 0 ∧ Rising F ∧ (∀ x, F x ≤ 2*m-1) ∧
      ∀ q, Safe 1 0 (2*m) 1 (steady q) (boost m) (fun t => F (t*q)) ↔
      q ≤ m ∧ (2*q ≤ m+1 ∨ P q = true) := by
  let F : Trace := fun x => min (2*m-1) (if P x then 2*x-1 else 2*x-2)
  have z : F 0 = 0 := by unfold F; split <;> omega
  have mono : Rising F := by
    intro i j l
    by_cases e : i = j
    · rw [e]; exact Nat.le_refl _
    unfold F
    split <;> split <;> omega
  refine ⟨F, z, mono, fun _ => Nat.min_le_left _ _, ?_⟩
  intro q
  rw [menu _ _ pos F z mono]
  unfold F
  cases u : P q <;> simp <;> omega

end JointRate
