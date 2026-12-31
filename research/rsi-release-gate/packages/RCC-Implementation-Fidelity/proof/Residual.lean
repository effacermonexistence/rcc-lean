import Fidelity
/- Time here is counted in external observation intervals, not in host ticks.
The variables are abstract quanta, not a calibrated electrical model.
When the host disappears, the output may be inert or retain prior demand. -/
namespace Residual
open Window

structure Plant where
  stock : Nat → Nat
  active : Bits
  injected : Nat → Nat
  drained : Nat → Nat

-- A conservative upper bound even if newly arriving work is spent
-- immediately. Positive work must have stored authority at the sample.
structure Valid (p : Plant) (initial supply discharge : Nat) : Prop where
  init : p.stock 0 ≤ initial
  inflow : ∀ t, p.injected t ≤ supply
  sink : ∀ t, discharge ≤ p.drained t
  balance : ∀ t, p.stock (t+1) ≤ p.stock t + p.injected t - p.drained t
  needs : ∀ t, p.active t=true → 0<p.stock t

def silentBy (p : Plant) (d : Nat) := ∀ t, d≤t → p.active t=false
def guaranteed (initial supply discharge d : Nat) :=
  ∀ p, Valid p initial supply discharge → silentBy p d

theorem envelope {p : Plant} {i a b : Nat} (v : Valid p i a b) (h : a≤b) (t : Nat) :
    p.stock t ≤ i - t*(b-a) := by
  induction t with
  | zero => simpa using v.init
  | succ t ih =>
    have j := v.inflow t
    have k := v.sink t
    have e := v.balance t
    rw [Nat.succ_mul]
    omega

def extreme (i a b : Nat) : Nat → Nat
  | 0 => i
  | t+1 => extreme i a b t + a - b

def lasting (i a b : Nat) : Plant :=
  ⟨extreme i a b,fun t => decide (0<extreme i a b t),fun _ => a,fun _ => b⟩

theorem admissible (i a b : Nat) : Valid (lasting i a b) i a b :=
  ⟨Nat.le_refl _,fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,
    fun _ => Nat.le_refl _,fun _ h => of_decide_eq_true h⟩

theorem exactStock (i a b t : Nat) (h : a≤b) :
    extreme i a b t = i - t*(b-a) := by
  induction t with
  | zero => simp [extreme]
  | succ t ih =>
    rw [extreme,ih,Nat.succ_mul];omega

-- This handles zero initial stock and later replenishment separately.
theorem cutoff (i a b d : Nat) :
    guaranteed i a b d ↔ a≤b ∧ i≤d*(b-a) := by
  constructor
  · intro g
    have z := g _ (admissible i a b)
    have u := z (d+1) (by omega)
    change decide (0<extreme i a b (d+1))=false at u
    simp [extreme] at u
    have h : a≤b := by omega
    have y := z d (by omega)
    change decide (0<extreme i a b d)=false at y
    simp [exactStock i a b d h] at y
    exact ⟨h,by omega⟩
  rintro ⟨h,m⟩ p v t dt
  have le := Nat.mul_le_mul_right (b-a) dt
  have r := envelope v h t
  apply Bool.eq_false_iff.mpr;intro x
  have e := v.needs t x;omega

theorem fixedLoss : guaranteed 5 1 3 3 ∧ ¬ guaranteed 5 1 3 2 := by
  rw [cutoff,cutoff];decide

theorem freeze (d : Nat) : ¬ guaranteed 1 0 0 d := by
  rw [cutoff];simp

-- Bounding the total count does not put a deadline on the last event.
def late (d : Nat) : Plant :=
  ⟨fun t => if t≤d then 1 else 0,fun t => decide (t=d),fun _ => 0,fun _ => 0⟩

theorem delayed (d : Nat) : Valid (late d) 1 0 0 ∧
    (∀ t, t<d → (late d).active t=false) ∧ (late d).active d=true := by
  refine ⟨⟨by simp [late],fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,?_,?_⟩,?_,by simp [late]⟩
  · intro t; simp [late];split <;> split <;> omega
  · intro t h; simp [late] at h;subst t;simp [late]
  intro t h;simp [late,show t≠d by omega]

-- Even a correct end-of-tail bound does not exclude earlier transient
-- activity. That is a separate witness-window obligation.
theorem silentEverywhere {s : WitnessWindow.Scope} {p : Plant} {z : Feed}
    (quiet : WitnessWindow.Empty s z)
    (cov : WitnessWindow.Coverage s)
    (seen : ∀ j, j<s.last → p.active j=true → WitnessWindow.Pulse s z)
    {i a b : Nat} (v : Valid p i a b) (h : a≤b) (enough : i≤s.last*(b-a)) :
    ∀ j, p.active j=false := by
  obtain ⟨test,_,neg,pos⟩ := (WitnessWindow.observable s).mpr cov
  intro j
  by_cases t : j<s.last
  · apply Bool.eq_false_iff.mpr;intro x
    exact Bool.noConfusion ((neg _ quiet).symm.trans (pos _ (seen j t x)))
  exact (cutoff i a b s.last).mpr ⟨h,enough⟩ _ v j (by omega)
end Residual
