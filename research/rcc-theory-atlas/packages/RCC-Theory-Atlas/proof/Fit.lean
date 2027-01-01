import Std

/-! Integer sampling of the *product* model in /experimental-fit-layer §2,
corresponding to /fep §3, /observerembedded §2, /rod §1. FEP §5 is
formalized independently of any unprovided map from samples to scores. -/
namespace AtlasFit

structure Params where
  amp : Nat
  freq : Nat
  base : Nat
  deriving DecidableEq

def Valid (x : Params) : Prop :=
  0 < x.amp ∧ 0 < x.freq ∧ 2 ≤ x.base

/-- Additional restriction for recovery: one representative per nonzero
    quarter-turn frequency class. This is not an assumption in the source. -/
def Restricted (x : Params) : Prop :=
  Valid x ∧ (x.freq = 1 ∨ x.freq = 3)

def sine (j : Nat) : Int :=
  if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0

/-- Time n; F=freq*π/2, D=1/log(base). Read the pair as a fraction.
    No assumption of access to an unreduced denominator in identification. -/
def sample (x : Params) (n : Nat) : Int × Nat :=
  ((x.amp : Int) * sine (x.freq*n), x.base^n)

def equalAt (x y : Params) (n : Nat) : Prop :=
  (sample x n).1 * ((sample y n).2 : Int) =
  (sample y n).1 * ((sample x n).2 : Int)

theorem valid_den (x : Params) (h : Valid x) (n : Nat) : 0 < (sample x n).2 :=
  Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.2.2)

def alias (x : Params) (k : Nat) : Params := {x with freq := x.freq + 4*k}

theorem alias_sample (x : Params) (k : Nat) : sample (alias x k) = sample x := by
  funext n
  simp only [sample, alias, sine, Nat.add_mul, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Every deterministic postprocessing, including any global optimizer on
    these data, is identically driven by all aliases. -/
theorem alias_under_processing {Y : Type} (process : (Nat → Int × Nat) → Y)
    (x : Params) (k : Nat) : process (sample (alias x k)) = process (sample x) := by
  rw [alias_sample]

theorem no_universal_recovery :
    ¬ ∃ fit : (Nat → Int × Nat) → Params, ∀ x, Valid x → fit (sample x) = x := by
  rintro ⟨fit, h⟩
  let x : Params := ⟨1,1,2⟩
  have h₁ := h x (by unfold Valid; dsimp [alias, x]; decide)
  have h₂ := h (alias x 1) (by unfold Valid; dsimp [alias, x]; decide)
  rw [alias_sample, h₁] at h₂
  have hf := congrArg Params.freq h₂
  change 1 = 5 at hf
  contradiction

/-- A nonzero continuous amplitude does not prevent a zero sampled grid.
    Amplitude and decay base can both differ when F is π. -/
theorem blind_grid (a b d e n : Nat) :
    equalAt ⟨a,2,d⟩ ⟨b,2,e⟩ n := by
  have hz : sine (2*n) = 0 := by
    unfold sine
    split <;> first | omega | split <;> omega
  simp only [equalAt, sample, hz, Int.mul_zero, Int.zero_mul]

theorem restricted_abs (x : Params) (hx : Restricted x) (t : Nat) (ht : t=1 ∨ t=3) :
    (sample x t).1.natAbs = x.amp := by
  have hs : (sine (x.freq*t)).natAbs = 1 := by
    rcases hx.2 with h|h <;> rcases ht with rfl|rfl <;> rw [h] <;> decide
  change ((x.amp : Int) * sine (x.freq*t)).natAbs = _
  rw [Int.natAbs_mul, hs, Int.natAbs_ofNat, Nat.mul_one]

theorem cross_amplitude (x y : Params) (hx : Restricted x) (hy : Restricted y)
    (t : Nat) (ht : t=1 ∨ t=3) (h : equalAt x y t) :
    x.amp * y.base^t = y.amp * x.base^t := by
  have he := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, restricted_abs x hx t ht, restricted_abs y hy t ht,
      Int.natAbs_ofNat, Int.natAbs_ofNat] at he
  exact he

theorem identify_base_amplitude (a b d e : Nat) (ha : 0 < a) (he : 0 < e)
    (h₁ : a*e = b*d) (h₃ : a*e^3 = b*d^3) : d = e ∧ a = b := by
  rw [Nat.pow_succ, Nat.pow_succ d 2, Nat.mul_comm (e^2) e, Nat.mul_comm (d^2) d,
    ← Nat.mul_assoc, ← Nat.mul_assoc, ← h₁] at h₃
  have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha he) h₃
  have hd := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hh
  rw [← hd] at h₁
  exact ⟨hd.symm, Nat.eq_of_mul_eq_mul_right he h₁⟩

/-- No direct observation of the parameters or encoding is used:
    only equality of two *values* by cross multiplication. -/
theorem identify_iff (x y : Params) (hx : Restricted x) (hy : Restricted y) :
    equalAt x y 1 ∧ equalAt x y 3 ↔ x = y := by
  constructor
  · rintro ⟨h₁,h₃⟩
    have h := cross_amplitude x y hx hy 1 (.inl rfl) h₁
    rw [Nat.pow_one, Nat.pow_one] at h
    obtain ⟨hd,ha⟩ := identify_base_amplitude x.amp y.amp x.base y.base hx.1.1
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) hy.1.2.2) h
      (cross_amplitude x y hx hy 3 (.inr rfl) h₃)
    have hpos : 0 < (x.amp : Int) * (y.base : Int) :=
      Int.mul_pos (Int.ofNat_pos.mpr hx.1.1)
        (Int.ofNat_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) hy.1.2.2))
    have hf : x.freq = y.freq := by
      simp only [equalAt, sample, Nat.mul_one, Nat.pow_one, hd, ← ha] at h₁
      have s₁ : sine 1 = 1 := by decide
      have s₃ : sine 3 = -1 := by decide
      rcases hx.2 with hₓ|hₓ <;> rcases hy.2 with hᵧ|hᵧ <;>
        simp only [hₓ,hᵧ,s₁,s₃,Int.mul_one,Int.mul_neg_one,Int.neg_mul] at h₁ <;> omega
    cases x
    cases y
    simp_all only [Params.mk.injEq, and_self]
  · rintro rfl
    exact ⟨rfl,rfl⟩

/-- Canonicalize by sampling period, not by estimator choice. -/
def reprParams (x : Params) : Params := {x with freq := x.freq % 4}

theorem reduce_sample (x : Params) : sample (reprParams x) = sample x := by
  have h : alias (reprParams x) (x.freq / 4) = x := by
    unfold alias reprParams
    simp only [Nat.mod_add_div]
  calc
    _ = sample (alias (reprParams x) (x.freq / 4)) := (alias_sample _ _).symm
    _ = _ := congrArg sample h

theorem reduced_valid (x : Params) (hx : Valid x) (ho : x.freq % 2 = 1) :
    Restricted (reprParams x) := by
  refine ⟨⟨hx.1, ?_, hx.2.2⟩, ?_⟩ <;> simp only [reprParams] <;> omega

/-- Complete sample equivalence on all positive odd frequencies:
    only the frequency class is lost. -/
theorem odd_equivalence (x y : Params) (hx : Valid x) (hy : Valid y)
    (ox : x.freq % 2 = 1) (oy : y.freq % 2 = 1) :
    (∀ t, equalAt x y t) ↔ reprParams x = reprParams y := by
  constructor
  · intro h
    apply (identify_iff _ _ (reduced_valid x hx ox) (reduced_valid y hy oy)).mp
    simp only [equalAt, reduce_sample]
    exact ⟨h 1,h 3⟩
  · intro h t
    have he : sample x = sample y := by
      rw [← reduce_sample x, ← reduce_sample y, h]
    unfold equalAt
    rw [he]

/-- For any fixed sample time, use A=d^t with two different bases.
    Thus two is the minimum number of fixed samples needed on this class. -/
theorem single_ambiguity (t : Nat) :
    ∃ x y, Restricted x ∧ Restricted y ∧ x ≠ y ∧ equalAt x y t := by
  refine ⟨⟨2^t,1,2⟩,⟨3^t,1,3⟩,
    ⟨⟨Nat.pow_pos (by decide),by simp,by simp⟩,.inl rfl⟩,
    ⟨⟨Nat.pow_pos (by decide),by simp,by simp⟩,.inl rfl⟩, ?_, ?_⟩
  · intro h
    have hh := congrArg Params.base h
    change 2 = 3 at hh
    contradiction
  · simp only [equalAt,sample]
    rw [Int.mul_right_comm, Int.mul_comm ((2^t : Nat) : Int), Int.mul_right_comm]

/-- FEP §5: three input features. Their measurement is not derived from
    the harmonic model. Natural-valued features model a finite-resolution readout. -/
structure Features where
  drift : Nat
  visibility : Nat
  error : Nat
  deriving DecidableEq

def passes (score : Features → Int) (panel : List Features) : Bool :=
  panel.all (fun x => decide (0 < score x))

theorem passes_iff (score : Features → Int) (panel : List Features) :
    passes score panel = true ↔ ∀ x ∈ panel, 0 < score x := by
  simp [passes, List.all_eq_true]

theorem rule_matters (x : Features) (rest : List Features) :
    passes (fun _ => 1) (x::rest) = true ∧
    passes (fun _ => 0) (x::rest) = false := by
  constructor
  · rw [passes_iff]
    intro _ _
    decide
  · rfl

/-- A finite panel licenses a universal test for *all* unrestricted f
    iff it covers every feature tuple actually realized in the target.
    This is coverage of possible inputs, not merely sample size. -/
theorem certification_iff {O : Type} (readout : O → Features) (panel : List Features) :
    (∀ score : Features → Int, passes score panel = true → ∀ o, 0 < score (readout o)) ↔
    (∀ o, readout o ∈ panel) := by
  constructor
  · intro h o
    by_cases hm : readout o ∈ panel
    · exact hm
    · let score : Features → Int := fun x => if x = readout o then 0 else 1
      have hp : passes score panel = true := by
        rw [passes_iff]
        intro x hx
        have hn : x ≠ readout o := by intro he; rw [he] at hx; contradiction
        simp [score, hn]
      have hh := h score hp o
      simp [score] at hh
  · intro hc score hp o
    exact (passes_iff score panel).mp hp _ (hc o)

end AtlasFit
