import Std

namespace AtlasMind

/- DLCA-U §3, §5. Additional model: synchronous, nonnegative rational,
   two-channel linear update, common denominator m. The off-diagonal
   numerators u,v already include the coupling factor. -/
namespace DLCA

def below (m a d u v : Nat) : Prop := u*v < (m-a)*(m-d)

def contracts (m a d u v : Nat) : Prop :=
  ∃ x y : Nat, 0 < x ∧ 0 < y ∧ a*x + u*y < m*x ∧ v*x + d*y < m*y

theorem row_balance (m a d u v : Nat) (ha : a < m) :
    a*((m-d)+u) + u*((m-a)+v) + (m-a)*(m-d) =
    m*((m-d)+u) + u*v := by
  have h := congrArg (fun k => k*((m-d)+u)) (Nat.add_sub_of_le (Nat.le_of_lt ha))
  dsimp at h
  rw [Nat.add_mul, Nat.mul_add (m-a), Nat.mul_comm (m-a) u] at h
  rw [Nat.mul_add u]
  omega

theorem threshold (m a d u v : Nat) (ha : a < m) (hd : d < m) :
    contracts m a d u v ↔ below m a d u v := by
  unfold contracts below
  constructor
  · rintro ⟨x,y,_,_,hx,hy⟩
    have h₁ : u*y < (m-a)*x := by
      have h := congrArg (fun k => k*x) (Nat.add_sub_of_le (Nat.le_of_lt ha))
      dsimp at h
      rw [Nat.add_mul] at h
      omega
    have h₂ : v*x < (m-d)*y := by
      have h := congrArg (fun k => k*y) (Nat.add_sub_of_le (Nat.le_of_lt hd))
      dsimp at h
      rw [Nat.add_mul] at h
      omega
    have h := Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
    apply Nat.lt_of_mul_lt_mul_right (a := x*y)
    calc
      _ = u*y*(v*x) := by ac_rfl
      _ < (m-a)*x*((m-d)*y) := h
      _ = _ := by ac_rfl
  · intro h
    refine ⟨(m-d)+u,(m-a)+v, Nat.add_pos_left (Nat.sub_pos_of_lt hd) _,
      Nat.add_pos_left (Nat.sub_pos_of_lt ha) _, ?_, ?_⟩
    · have eq := row_balance m a d u v ha
      omega
    · have eq := row_balance m d a v u hd
      rw [Nat.mul_comm (m-d) (m-a), Nat.mul_comm v u] at eq
      omega

theorem critical (m a d u v : Nat) (ha : a < m) (hd : d < m)
    (he : u*v = (m-a)*(m-d)) :
    ∃ x y : Nat, 0 < x ∧ 0 < y ∧ a*x + u*y = m*x ∧ v*x + d*y = m*y := by
  have h₁ := row_balance m a d u v ha
  have h₂ := row_balance m d a v u hd
  rw [Nat.mul_comm (m-d) (m-a), Nat.mul_comm v u] at h₂
  exact ⟨(m-d)+u,(m-a)+v, Nat.add_pos_left (Nat.sub_pos_of_lt hd) _,
    Nat.add_pos_left (Nat.sub_pos_of_lt ha) _, by omega, by omega⟩

theorem supercritical (m a d u v : Nat) (ha : a < m) (hd : d < m)
    (he : (m-a)*(m-d) < u*v) :
    ∃ x y : Nat, 0 < x ∧ 0 < y ∧ m*x < a*x + u*y ∧ m*y < v*x + d*y := by
  have h₁ := row_balance m a d u v ha
  have h₂ := row_balance m d a v u hd
  rw [Nat.mul_comm (m-d) (m-a), Nat.mul_comm v u] at h₂
  exact ⟨(m-d)+u,(m-a)+v, Nat.add_pos_left (Nat.sub_pos_of_lt hd) _,
    Nat.add_pos_left (Nat.sub_pos_of_lt ha) _, by omega, by omega⟩

theorem common_factor (m a d u v x y : Nat) (hx : 0 < x) (hy : 0 < y)
    (h₁ : a*x + u*y < m*x) (h₂ : v*x + d*y < m*y) :
    ∃ k : Nat, k < (x*y)*m ∧ (x*y)*(a*x + u*y) ≤ k*x ∧
      (x*y)*(v*x + d*y) ≤ k*y := by
  let p := (a*x+u*y)*y
  let q := (v*x+d*y)*x
  refine ⟨max p q, Nat.max_lt.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · unfold p
    calc
      _ < m*x*y := Nat.mul_lt_mul_of_pos_right h₁ hy
      _ = _ := by ac_rfl
  · unfold q
    calc
      _ < m*y*x := Nat.mul_lt_mul_of_pos_right h₂ hx
      _ = _ := by ac_rfl
  · calc
      _ = p*x := by unfold p; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  · calc
      _ = q*y := by unfold q; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)

def step (a d u v : Nat) (z : Nat × Nat) : Nat × Nat :=
  (a*z.1 + u*z.2, v*z.1 + d*z.2)

def trajectory (a d u v : Nat) (z : Nat × Nat) : Nat → Nat × Nat
  | 0 => z
  | n+1 => step a d u v (trajectory a d u v z n)

theorem row_bound (s t k q a u x y p r : Nat)
    (hx : s*p ≤ t*x) (hy : s*r ≤ t*y) (h : q*(a*x + u*y) ≤ k*x) :
    s*q*(a*p + u*r) ≤ t*k*x := by
  calc
    _ = q*(a*(s*p) + u*(s*r)) := by simp only [Nat.mul_add]; ac_rfl
    _ ≤ q*(a*(t*x) + u*(t*y)) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    _ = t*(q*(a*x + u*y)) := by simp only [Nat.mul_add]; ac_rfl
    _ ≤ t*(k*x) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem iterate_bound (a d u v x y k q : Nat) (z : Nat × Nat)
    (hx : z.1 ≤ x) (hy : z.2 ≤ y)
    (h₁ : q*(a*x + u*y) ≤ k*x) (h₂ : q*(v*x + d*y) ≤ k*y) (n : Nat) :
    q^n*(trajectory a d u v z n).1 ≤ k^n*x ∧
    q^n*(trajectory a d u v z n).2 ≤ k^n*y := by
  induction n with
  | zero => simpa [trajectory] using And.intro hx hy
  | succ n ih =>
    simp only [trajectory, step, Nat.pow_succ]
    rw [Nat.add_comm (v*_) (d*_)]
    rw [Nat.add_comm (v*x) (d*y)] at h₂
    exact ⟨row_bound _ _ _ _ _ _ _ _ _ _ ih.1 ih.2 h₁,
      row_bound _ _ _ _ _ _ _ _ _ _ ih.2 ih.1 h₂⟩

-- A subcritical system can still amplify one coordinate on the first step.
theorem transient :
    contracts 10 4 2 8 1 ∧ 10 < (step 4 2 8 1 (1,1)).1 := by
  constructor
  · apply (threshold 10 4 2 8 1 (by decide) (by decide)).mpr
    unfold below
    decide
  · decide

-- Supercriticality does not imply growth of every signed perturbation.
def signedExample (x y : Int) : Int × Int := (2*x + 3*y, 3*x + 2*y)

theorem decaying_direction (t : Int) :
    (4-2 : Nat)*(4-2) < 3*3 ∧ signedExample t (-t) = (-t,t) := by
  exact ⟨by decide, by unfold signedExample; congr 1 <;> omega⟩

end DLCA

/- ISEI §§3–7. The five specification slots are kept separate.
   A reboot consumes only an external observation; the anchor is fixed.
   A suffix is an arbitrary sequence of future inputs. -/
namespace ISEI

structure Profile where
  expressive : Nat
  rcc : Nat
  boundary : Nat
  observer : Nat
  continuity : Nat
  deriving DecidableEq

def score (p : Profile) : Nat :=
  p.expressive + p.rcc + p.boundary + p.observer + p.continuity

def replay {S A : Type} (step : S → A → S) (s : S) : List A → S
  | [] => s
  | x :: xs => replay step (step s x) xs

def coherent {S A : Type} (step : S → A → S) (profile : S → Profile) : Prop :=
  ∀ (s t : S), profile s = profile t → ∀ a : A, profile (step s a) = profile (step t a)

def restored {S A O : Type} (step : S → A → S) (profile : S → Profile)
    (observe : S → O) (reset : O → S) : Prop :=
  ∀ (s : S) (xs : List A),
    profile (replay step (reset (observe s)) xs) = profile (replay step s xs)

theorem suffix_eq {S A : Type} (step : S → A → S) (profile : S → Profile)
    (h : coherent step profile) (s t : S) (e : profile s = profile t) (xs : List A) :
    profile (replay step s xs) = profile (replay step t xs) := by
  induction xs generalizing s t with
  | nil => exact e
  | cons a xs ih => exact ih _ _ (h s t e a)

-- No reset function can distinguish a pair sharing the same external cue.
theorem necessary {S A O : Type} {step : S → A → S} {profile : S → Profile}
    {observe : S → O} {reset : O → S} (h : restored step profile observe reset)
    (s t : S) (e : observe s = observe t) (xs : List A) :
    profile (replay step s xs) = profile (replay step t xs) := by
  have hs := h s xs
  rw [e] at hs
  exact hs.symm.trans (h t xs)

-- Given a choice of representative for each possible cue, this is exact.
theorem reboot_iff {S A O : Type} (step : S → A → S) (profile : S → Profile)
    (observe : S → O) (pick : O → S) (rightInv : ∀ o, observe (pick o) = o) :
    (∃ reset, restored step profile observe reset) ↔
    (∀ s t, observe s = observe t → ∀ xs : List A,
      profile (replay step s xs) = profile (replay step t xs)) := by
  constructor
  · rintro ⟨_, h⟩
    exact necessary h
  · intro h
    exact ⟨pick, fun s xs => h _ s (rightInv (observe s)) xs⟩

theorem reboot_local_iff {S A O : Type} (step : S → A → S) (profile : S → Profile)
    (observe : S → O) (pick : O → S) (rightInv : ∀ o, observe (pick o) = o)
    (h : coherent step profile) :
    (∃ reset, restored step profile observe reset) ↔
      ∀ s t, observe s = observe t → profile s = profile t := by
  rw [reboot_iff step profile observe pick rightInv]
  exact ⟨fun k s t e => k s t e [], fun k s t e => suffix_eq step profile h s t (k s t e)⟩

def profileA : Profile := ⟨2,1,1,1,1⟩
def profileB : Profile := ⟨1,1,1,2,1⟩

theorem additive_collision :
    score profileA = score profileB ∧ profileA ≠ profileB := by decide

-- The profile is identical before the first input, different afterward.
def visible (s : Bool × Bool) : Profile := if s.2 then profileA else profileB
def observe (s : Bool × Bool) : Bool := s.2
def reveal (s : Bool × Bool) (_ : Unit) : Bool × Bool := (s.1,s.1)

theorem insufficient_present :
    (∀ s t, observe s = observe t → visible s = visible t) ∧
    ¬ ∃ reset, restored reveal visible observe reset := by
  constructor
  · intro s t e
    unfold observe at e
    unfold visible
    rw [e]
  · rintro ⟨_,h⟩
    exact additive_collision.2 (necessary h (true,false) (false,false) rfl [()])

theorem fixed_anchor_fails :
    ¬ ∃ reset, restored reveal visible (fun _ => ()) reset := by
  rintro ⟨_,h⟩
  exact additive_collision.2 (necessary h (true,true) (false,false) rfl [])

end ISEI

/- TALEK §§1–3. Integer sample n, common denominator 2^n.
   Split and coherent ensembles have exactly the same active count. -/
namespace Talek

def phase : Nat → Int
  | 0 => 1
  | n+1 => -phase n

theorem unit_phase (n : Nat) : (phase n).natAbs = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [phase, Int.natAbs_neg, ih]

theorem envelope (xs : List Int) (A : Nat) (h : ∀ x ∈ xs, Int.natAbs x ≤ A) :
    xs.sum.natAbs ≤ xs.length * A := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy))))

theorem fixed_count_decay (N k n : Nat) (xs : List Int)
    (u : ∀ x ∈ xs, Int.natAbs x ≤ 1) (h : xs.length ≤ N) (late : k*N ≤ n) :
    k * xs.sum.natAbs < 2^n := by
  have h₁ := envelope xs 1 u
  rw [Nat.mul_one] at h₁
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left k (Nat.le_trans h₁ h)) late)
    Nat.lt_two_pow_self

theorem copies_sum (x : Int) (n : Nat) :
    (List.replicate n x).sum = (n : Int)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Int.ofNat_succ, Int.add_mul, Int.one_mul,
      Int.add_comm]

theorem union_sum (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

def synced (n : Nat) : List Int := List.replicate (2 * 4^n) (phase n)
def opposite (n : Nat) : List Int :=
  List.replicate (4^n) (phase n) ++ List.replicate (4^n) (-phase n)

theorem same_count (n : Nat) : (synced n).length = (opposite n).length := by
  simp only [synced, opposite, List.length_replicate, List.length_append]
  omega

theorem synchronized_mass (n : Nat) :
    (synced n).sum.natAbs = (2 * 2^n) * 2^n := by
  rw [synced, copies_sum, Int.natAbs_mul, Int.natAbs_ofNat, unit_phase, Nat.mul_one,
    Nat.mul_assoc, ← Nat.mul_pow]

theorem unbounded (cap : Nat) : ∃ n, cap * 2^n < (synced n).sum.natAbs := by
  refine ⟨cap, ?_⟩
  rw [synchronized_mass]
  have h : cap < 2^cap := Nat.lt_two_pow_self
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

theorem cancellation (n : Nat) : (opposite n).sum = 0 := by
  rw [opposite, union_sum, copies_sum, copies_sum, Int.mul_neg, Int.add_right_neg]

-- 1D discrete analogue. A point trace alone cannot identify spatial divergence.
def divergenceAtZero (field : Nat → Nat → Int) (t : Nat) : Int := field 1 t - field 0 t
def extend (trace slope : Nat → Int) (x t : Nat) : Int := trace t + (x : Int)*slope t

theorem arbitrary_divergence (trace slope : Nat → Int) :
    ∃ field : Nat → Nat → Int, (∀ t, field 0 t = trace t) ∧
      ∀ t, divergenceAtZero field t = slope t := by
  exact ⟨extend trace slope, by intro t; simp [extend],
    by intro t; simp [divergenceAtZero, extend]; omega⟩

end Talek
end AtlasMind
