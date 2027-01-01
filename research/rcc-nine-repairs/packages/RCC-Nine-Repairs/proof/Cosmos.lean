import Std

namespace AtlasCosmos

/- OUFT §§3,7. A view is a function on possible scenes. The relation
   "retains" is directional: a decoder recovers the second view from the first. -/
def Retains {X A B : Type} (frame : X → A) (view : X → B) : Prop :=
  ∃ read : A → B, ∀ x, read (frame x) = view x

def joint {X A B : Type} (u : X → A) (v : X → B) (x : X) : A × B :=
  (u x, v x)

theorem retains_trans {X A B D : Type} {a : X → A} {b : X → B} {d : X → D}
    (hab : Retains a b) (hbd : Retains b d) : Retains a d := by
  obtain ⟨r, hr⟩ := hab
  obtain ⟨s, hs⟩ := hbd
  exact ⟨fun y => s (r y), fun x => (congrArg s (hr x)).trans (hs x)⟩

theorem joint_retains {X A B : Type} (u : X → A) (v : X → B) :
    Retains (joint u v) u ∧ Retains (joint u v) v :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

theorem least_joint {X A B D : Type} (u : X → A) (v : X → B) (f : X → D) :
    Retains f (joint u v) ↔ Retains f u ∧ Retains f v := by
  constructor
  · intro h
    exact ⟨retains_trans h (joint_retains u v).1, retains_trans h (joint_retains u v).2⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨fun y => (r y, s y), fun x => Prod.ext (hr x) (hs x)⟩

theorem same_view {X A B : Type} {f : X → A} {u : X → B} (h : Retains f u)
    {x y : X} (e : f x = f y) : u x = u y := by
  obtain ⟨r, hr⟩ := h
  rw [← hr x, ← hr y, e]

-- Boolean hypotheses are recoverable from the frame exactly on constant fibers.
-- This is representability, not an algorithm for arbitrary observations.
theorem hypothesis_criterion {X A : Type} (f : X → A) (p : X → Bool) :
    Retains f p ↔ ∀ x y, f x = f y → p x = p y := by
  constructor
  · exact fun h _ _ e => same_view h e
  · intro h
    classical
    refine ⟨fun a => decide (∃ y, f y = a ∧ p y = true), ?_⟩
    intro x
    cases hx : p x with
    | true => exact decide_eq_true ⟨x, rfl, hx⟩
    | false =>
      apply decide_eq_false
      rintro ⟨y, e, hy⟩
      have bad := h y x e
      simp [hx, hy] at bad

abbrev Scene := Bool × Bool × Bool

def firstView (x : Scene) : Bool := x.1
def secondView (x : Scene) : Bool := x.2.1
def backstage (x : Scene) : Bool := x.2.2

theorem coexists_not_fused :
    Retains (joint firstView secondView) firstView ∧
    Retains (joint firstView secondView) secondView ∧
    ¬ Retains firstView secondView ∧ ¬ Retains secondView firstView := by
  refine ⟨(joint_retains _ _).1, (joint_retains _ _).2, ?_, ?_⟩
  · intro h
    have e := same_view h (x := (false, false, false)) (y := (false, true, false)) rfl
    exact Bool.false_ne_true e
  · intro h
    have e := same_view h (x := (false, false, false)) (y := (true, false, false)) rfl
    exact Bool.false_ne_true e

theorem joint_blind_spot : ¬ Retains (joint firstView secondView) backstage := by
  intro h
  have e := same_view h (x := (false, false, false)) (y := (false, false, true)) rfl
  exact Bool.false_ne_true e

theorem richer_frame_not_minimal :
    Retains (fun x : Scene => x) (joint firstView secondView) ∧
    ¬ Retains (joint firstView secondView) (fun x : Scene => x) := by
  refine ⟨⟨joint firstView secondView, fun _ => rfl⟩, ?_⟩
  intro h
  exact joint_blind_spot (retains_trans h ⟨backstage, fun _ => rfl⟩)

-- In contrast to the independent backstage bit, a derived premise is readable.
theorem agreement_readable :
    Retains (joint firstView secondView) (fun x => firstView x == secondView x) :=
  ⟨fun b => b.1 == b.2, fun _ => rfl⟩

theorem no_binary_joint (f : Scene → Bool) :
    ¬ (Retains f firstView ∧ Retains f secondView) := by
  intro h
  have hj := (least_joint _ _ f).mpr h
  let x : Scene := (false, false, false)
  let y : Scene := (false, true, false)
  let z : Scene := (true, false, false)
  have xy : f x ≠ f y := fun e => Bool.false_ne_true (congrArg Prod.snd (same_view hj e))
  have xz : f x ≠ f z := fun e => Bool.false_ne_true (congrArg Prod.fst (same_view hj e))
  have yz : f y ≠ f z := fun e => Bool.false_ne_true (congrArg Prod.fst (same_view hj e))
  cases hx : f x <;> cases hy : f y <;> cases hz : f z <;> simp_all

/- TDR §§1–4. The perturbation triple is packaged as D.
   The void and tension states are assumed to share a carrier. -/
structure Engine (W P C R D : Type) where
  F : W → D → W
  G : W → C → P
  H : P → R → W

def reset {W P C R D : Type} (m : Engine W P C R D) (c : C) (r : R) (w : W) : W :=
  m.H (m.G w c) r

def cycleStep {W P C R D : Type} (m : Engine W P C R D)
    (c : C) (r : R) (d : D) (w : W) : W :=
  m.F (reset m c r w) d

theorem two_updates_iff {W P C R D : Type} (m : Engine W P C R D)
    (c : C) (r : R) (d : D)
    (inj : ∀ a b, m.F a d = m.F b d → a = b) :
    (∀ w, cycleStep m c r d w = m.F w d) ↔ (∀ w, reset m c r w = w) := by
  constructor
  · exact fun h w => inj _ _ (h w)
  · intro h w
    unfold cycleStep
    rw [h w]

-- If both equations apply at the same clock tick with injective F,
-- the purpose map cannot identify distinct tensions at that input.
theorem compatibility_forces_separation {W P C R D : Type} (m : Engine W P C R D)
    (c : C) (r : R) (d : D)
    (inj : ∀ a b, m.F a d = m.F b d → a = b)
    (both : ∀ w, cycleStep m c r d w = m.F w d) :
    ∀ a b, m.G a c = m.G b c → a = b := by
  have idreset := (two_updates_iff m c r d inj).mp both
  intro a b e
  calc
    a = reset m c r a := (idreset a).symm
    _ = reset m c r b := congrArg (fun p => m.H p r) e
    _ = b := idreset b

def run {W : Type} (step : W → W) (start : W) : Nat → W
  | 0 => start
  | n + 1 => step (run step start n)

theorem full_reset_freezes_samples {W P C R D : Type} (m : Engine W P C R D)
    (c : C) (r : R) (d : D) (v : W) (erase : ∀ p, m.H p r = v) (w : W) (n : Nat) :
    run (cycleStep m c r d) w (n + 1) = m.F v d := by
  rw [run]
  unfold cycleStep reset
  exact congrArg (fun x => m.F x d) (erase _)

theorem no_two_cycle_under_erasure {W P C R D : Type} (m : Engine W P C R D)
    (c : C) (r : R) (d : D) (v : W) (erase : ∀ p, m.H p r = v)
    (a b : W) (ab : cycleStep m c r d a = b) (ba : cycleStep m c r d b = a) :
    a = b := by
  simp only [cycleStep, reset, erase] at ab ba
  exact ba.symm.trans ab

def driven {W P C R D : Type} (m : Engine W P C R D) (cs : Nat → C)
    (rs : Nat → R) (ds : Nat → D) (w : W) : Nat → W
  | 0 => w
  | n + 1 => cycleStep m (cs n) (rs n) (ds n) (driven m cs rs ds w n)

theorem driven_after_full_reset {W P C R D : Type} (m : Engine W P C R D)
    (cs : Nat → C) (rs : Nat → R) (ds : Nat → D) (w : W) (v : W)
    (erase : ∀ p r, m.H p r = v) (n : Nat) :
    driven m cs rs ds w (n + 1) = m.F v (ds n) := by
  rw [driven]
  unfold cycleStep reset
  exact congrArg (fun x => m.F x (ds n)) (erase _ _)

abbrev Perturbation := Bool × Bool × Bool

def calm : Perturbation := (false, false, false)

def quietEngine : Engine Bool Bool Unit Unit Perturbation where
  F w _ := w
  G w _ := w
  H _ _ := false

def relightEngine : Engine Bool Bool Unit Unit Perturbation where
  F w _ := !w
  G w _ := w
  H _ _ := false

theorem open_closed_mismatch :
    cycleStep quietEngine () () calm true ≠ quietEngine.F true calm := by decide +kernel

theorem no_automatic_reignition (n : Nat) :
    run (cycleStep quietEngine () () calm) true (n + 1) = false :=
  full_reset_freezes_samples quietEngine () () calm false (fun _ => rfl) true n

theorem reignition_without_sample_motion (n : Nat) :
    reset relightEngine () () true = false ∧
    run (cycleStep relightEngine () () calm) true (n + 1) = true :=
  ⟨rfl, full_reset_freezes_samples relightEngine () () calm false (fun _ => rfl) true n⟩

def toyCost (p : Bool) : Nat := if p then 1 else 0

theorem purpose_not_necessarily_minimal :
    toyCost false < toyCost (relightEngine.G true ()) := by decide +kernel


/- Collapse Cosmology §§2–6. Unit time and unit volume, integral counts.
   The clock is a cumulative sum. Energy units and empirical dynamics
   are not inferred from it. -/
def events : List Nat → Nat
  | [] => 0
  | a :: t => a + events t

def squares : List Nat → Nat
  | [] => 0
  | a :: t => a*a + squares t

def gap (a b : Nat) : Nat :=
  (a-b)*(a-b) + (b-a)*(b-a)

def rowGap (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: t => gap a b + rowGap a t

def spread : List Nat → Nat
  | [] => 0
  | a :: t => rowGap a t + spread t

def increments (kS kI kC : Nat) (r : List Nat) : Nat × Nat × Nat × Nat :=
  (events r, kS * events r, kI * events r, kC * squares r)

theorem gap_balance (a b : Nat) :
    gap a b + (a*b + b*a) = a*a + b*b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [gap, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      Nat.zero_mul, Nat.zero_add, Nat.mul_add, Nat.add_mul]
    ac_rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [gap, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      Nat.zero_mul, Nat.add_zero, Nat.mul_add, Nat.add_mul]
    ac_rfl

theorem row_balance (a : Nat) (t : List Nat) :
    rowGap a t + (a * events t + events t * a) = t.length * (a*a) + squares t := by
  induction t with
  | nil => simp [rowGap, events, squares]
  | cons b t ih =>
    simp only [rowGap, events, squares, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have hb := gap_balance a b
    omega

theorem spread_balance (r : List Nat) :
    r.length * squares r = events r * events r + spread r := by
  induction r with
  | nil => rfl
  | cons a t ih =>
    simp only [spread, events, squares, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have ha := row_balance a t
    omega

theorem gap_zero_iff (a b : Nat) : gap a b = 0 ↔ a = b := by
  simp only [gap, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  omega

theorem row_zero_iff (a : Nat) (r : List Nat) :
    rowGap a r = 0 ↔ ∀ b ∈ r, a = b := by
  induction r with
  | nil => simp [rowGap]
  | cons b t ih => simp [rowGap, gap_zero_iff, ih]

theorem spread_zero_iff (r : List Nat) :
    spread r = 0 ↔ ∀ a ∈ r, ∀ b ∈ r, a = b := by
  induction r with
  | nil => simp [spread]
  | cons c t ih =>
    rw [spread, Nat.add_eq_zero_iff, row_zero_iff, ih]
    constructor
    · rintro ⟨hc, ht⟩ a ha b hb
      rcases List.mem_cons.mp ha with rfl | h1 <;> rcases List.mem_cons.mp hb with rfl | h2
      · rfl
      · exact hc _ h2
      · exact (hc _ h1).symm
      · exact ht _ h1 _ h2
    · intro h
      exact ⟨fun b hb => h _ (by simp) _ (List.mem_cons_of_mem _ hb),
        fun a ha b hb => h _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb)⟩

theorem quadratic_floor (r : List Nat) :
    events r * events r ≤ r.length * squares r ∧
    (events r * events r = r.length * squares r ↔ ∀ a ∈ r, ∀ b ∈ r, a = b) := by
  rw [spread_balance, ← spread_zero_iff]
  omega

theorem complexity_order (r s : List Nat) (k : Nat) (hk : 0 < k)
    (hn : 0 < r.length) (hlen : r.length = s.length) (he : events r = events s) :
    k * squares r < k * squares s ↔ spread r < spread s := by
  rw [Nat.mul_lt_mul_left hk, ← Nat.mul_lt_mul_left hn]
  have lhs := spread_balance r
  have rhs := spread_balance s
  rw [← hlen, ← he] at rhs
  omega

theorem equal_totals_distinct_complexity (kS kI : Nat) :
    increments kS kI 1 [1, 1] = (2, kS * 2, kI * 2, 2) ∧
    increments kS kI 1 [0, 2] = (2, kS * 2, kI * 2, 4) := by
  constructor <;> rfl

/- Collapse Cosmology §§7–8. Pairwise cancellation is independent of
   frequency, phase offset and the common envelope once opposite signs
   have been established. Integer samples here are not continuous waves. -/
def pairSum (left right : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => pairSum left right i + (left i + right i)

def population (t : Nat) : Nat := 2 * (t + 1)

theorem pair_cancel (left right : Nat → Int) (opposite : ∀ i, right i = -left i)
    (n : Nat) : pairSum left right n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairSum, ih, opposite]
    omega

theorem pair_growth (n : Nat) :
    pairSum (fun _ => 1) (fun _ => 1) n = 2 * (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairSum, ih]
    omega

theorem growth_without_amplification (wave : Nat → Nat → Int) :
    (∀ t, population t + 1 < population (t + 1)) ∧
    (∀ bound, ∃ t, bound < population t) ∧
    (∀ t, pairSum (wave t) (fun i => -wave t i) (t + 1) = 0) := by
  refine ⟨?_, ?_, fun t => pair_cancel _ _ (fun _ => rfl) _⟩
  · intro t
    unfold population
    omega
  · intro bound
    exact ⟨bound, by unfold population; omega⟩

end AtlasCosmos
