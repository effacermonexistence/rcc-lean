import Std

-- source: RCCBoundary.lean
/-!
# RCC boundary proposition: a bounded Lean formalization

`observe` represents all information a predictor can lawfully use for one task,
including any available history or tool results. `answer` is the task's required
answer in a world. A predictor of type `View → Answer` is deterministic and must
answer for each view; it cannot inspect the world behind that view.

These theorems do not assert empirical failure frequency, or that every formal
or informal interpretation of RCC's four conditions supplies a conflicting pair.
-/

namespace RCC

universe u v w

def UniformlyCorrect {World : Type u} {View : Type v} {Answer : Type w}
    (observe : World → View) (answer : World → Answer) (predict : View → Answer) : Prop :=
  ∀ s, predict (observe s) = answer s

/-- Equal observations with different required answers rule out uniform correctness. -/
theorem noUniformGuarantee {World : Type u} {View : Type v} {Answer : Type w}
    (observe : World → View) (answer : World → Answer) (a b : World)
    (sameView : observe a = observe b) (differentAnswer : answer a ≠ answer b) :
    ¬ (∃ predict : View → Answer, UniformlyCorrect observe answer predict) := by
  intro h
  cases h with
  | intro predict correct =>
    apply differentAnswer
    calc
      answer a = predict (observe a) := (correct a).symm
      _ = predict (observe b) := congrArg predict sameView
      _ = answer b := correct b

/-- For a non-injective view, some Boolean task is unsolvable from the view alone.
This quantifies over possible target functions, not over tasks reachable in a
particular deployment. -/
theorem someTaskCannotBeGuaranteed {World : Type u} {View : Type v}
    (observe : World → View) (a b : World)
    (sameView : observe a = observe b) (distinct : a ≠ b) :
    ∃ answer : World → Bool,
      ¬ (∃ predict : View → Bool, UniformlyCorrect observe answer predict) := by
  classical
  let target : World → Bool := fun s => if s = a then true else false
  have reversed : b ≠ a := fun h => distinct h.symm
  refine ⟨target, noUniformGuarantee observe target a b sameView ?_⟩
  simp [target, reversed]

/-- An unrestricted correct function exists exactly when the answer is constant
on each set of worlds with the same view. A nonempty answer type lets the function
return a default on unreachable views. The converse is classical existence, not
a computable decoder or an efficiency claim. -/
theorem exactCriterion {World : Type u} {View : Type v} {Answer : Type w}
    [Nonempty Answer] (observe : World → View) (answer : World → Answer) :
    (∃ predict : View → Answer, UniformlyCorrect observe answer predict) ↔
      (∀ a b, observe a = observe b → answer a = answer b) := by
  constructor
  · intro h a b sameView
    cases h with
    | intro predict correct =>
      calc
        answer a = predict (observe a) := (correct a).symm
        _ = predict (observe b) := congrArg predict sameView
        _ = answer b := correct b
  · intro compatible
    classical
    let predict : View → Answer := fun o =>
      if h : ∃ s, observe s = o then answer (Classical.choose h)
      else Classical.choice (inferInstance : Nonempty Answer)
    refine ⟨predict, ?_⟩
    intro s
    have seen : ∃ t, observe t = observe s := ⟨s, rfl⟩
    change (if h : ∃ t, observe t = observe s then answer (Classical.choose h)
      else Classical.choice (inferInstance : Nonempty Answer)) = answer s
    rw [dif_pos seen]
    exact compatible _ _ (Classical.choose_spec seen)

section Model

structure World where
  publicBit : Bool
  hiddenInternal : Bool
  hiddenExternal : Bool

def localView (s : World) : Bool := s.publicBit

/-- Explicit toy-model definitions, not axiomatizations of all RCC terminology. -/
def HidesInternal : Prop :=
  ∃ a b : World, localView a = localView b ∧
    a.hiddenExternal = b.hiddenExternal ∧ a.hiddenInternal ≠ b.hiddenInternal

def HidesExternal : Prop :=
  ∃ a b : World, localView a = localView b ∧
    a.hiddenInternal = b.hiddenInternal ∧ a.hiddenExternal ≠ b.hiddenExternal

/-- Both hidden-state conditions hold, the predictor has one local view and must
answer, yet this task is solved exactly. Hidden information need not affect the answer. -/
theorem partialAccessCanStillBeExact :
    HidesInternal ∧ HidesExternal ∧
      (∃ predict : Bool → Bool, UniformlyCorrect localView World.publicBit predict) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨false, false, false⟩, ⟨false, true, false⟩, rfl, rfl, by decide⟩
  · exact ⟨⟨false, false, false⟩, ⟨false, false, true⟩, rfl, rfl, by decide⟩
  · exact ⟨fun x => x, fun _ => rfl⟩

/-- Keep the same world and view, but now ask for a bit the view does not reveal. -/
theorem hiddenTargetCannotBeGuaranteed :
    ¬ (∃ predict : Bool → Bool, UniformlyCorrect localView World.hiddenExternal predict) := by
  exact noUniformGuarantee localView World.hiddenExternal
    ⟨false, false, false⟩ ⟨false, false, true⟩ rfl (by decide)

end Model

end RCC








-- source: Mind.lean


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


-- source: Cosmos.lean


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


-- source: HorizonR.lean

namespace Nine.RCC
variable {X V : Type}
def harmless (p : Nat → X → V) (g : Nat → X → Bool) (x y : X) (n : Nat) :=
  p n x=p n y → g n x=g n y
def learns (p : Nat → X → V) (g : Nat → X → Bool) :=
  ∃ f : Nat → V → Bool, ∀ x, ∃ N, ∀ n≥N, f n (p n x)=g n x
def shield (p : Nat → X → V) (g : Nat → X → Bool) (cut : X → Nat) :=
  ∀ x y n, cut x≤n → cut y≤n → harmless p g x y n

-- One observer, different finite grace periods. Neither the world
-- nor its cutoff is supplied as an input to the observer.
theorem cutoffIff (p : Nat → X → V) (g : Nat → X → Bool) :
    learns p g ↔ ∃ cut, shield p g cut := by
  classical
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun x => Classical.choose (h x),?_⟩
    intro x y n a b e
    exact (Classical.choose_spec (h x) n a).symm.trans
      ((congrArg (f n) e).trans (Classical.choose_spec (h y) n b))
  rintro ⟨cut,s⟩
  let f := fun n v => decide (∃ x, cut x≤n ∧ p n x=v ∧ g n x=true)
  refine ⟨f,fun x => ⟨cut x,?_⟩⟩
  intro n u
  unfold f
  cases e : g n x with
  | true => exact decide_eq_true ⟨x,u,rfl,e⟩
  | false =>
    simp only [decide_eq_false_iff_not]
    rintro ⟨y,b,h,t⟩
    exact Bool.false_ne_true (e.symm.trans ((s x y n u b h.symm).trans t))

theorem recurringIff (p : Nat → X → V) (g : Nat → X → Bool) :
    (∀ f : Nat → V → Bool, ∃ x, ∀ N, ∃ n≥N, f n (p n x)≠g n x) ↔
    ¬∃ cut, shield p g cut := by
  classical
  rw [←cutoffIff]
  unfold learns
  constructor
  · rintro k ⟨f,h⟩
    obtain ⟨x,t⟩ := k f
    obtain ⟨N,e⟩ := h x
    obtain ⟨n,l,d⟩ := t N
    exact d (e n l)
  intro no f
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨f,fun x => ?_⟩
  apply Classical.byContradiction
  intro never
  apply miss
  refine ⟨x,fun N => ?_⟩
  apply Classical.byContradiction
  exact fun a => never ⟨N,fun n l => Classical.byContradiction (fun d => a ⟨n,l,d⟩)⟩

theorem finiteMax (v : Nat → Nat) (k : Nat) : ∃ M, ∀ i≤k, v i≤M := by
  induction k with
  | zero => exact ⟨v 0,by intro i h;rw [show i=0 by omega];exact Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨max m (v (k+1)),?_⟩
    intro i a
    by_cases e : i=k+1
    · rw [e];exact Nat.le_max_right _ _
    exact Nat.le_trans (h i (by omega)) (Nat.le_max_left ..)

theorem countable (p : Nat → Nat → V) (g : Nat → Nat → Bool) :
    learns p g ↔ ∀ x y, ∃ N, ∀ n≥N, harmless p g x y n := by
  classical
  rw [cutoffIff]
  constructor
  · rintro ⟨c,h⟩ x y
    exact ⟨max (c x) (c y),fun n t => h x y n (by omega) (by omega)⟩
  intro h
  let v := fun x y => Classical.choose (h x y)
  let m := fun x => finiteMax (v x) x
  let c := fun x => Classical.choose (m x)
  have ok (x y) (e : y≤x) (n) (u : c x≤n) : harmless p g x y n :=
    Classical.choose_spec (h x y) n (Nat.le_trans (Classical.choose_spec (m x) y e) u)
  refine ⟨c,?_⟩
  intro x y n a b
  rcases Nat.le_total y x with e|e
  · exact ok x y e n a
  exact fun eq => (ok y x e n b eq.symm).symm

-- All bit streams, prediction from the strict past. Each fixed pair
-- separates after its first difference. No deterministic learner wins.
abbrev Bits := Nat → Bool
def past (n : Nat) (x : Bits) : Bits := fun j => if j<n then x j else false
def goal (n : Nat) (x : Bits) := x n

theorem pairwise (x y : Bits) : ∃ N, ∀ n≥N, harmless past goal x y n := by
  classical
  by_cases e : ∃ i, x i ≠ y i
  · obtain ⟨i,k⟩ := e
    refine ⟨i+1,?_⟩
    intro n l same
    have s := congrFun same i
    simp [past,show i<n by omega] at s
    exact False.elim (k s)
  exact ⟨0,fun n _ _ => Classical.byContradiction (fun a => e ⟨n,a⟩)⟩

def stage (f : Nat → Bits → Bool) : Nat → Bits
  | 0 => fun _ => false
  | n+1 => fun j => if j=n then !(f n (stage f n)) else stage f n j
def blind (f : Nat → Bits → Bool) : Bits := fun n => !(f n (stage f n))

theorem actual (f : Nat → Bits → Bool) (n : Nat) : past n (blind f)=stage f n := by
  funext j
  induction n with
  | zero => simp [past,stage]
  | succ n ih =>
    unfold past at ih ⊢
    rw [stage]
    by_cases e : j=n
    · subst j;simp [blind]
    by_cases l : j<n
    · simpa [l,e,show j<n+1 by omega] using ih
    simpa [l,e,show ¬j<n+1 by omega] using ih

theorem everyTick (f : Nat → Bits → Bool) :
    ∃ x, ∀ n, f n (past n x) ≠ goal n x := by
  refine ⟨blind f,fun n => ?_⟩
  rw [actual]
  change f n _ ≠ !(f n _)
  cases a : f n (stage f n) <;> decide

theorem splitBoundary :
    (∀ x y, ∃ N, ∀ n≥N, harmless past goal x y n) ∧
    ¬learns past goal ∧ (∃ f : Nat → Bits → Bool, ∃ x, ∀ n, f n (past n x)=goal n x) := by
  refine ⟨pairwise,?_,fun _ _ => false,fun _ => false,fun _ => rfl⟩
  rintro ⟨f,h⟩
  obtain ⟨x,k⟩ := everyTick f
  obtain ⟨n,l⟩ := h x
  exact k n (l n (Nat.le_refl _))
end Nine.RCC


-- source: Rhythm.lean

namespace Nine.ISEI
variable {A : Type}
def repeats (x : Nat → A) (p : Nat) := ∀ i, x (i+p)=x i
def prefixEq (x y : Nat → A) (n : Nat) := ∀ i, i<n → x i=y i

theorem block {p : Nat} {x y : Nat → A} (per : repeats x p) (other : repeats y p)
    (pos : 0<p) (same : prefixEq x y p) : x=y := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · exact same i h
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_comm] at e
    rw [e,per,other]
    exact ih j (by omega)

def repeatBlock (x : Nat → A) (p : Nat) := fun i => x (i%p)
theorem periodic (x : Nat → A) (p : Nat) : repeats (repeatBlock x p) p := by
  intro i
  simp [repeatBlock]

theorem fill {p n : Nat} {x : Nat → A} (hp : 0<p)
    (matchPrev : ∀ i, i+p<n → x (i+p)=x i) :
    prefixEq x (repeatBlock x p) n := by
  intro i
  unfold repeatBlock
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases small : i<p
    · rw [Nat.mod_eq_of_lt small]
    have m := Nat.le_of_not_gt small
    have e := matchPrev (i-p) (by omega)
    rw [Nat.sub_add_cancel m] at e
    rw [e,Nat.mod_eq_sub_mod m]
    exact ih (i-p) (by omega) (by omega)

-- Fine-Wilf comparison for two infinite periodic readouts. This is
-- the classical theorem, not a new author-priority claim.
def span (p q : Nat) := p+q-Nat.gcd p q

theorem shrink {p q : Nat} {x y : Nat → A} (hp : 0<p) (lt : p<q)
    (px : repeats x p) (qy : repeats y q) (e : prefixEq x y (span p q))
    (smaller : ∀ z : Nat → A, repeats z (q-p) → prefixEq x z (span p (q-p)) → x=z) :
    x=y := by
  let z := repeatBlock x (q-p)
  have hz : repeats z (q-p) := periodic x (q-p)
  have left : Nat.gcd p q≤p := Nat.le_of_dvd hp (Nat.gcd_dvd_left ..)
  have mid : x=z := by
    apply smaller _ hz
    apply fill (by omega)
    intro i h
    unfold span at h
    rw [Nat.gcd_sub_self_right (by omega : p≤q)] at h
    have a := e (i+q) (by unfold span;omega)
    have b := e i (by unfold span;omega)
    rw [qy,←b] at a
    rw [←px (i+(q-p)),show i+(q-p)+p=i+q by omega]
    exact a
  have xx : repeats x (q-p) := mid.symm ▸ hz
  have extra : repeats x q := by
    intro i
    rw [show i+q=i+(q-p)+p by omega,px,xx]
  exact block extra qy (by omega) (fun i h => e i (by unfold span;omega))

theorem fineWilf {p q : Nat} {x y : Nat → A} (hp : 0<p) (hq : 0<q)
    (px : repeats x p) (qy : repeats y q) (e : prefixEq x y (span p q)) : x=y := by
  suffices ∀ n, ∀ i j, i+j=n → 0<i → 0<j → ∀ u v : Nat → A, repeats u i →
      repeats v j → prefixEq u v (span i j) → u=v from this _ _ _ rfl hp hq x y px qy e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j eq ip jp u v pu pv same
    rcases Nat.lt_trichotomy i j with lt|a|gt
    · exact shrink ip lt pu pv same (fun z => ih (i+(j-i)) (by omega) _ _ rfl ip (by omega) u z pu)
    · subst j
      rw [show span i i=i by simp [span]] at same
      exact block pu pv ip same
    have swapped : prefixEq v u (span j i) := by
      rw [show span j i=span i j by unfold span;rw [Nat.gcd_comm,Nat.add_comm]]
      exact fun i l => (same i l).symm
    exact (shrink jp gt pv pu swapped
      (fun z => ih (j+(i-j)) (by omega) _ _ rfl jp (by omega) v z pv)).symm

-- An observed segment is a sufficient cue iff it separates the
-- admitted futures, not by virtue of being called an anchor.
def cue (x : Nat → A) (n : Nat) := fun i : Fin n => x i.val
theorem reconstruct {S : Type} (period : S → Nat) (signal : S → Nat → A)
    (ok : ∀ s, 0<period s ∧ repeats (signal s) (period s))
    (n : Nat) (cover : ∀ s t, span (period s) (period t)≤n)
    (s t : S) (eq : cue (signal s) n=cue (signal t) n) : signal s=signal t := by
  apply fineWilf (ok s).1 (ok t).1 (ok s).2 (ok t).2
  intro i h
  exact congrFun eq ⟨i,Nat.lt_of_lt_of_le h (cover s t)⟩

def rhythm (p n : Nat) := decide (n%p=1)
theorem repeatRhythm (p : Nat) : repeats (rhythm p) p := by
  intro i; simp [rhythm]

theorem short :
    span 2 3=4 ∧ prefixEq (rhythm 2) (rhythm 3) 3 ∧ rhythm 2 3≠rhythm 3 3 := by
  refine ⟨by decide,?_,by decide⟩
  intro n h
  have : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide

-- Idle rhythm cannot see a latent response to a new input.
open AtlasMind.ISEI
def step (s : Bool × Bool) (ask : Bool) := (s.1,if ask then s.1 else !s.2)
theorem sameIdle (x : Bool) (n : Nat) :
    (replay step (x,false) (List.replicate n false)).2 =
    (replay step (false,false) (List.replicate n false)).2 := by
  suffices ∀ a, (replay step (x,a) (List.replicate n false)).2 =
      (replay step (false,a) (List.replicate n false)).2 from this false
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro a
    rw [List.replicate_succ]
    exact ih (!a)

theorem challenge :
    visible (replay step (true,false) [true]) ≠ visible (replay step (false,false) [true]) := by
  decide
end Nine.ISEI


-- source: Separation.lean

namespace Nine.Sep
open Nine.ISEI
variable {A : Type}
def skip (x : Nat → A) (k : Nat) := fun i => x (i+k)
theorem translate {x : Nat → A} {p} (per : repeats x p) (k : Nat) :
    repeats (skip x k) p := by
  intro i
  unfold skip;rw [Nat.add_right_comm,per]

theorem cycles {x : Nat → A} {p} (per : repeats x p) (n j : Nat) :
    x (n+j*p)=x n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

theorem modulo {x : Nat → A} {p} (per : repeats x p) (n : Nat) :
    x (n%p)=x n := by
  have e := cycles per (n%p) (n/p)
  rw [Nat.mul_comm (n/p),Nat.mod_add_div] at e
  exact e.symm

theorem shiftedNe {x y : Nat → A} {p q} (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (hq : 0<q) (diff : x≠y) (k : Nat) : skip x k ≠ skip y k := by
  intro e
  apply diff
  funext i
  have pos : 0<p*q := Nat.mul_pos hp hq
  have le := Nat.mul_le_mul_left k pos
  rw [Nat.mul_one] at le
  have t := congrFun e (i+k*(p*q)-k)
  unfold skip at t
  rw [Nat.sub_add_cancel (by omega : k≤i+k*(p*q)),←Nat.mul_assoc k p q,cycles qy,
    show k*p*q=k*q*p by ac_rfl,cycles px] at t
  exact t

variable [DecidableEq A]
def err (x y : Nat → A) (i : Nat) := if x i = y i then 0 else 1
def dist (x y : Nat → A) : Nat → Nat
  | 0 => 0
  | n+1 => dist x y n + err x y n

theorem sym (x y : Nat → A) (n) : dist x y n = dist y x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dist,dist,ih];simp [err,eq_comm]

theorem join (x y : Nat → A) (m n : Nat) :
    dist x y (m+n)=dist x y m + dist (skip x m) (skip y m) n := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [←Nat.add_assoc,dist,ih,dist.eq_2 (skip x m) (skip y m) n]
    simp [err,skip,Nat.add_assoc,Nat.add_comm m n]

theorem mono (x y : Nat → A) {m n : Nat} (h : m≤n) :
    dist x y m≤dist x y n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [join]
  exact Nat.le_add_right ..

theorem charge (x y : Nat → A) {i} (bad : x i≠y i) :
    dist x y (i+1)=dist x y i+1 := by simp [dist,err,bad]

theorem clean (x y : Nat → A) {n} (h : dist x y n=0) :
    prefixEq x y n := by
  intro i l
  by_cases eq : x i=y i
  · exact eq
  have k := mono x y (by omega : i+1≤n)
  rw [charge x y eq] at k;omega

theorem double {x y : Nat → A} {i j n}
    (hi : i<n) (hj : j<n) (dif : i≠j) (a : x i≠y i) (b : x j≠y j) :
    2≤dist x y n := by
  have ii := charge x y a
  have jj := charge x y b
  rcases Nat.lt_or_gt_of_ne dif with l|l
  · have := mono x y (show i+1≤j from l)
    have := mono x y (show j+1≤n from hj)
    omega
  have := mono x y (show j+1≤i from l)
  have := mono x y (show i+1≤n from hi)
  omega

theorem triple {x y : Nat → A} {i j k n}
    (hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (jk : j≠k) (ik : i≠k)
    (a : x i≠y i) (b : x j≠y j) (c : x k≠y k) : 3≤dist x y n := by
  have last {u} (m : u<n) (v : x u≠y u) (ge : 2≤dist x y u) : 3≤dist x y n := by
    have := mono x y (show u+1≤n from m)
    rw [charge x y v] at this;omega
  by_cases p : i<k ∧ j<k
  · exact last hk c (double p.1 p.2 ij a b)
  by_cases q : i<j
  · exact last hj b (double q (by omega) ik a c)
  exact last hi a (double (by omega) (by omega) jk b c)

-- A period block and a rotation cannot disagree at just one site.
theorem rotate {x : Nat → A} {p q} (px : repeats x p)
    (hp : 0<p) (notq : ¬repeats x q) : 2≤dist x (skip x q) p := by
  have ex : ∃ i, i<p ∧ x i≠x (i+q) := by
    apply Classical.byContradiction
    intro no
    apply notq
    intro j
    have a : x (j%p)=skip x q (j%p) :=
      Classical.byContradiction (fun d => no ⟨j%p,Nat.mod_lt _ hp,d⟩)
    rw [modulo px,modulo (translate px q)] at a
    exact a.symm
  obtain ⟨i,h,ne⟩ := ex
  apply Nat.le_of_not_gt
  intro small
  have back (k : Nat) : x (i+(k+1)*q)=x (i+q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let j := i+(k+1)*q
      have mismatch : x j≠x i := by rw [show x j=x (i+q) from ih];exact Ne.symm ne
      have d : i≠j%p := by
        intro eq
        exact mismatch ((modulo px j).symm.trans (congrArg x eq.symm))
      have eq : x (j%p)=skip x q (j%p) := by
        apply Classical.byContradiction
        intro a
        exact Nat.not_le_of_gt small (double h (Nat.mod_lt j hp) d ne a)
      rw [modulo px,modulo (translate px q)] at eq
      rw [Nat.succ_mul (k+1),←Nat.add_assoc]
      exact eq.symm.trans ih
  have z := back (p-1)
  rw [show p-1+1=p by omega,Nat.mul_comm p q,cycles px] at z
  contradiction

theorem pairBlocks {x y : Nat → A} {p q} (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (le : p≤q) (diff : x≠y) : 2≤dist x y (q+q) := by
  have e : skip y q=y := funext qy
  rw [join,e]
  by_cases k : repeats x q
  · rw [show skip x q=x from funext k]
    have ne : dist x y q≠0 := fun h => diff (block k qy (by omega) (clean x y h))
    omega
  have d := Nat.le_trans (rotate px hp k) (mono _ _ le)
  by_cases z : dist x y q=0
  · have h : dist x (skip x q) q=dist y (skip x q) q := by
      suffices ∀ m, m≤q → dist x (skip x q) m=dist y (skip x q) m from this _ (by omega)
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro b;rw [dist,dist,ih (by omega)];unfold err;rw [clean x y z m b]
    rw [h,sym] at d;omega
  by_cases v : dist (skip x q) y q=0
  · have h : dist x (skip x q) q=dist x y q := by
      suffices ∀ m, m≤q → dist x (skip x q) m=dist x y m from this _ (by omega)
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro b;rw [dist,dist,ih (by omega)];unfold err;rw [clean (skip x q) y v m b]
    rw [h] at d;omega
  omega
end Nine.Sep


-- source: ThreeBlocks.lean

namespace Nine.Sep
open Nine.ISEI
variable {A : Type} [DecidableEq A] {p q : Nat} {x y : Nat → A}

theorem threeResidues (i p q : Nat) (hi : i<q) (l : 0<p) (h : p<q) (ne : p+p≠q) :
    i ≠ (i+p)%q ∧ (i+p)%q ≠ (i+p+p)%q ∧ i≠(i+p+p)%q := by
  have cases1 (v : Nat) (b : v<q+q) : v%q=v ∨ v%q+q=v := by
    by_cases lt : v<q
    · exact Or.inl (Nat.mod_eq_of_lt lt)
    right
    rw [Nat.mod_eq_sub_mod (by omega : v≥q),Nat.mod_eq_of_lt (by omega : v-q<q)];omega
  have a := cases1 (i+p) (by omega)
  have b : (i+p+p)%q=i+p+p ∨ (i+p+p)%q+q=i+p+p ∨ (i+p+p)%q+q+q=i+p+p := by
    by_cases lt : i+p+p<q
    · exact Or.inl (Nat.mod_eq_of_lt lt)
    rw [Nat.mod_eq_sub_mod (by omega : i+p+p≥q)]
    have k := cases1 (i+p+p-q) (by omega)
    omega
  generalize (i+p)%q = u at *
  generalize (i+p+p)%q = v at *
  rcases a with a|a <;> rcases b with b|b|b <;> omega

theorem tripleBlocks (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (le : p≤q) (diff : x≠y) : 3≤dist x y (q+q+q) := by
  apply Nat.le_of_not_gt
  intro small
  have one := pairBlocks px qy hp le diff
  have two := pairBlocks (translate px q) (translate qy q) hp le
    (shiftedNe px qy hp (by omega) diff q)
  have a := join x y q (q+q)
  rw [←Nat.add_assoc] at a
  have b := join x y (q+q) q
  have early := clean x y (by omega : dist x y q=0)
  have late := clean (skip x (q+q)) (skip y (q+q))
    (by omega : dist (skip x (q+q)) (skip y (q+q)) q=0)
  have middle : dist (skip x q) (skip y q) q<3 := by
    have := join x y q q
    omega
  have per2 : repeats x (q+q) := by
    have e : skip x (q+q) = x := by
      apply block (translate px _) px hp
      intro i k
      have r := late i (by omega)
      unfold skip at r ⊢
      rw [r,←Nat.add_assoc,qy,qy,early i (by omega)]
    exact congrFun e
  have non : ¬repeats x q := fun e => diff (block e qy (by omega) early)
  have notTwice : p+p≠q := by
    intro e;apply non;intro i;rw [←e,←Nat.add_assoc,px,px]
  have less : p<q := Nat.lt_of_le_of_ne le (fun eq => non (eq ▸ px))
  let bad := fun i => x (i+q)≠x i
  have existsBad : ∃ i, i<q ∧ bad i := by
    apply Classical.byContradiction
    intro none
    apply non
    exact congrFun (block (translate px q) px hp (fun i h =>
      Classical.byContradiction (fun d => none ⟨i,by omega,d⟩)))
  obtain ⟨i,l,k⟩ := existsBad
  have go (j) (u : bad j) : bad (j+p) := by
    unfold bad;rw [Nat.add_right_comm,px,px];exact u
  have wraps (j) : bad (j+q) ↔ bad j := by
    unfold bad
    rw [Nat.add_assoc,per2,ne_comm]
  have wrap (j) (u : bad j) : bad (j%q) :=
    (show bad (j%q) = bad j from modulo (x:=bad) (p:=q)
      (fun i => propext (wraps i)) j).symm ▸ u
  have mid (j) (h : j<q) (u : bad j) : skip x q j ≠ skip y q j := by
    unfold skip;rw [qy,←early j h];exact u
  have u : 0<q := by omega
  obtain ⟨e,f,g⟩ := threeResidues i p q l hp less notTwice
  exact Nat.not_le_of_gt middle (triple l (Nat.mod_lt _ u) (Nat.mod_lt _ u)
    e f g (mid i l k) (mid _ (Nat.mod_lt _ u) (wrap _ (go _ k)))
      (mid _ (Nat.mod_lt _ u) (wrap _ (go _ (go _ k)))))

-- Partition any k≥2 into 2s and 3s; offsets preserve inequality.
theorem kBlocks (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (le : p≤q) (diff : x≠y) (k : Nat) (h : 2≤k) :
    k≤dist x y (k*q) := by
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases l : k=2
    · subst k;rw [Nat.two_mul];exact pairBlocks px qy hp le diff
    by_cases m : k=3
    · subst k;rw [show 3*q=q+q+q by omega];exact tripleBlocks px qy hp le diff
    have a := pairBlocks px qy hp le diff
    have b := ih (k-2) (by omega) (translate px (q+q)) (translate qy (q+q))
      (shiftedNe px qy hp (by omega) diff _) (by omega)
    rw [show k*q=q+q+(k-2)*q by rw [←Nat.two_mul,←Nat.add_mul];congr 1;omega,join]
    omega

theorem separate (px : repeats x p) (qy : repeats y q)
    (hp : 0<p) (hq : 0<q) (diff : x≠y) {k n : Nat} (h : 2≤k)
    (a : k*p≤n) (b : k*q≤n) : k≤dist x y n := by
  rcases Nat.le_total p q with l|l
  · exact Nat.le_trans (kBlocks px qy hp l diff k h) (mono _ _ b)
  rw [sym]
  exact Nat.le_trans (kBlocks qy px hq l (Ne.symm diff) k h) (mono _ _ a)
end Nine.Sep


-- source: RepairCode.lean


namespace Nine.Sep
open Nine.ISEI
variable {A : Type} [DecidableEq A]

def deleted (z : Nat → Option A) : Nat → Nat
  | 0 => 0
  | n+1 => deleted z n + if z n=none then 1 else 0
def wrong (x : Nat → A) (z : Nat → Option A) : Nat → Nat
  | 0 => 0
  | n+1 => wrong x z n + if z n=none ∨ z n=some (x n) then 0 else 1

theorem budget (x y : Nat → A) (z : Nat → Option A) (n : Nat) :
    dist x y n ≤ wrong x z n + wrong y z n + deleted z n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [dist,wrong,wrong,deleted]
    unfold err
    cases h : z n with
    | none => simp;split <;> omega
    | some a =>
      by_cases l : a=x n <;> by_cases r : a=y n <;> by_cases e : x n=y n <;>
        simp [l,r,e] <;> first | omega | (simp_all <;> omega)

theorem patch (x : Nat → A) (z : Nat → Option A) (n : Nat) (v : Option A) :
    let w := fun i => if i=n then v else z i
    wrong x w n=wrong x z n ∧ deleted w n=deleted z n := by
  suffices ∀ m, m≤n →
    wrong x (fun i => if i=n then v else z i) m=wrong x z m ∧
    deleted (fun i => if i=n then v else z i) m=deleted z m from this n (by omega)
  intro m
  induction m with
  | zero => exact fun _ => ⟨rfl,rfl⟩
  | succ m ih =>
    intro h
    have k := ih (by omega)
    simp only [wrong,deleted,if_neg (by omega : m≠n),k.1,k.2]
    trivial

def share (x y : Nat → A) (n e f s : Nat) :=
  ∃ z, wrong x z n≤e ∧ wrong y z n≤f ∧ deleted z n≤s

theorem overlapIff (x y : Nat → A) (n e f s : Nat) :
    share x y n e f s ↔ dist x y n ≤ e+f+s := by
  constructor
  · rintro ⟨z,a,b,c⟩
    have := budget x y z n;omega
  induction n generalizing e f s with
  | zero => intro _;exact ⟨fun _ => none,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    intro h
    rw [dist] at h
    unfold err at h
    by_cases eq : x n=y n
    · obtain ⟨z,a,b,c⟩ := ih e f s (by omega)
      have j := patch x z n (some (x n))
      have k := patch y z n (some (x n))
      refine ⟨fun i => if i=n then some (x n) else z i,?_⟩
      simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
      simp [eq,a,b,c]
    rw [if_neg eq] at h
    by_cases u : 0<s
    · obtain ⟨z,a,b,c⟩ := ih e f (s-1) (by omega)
      have j := patch x z n none
      have k := patch y z n none
      refine ⟨fun i => if i=n then none else z i,?_⟩
      simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
      simp [a,b];omega
    by_cases v : 0<e
    · obtain ⟨z,a,b,c⟩ := ih (e-1) f s (by omega)
      have j := patch x z n (some (y n))
      have k := patch y z n (some (y n))
      refine ⟨fun i => if i=n then some (y n) else z i,?_⟩
      simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
      simp [Ne.symm eq,b,c];omega
    obtain ⟨z,a,b,c⟩ := ih e (f-1) s (by omega)
    have j := patch x z n (some (x n))
    have k := patch y z n (some (x n))
    refine ⟨fun i => if i=n then some (x n) else z i,?_⟩
    simp only [wrong,deleted,j.1,k.1,j.2,if_pos rfl]
    simp [eq,a,c];omega

def pulse (p i : Nat) := decide (i%p=p-1)
def flat (_ : Nat) := false
theorem periodicPulse (p : Nat) : repeats (pulse p) p := by
  intro i
  simp [pulse]
theorem periodicFlat (p : Nat) : repeats flat p := fun _ => rfl

theorem before (p : Nat) (n : Nat) (h : n<p) : dist flat (pulse p) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [dist,ih (by omega),err,flat,pulse,Nat.mod_eq_of_lt (by omega : n<p),
      show n≠p-1 by omega]

theorem countPulse (p k : Nat) (hp : 0<p) :
    dist flat (pulse p) (k*p+(p-1))=k := by
  induction k with
  | zero => simpa using before p (p-1) (by omega)
  | succ k ih =>
    have eq : dist flat (pulse p) p=1 := by
      have h : err flat (pulse p) (p-1)=1 := by
        simp [err,flat,pulse,Nat.mod_eq_of_lt (by omega : p-1<p)]
      have e : dist flat (pulse p) (p-1+1)=1 := by rw [dist,before p _ (by omega),h]
      rwa [Nat.sub_add_cancel hp] at e
    rw [show (k+1)*p+(p-1)=p+(k*p+(p-1)) by rw [Nat.succ_mul];omega,join,eq,
      show skip flat p=flat from rfl,show skip (pulse p) p=pulse p from funext (periodicPulse p),ih]
    omega

def admitted (P : Nat) (x : Nat → Bool) := ∃ p, 0<p ∧ p≤P ∧ repeats x p
def unique (P n e s : Nat) :=
  ∀ x y, admitted P x → admitted P y → share x y n e e s → x=y

-- Necessary and sufficient uniform length when at least one symbol
-- may be substituted or erased. There are no insertions or time warps.
theorem noisyLength (P n e s : Nat) (hp : 0<P) (noise : 0<2*e+s) :
    unique P n e s ↔ (2*e+s+1)*P ≤ n := by
  constructor
  · intro good
    apply Nat.le_of_not_gt
    intro short
    have bound : n≤(2*e+s)*P+(P-1) := by rw [Nat.succ_mul] at short;omega
    have m := mono flat (pulse P) bound
    rw [countPulse _ _ hp] at m
    have eq := good flat (pulse P) ⟨1,by decide,hp,periodicFlat 1⟩
      ⟨P,hp,Nat.le_refl _,periodicPulse P⟩ ((overlapIff ..).mpr (by omega))
    have last := congrFun eq (P-1)
    simp [flat,pulse,Nat.mod_eq_of_lt (by omega : P-1<P)] at last
  rintro length x y ⟨p,p0,px,a⟩ ⟨q,q0,qy,b⟩ both
  apply Classical.byContradiction
  intro ne
  have u := separate a b p0 q0 ne (by omega : 2≤2*e+s+1)
    (Nat.le_trans (Nat.mul_le_mul_left _ px) length) (Nat.le_trans (Nat.mul_le_mul_left _ qy) length)
  have v := (overlapIff ..).mp both
  omega
end Nine.Sep


-- source: AtlasBridge.lean


namespace Nine.Bridge
open Nine.ISEI Nine.Sep
def plainLength (P : Nat) := if P=1 then 1 else 2*P-2

theorem shortBound (P p q : Nat) (hp : 0<p) (hq : 0<q) (a : p≤P) (b : q≤P) :
    span p q≤plainLength P := by
  have g : 0<Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  unfold span plainLength
  by_cases e : p=q
  · subst q;rw [Nat.gcd_self];split <;> omega
  split <;> omega

def shiftedPulse (P i : Nat) := decide (i%P=P-2)

theorem edgeAgreement (P : Nat) (hp : 2≤P) :
    prefixEq (shiftedPulse P) (pulse (P-1)) (2*P-3) ∧
    shiftedPulse P (2*P-3)≠pulse (P-1) (2*P-3) := by
  have splitMod (p i : Nat) (h : i<p+p) :
      i%p=i ∨ i%p+p=i := by
    by_cases e : i<p
    · exact Or.inl (Nat.mod_eq_of_lt e)
    right
    rw [Nat.mod_eq_sub_mod (by omega : i≥p),Nat.mod_eq_of_lt (by omega : i-p<p)]
    omega
  have eq (i : Nat) (l : i≤2*P-3) :
      (i%P=P-2 ↔ i=P-2) ∧ (i%(P-1)=P-1-1 ↔ i=P-2 ∨ i=2*P-3) := by
    have a := splitMod P i (by omega)
    have b := splitMod (P-1) i (by omega)
    have u0 := Nat.mod_lt i (show 0<P by omega)
    have u1 := Nat.mod_lt i (show 0<P-1 by omega)
    generalize i%P=u at *
    generalize i%(P-1)=v at *
    omega
  constructor
  · intro i h
    obtain ⟨a,b⟩ := eq i (by omega)
    simp [shiftedPulse,pulse,a,b,Nat.ne_of_lt h]
  obtain ⟨a,b⟩ := eq (2*P-3) (by omega)
  simp [shiftedPulse,pulse,a,b,show 2*P-3≠P-2 by omega]

theorem prefixZero {x y : Nat → Bool} {n : Nat} (h : prefixEq x y n) : dist x y n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dist,ih (fun i k => h i (by omega))]
    simp [err,h n (by omega)]

theorem cleanLength (P n : Nat) (hp : 0<P) :
    unique P n 0 0 ↔ plainLength P≤n := by
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro h
    by_cases u : P=1
    · have z : n=0 := by simp [plainLength,u] at h;omega
      subst n
      have same := ok flat (fun _ => true) ⟨1,by decide,hp,periodicFlat 1⟩
        ⟨1,by decide,hp,by intro i;rfl⟩ ((overlapIff ..).mpr (by decide))
      exact Bool.false_ne_true (congrFun same 0)
    have p : 2≤P := by omega
    obtain ⟨yes,counter⟩ := edgeAgreement P p
    rw [plainLength,if_neg u] at h
    have zz := mono (shiftedPulse P) (pulse (P-1)) (by omega : n≤2*P-3)
    rw [prefixZero yes] at zz
    have rep : repeats (shiftedPulse P) P := by intro i;simp [shiftedPulse]
    have k := ok _ _ ⟨P,hp,Nat.le_refl _,rep⟩
      ⟨P-1,by omega,by omega,periodicPulse _⟩ ((overlapIff ..).mpr zz)
    exact counter (congrFun k _)
  rintro len x y ⟨p,a,b,c⟩ ⟨q,d,e,f⟩ sh
  have h := (overlapIff ..).mp sh
  apply fineWilf a d c f
  exact fun i u => clean x y (by omega : dist x y n=0) i
    (Nat.lt_of_lt_of_le u (Nat.le_trans (shortBound P p q a d b e) len))

def needed (P e s : Nat) := if 2*e+s=0 then plainLength P else (2*e+s+1)*P
def faithful (x : Nat → Bool) (z : Nat → Option Bool) (n e s : Nat) :=
  wrong x z n≤e ∧ deleted z n≤s
def recover (P n e s : Nat) :=
  ∃ decoder : (Fin n → Option Bool) → Nat → Bool,
    ∀ x z, admitted P x → faithful x z n e s → decoder (cue z n)=x

theorem locality (x : Nat → Bool) (z v : Nat → Option Bool) (n : Nat)
    (h : cue z n=cue v n) : wrong x z n=wrong x v n ∧ deleted z n=deleted v n := by
  have agree (i) (l : i<n) : z i=v i := congrFun h ⟨i,l⟩
  suffices ∀ j≤n, wrong x z j=wrong x v j ∧ deleted z j=deleted v j from this n (by omega)
  intro j
  induction j with
  | zero => exact fun _ => ⟨rfl,rfl⟩
  | succ j ih =>
    intro u
    have a := ih (by omega)
    simp [wrong,deleted,agree j u,a.1,a.2]

theorem decoderIff (P n e s : Nat) : recover P n e s ↔ unique P n e s := by
  classical
  constructor
  · rintro ⟨dec,k⟩ x y a b ⟨z,u,v,w⟩
    exact (k x z a ⟨u,w⟩).symm.trans (k y z b ⟨v,w⟩)
  intro h
  let fits := fun o x => admitted P x ∧ ∃ z, cue z n=o ∧ faithful x z n e s
  let choose := fun o => if g : ∃ x, fits o x then Classical.choose g else flat
  refine ⟨choose,?_⟩
  intro x z a v
  have m : ∃ y, fits (cue z n) y := ⟨x,a,z,rfl,v⟩
  simp only [choose,dif_pos m]
  obtain ⟨b,w,k,u⟩ := Classical.choose_spec m
  have eq := locality (Classical.choose m) w z n k
  exact h _ _ b a ⟨z,eq.1 ▸ u.1,v.1,v.2⟩

theorem exactWindow (P n e s : Nat) (hp : 0<P) :
    recover P n e s ↔ needed P e s≤n := by
  rw [decoderIff]
  by_cases z : 2*e+s=0
  · rw [needed,if_pos z,show e=0 by omega,show s=0 by omega]
    exact cleanLength P n hp
  rw [needed,if_neg z]
  exact noisyLength _ _ _ _ hp (by omega)

-- Arbitrarily long finite tests do not substitute for a uniform
-- period budget, even though each stream individually has a period.
theorem noUniform (n : Nat) :
    ∃ x y : Nat → Bool, repeats x 1 ∧ repeats y (n+2) ∧
      cue x n=cue y n ∧ x (n+1) ≠ y (n+1) := by
  refine ⟨flat,pulse (n+2),periodicFlat _,periodicPulse _,?_,?_⟩
  · funext i
    simp [cue,flat,pulse,Nat.mod_eq_of_lt (by omega : i.val<n+2),show i.val≠n+1 by omega]
  simp [flat,pulse,Nat.mod_eq_of_lt (by omega : n+1<n+2)]
end Nine.Bridge


-- source: Renewal.lean


namespace Nine.TDR
open AtlasCosmos
variable {X A : Type}
theorem least (P : Nat → Prop) (someHit : ∃ n, P n) :
    ∃ n, P n ∧ ∀ j, P j → n≤j := by
  classical
  obtain ⟨n,h⟩ := someHit
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j<n ∧ P j
    · obtain ⟨j,k,v⟩ := e
      exact ih j k v
    exact ⟨n,h,fun j p => Nat.le_of_not_gt (fun k => e ⟨j,k,p⟩)⟩

-- Choosing a goal by minimum is possible once the feasibility
-- relation and the cost are actually fixed. Existence, not computability.
theorem optimize (allowed : X → A → Prop) (cost : X → A → Nat)
    (live : ∀ x, ∃ a, allowed x a) :
    ∃ G : X → A, ∀ x, allowed x (G x) ∧ ∀ a, allowed x a → cost x (G x)≤cost x a := by
  have best (x : X) : ∃ a, allowed x a ∧ ∀ j, allowed x j → cost x a≤cost x j := by
    obtain ⟨a,h⟩ := live x
    obtain ⟨_,⟨v,t,rfl⟩,low⟩ :=
      least (fun n => ∃ i, allowed x i ∧ cost x i=n) ⟨_,a,h,rfl⟩
    exact ⟨v,t,fun i ok => low _ ⟨i,ok,rfl⟩⟩
  exact ⟨fun x => Classical.choose (best x),fun x => Classical.choose_spec (best x)⟩

def recurrent (f : X → X) (event : X → Prop) :=
  ∀ x N, ∃ n≥N, event (run f x n)
def rank (f : X → X) (event : X → Prop) (r : X → Nat) :=
  ∀ x, ¬event x → r (f x)<r x

theorem shift (f : X → X) (x : X) (n : Nat) :
    run f (f x) n=run f x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem add (f : X → X) (x : X) (n m : Nat) :
    run f (run f x n) m=run f x (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg f ih

theorem countdown (f : X → X) (event : X → Prop) (r : X → Nat) (cert : rank f event r)
    (x : X) : ∃ j, j≤r x ∧ event (run f x j) := by
  classical
  suffices ∀ n, ∀ y, r y=n → ∃ j, j≤n ∧ event (run f y j) from this _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y e
    by_cases now : event y
    · exact ⟨0,Nat.zero_le _,now⟩
    have s := cert y now
    obtain ⟨j,l,p⟩ := ih (r (f y)) (by omega) _ rfl
    exact ⟨j+1,by omega,by rw [←shift];exact p⟩

theorem recurrenceIff (f : X → X) (event : X → Prop) :
    recurrent f event ↔ ∃ r, rank f event r := by
  constructor
  · intro all
    have near (x) := least (fun n => event (run f x n)) (by
      obtain ⟨n,_,h⟩ := all x 0
      exact ⟨n,h⟩)
    let r := fun x => Classical.choose (near x)
    have bound (x) : event (run f x (r x)) ∧ ∀ j, event (run f x j) → r x≤j :=
      Classical.choose_spec (near x)
    refine ⟨r,?_⟩
    intro x no
    have e := (bound x).1
    cases k : r x with
    | zero => rw [k] at e; exact False.elim (no e)
    | succ j =>
      rw [k,←shift] at e
      exact Nat.lt_succ_of_le ((bound (f x)).2 j e)
  rintro ⟨r,k⟩ x N
  obtain ⟨j,_,e⟩ := countdown _ _ _ k (run f x N)
  exact ⟨N+j,by omega,by rw [←add];exact e⟩

-- Explicit open update followed by a reset-aware cycle, two clocks.
def cycle (L : Nat) : Engine Nat Nat Unit Unit Unit where
  G w _ := w
  H p _ := if p=0 then L else p-1
  F v _ := v
def tick (L : Nat) := cycleStep (cycle L) () () ()
theorem positive (L : Nat) : recurrent (tick L) (fun x => x=0) := by
  apply (recurrenceIff ..).mpr
  refine ⟨id,?_⟩
  intro x h
  simp [tick,cycleStep,reset,cycle,h]
  omega

theorem wait (L j : Nat) (h : j≤L) : run (tick L) L j = L-j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,ih (by omega)]
    simp [tick,cycleStep,reset,cycle,show L-j≠0 by omega]
    omega

theorem firstReturn (L : Nat) :
    run (tick L) 0 (L+1)=0 ∧ ∀ j, 0<j → j≤L → run (tick L) 0 j≠0 := by
  have hit (j) (k : j≤L) : run (tick L) 0 (j+1)=L-j := by
    rw [←shift]
    exact wait L j k
  constructor
  · rw [hit L (by omega)];omega
  intro j p l
  cases j with
  | zero => omega
  | succ j => rw [hit j (by omega)];omega

theorem notUniform : ∀ M, ∃ x, ∀ j≤M, run (tick 3) x j≠0 := by
  intro M
  have decrement (x j) (h : j≤x) : run (tick 3) x j=x-j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run,ih (by omega)]
      simp [tick,cycleStep,reset,cycle,show x-j≠0 by omega];omega
  exact ⟨M+1,fun j h => by rw [decrement _ _ (by omega)];omega⟩
end Nine.TDR


-- source: Circulation.lean


/- Unforced, synchronous three-state Greenberg-Hastings dynamics.
   The time variable in the wave below is a proof coordinate, not
   an input to the update. Only the sites 0,...,n-1 belong to the ring. -/
namespace Arrow
inductive Cell where
  | quiet
  | fire
  | cool
  deriving DecidableEq, Repr
open Cell
abbrev Ring := Nat → Cell
def prev (n i : Nat) := if i=0 then n-1 else i-1
def next (n i : Nat) := if i+1<n then i+1 else 0
def rule (l x r : Cell) : Cell :=
  match x with
  | .fire => .cool
  | .cool => .quiet
  | .quiet => if l=fire ∨ r=fire then fire else quiet
def tick (n : Nat) (x : Ring) : Ring :=
  fun i => rule (x (prev n i)) (x i) (x (next n i))
def atTime (n : Nat) (x : Ring) := AtlasCosmos.run (tick n) x

theorem symmetric (l x r : Cell) : rule l x r=rule r x l := by
  cases x <;> simp [rule,or_comm]

theorem neighbors {n i : Nat} (h : i<n) : prev n i<n ∧ next n i<n := by
  unfold prev next;split <;> split <;> omega

theorem inv {n i : Nat} (h : i<n) :
    next n (prev n i)=i ∧ prev n (next n i)=i := by
  constructor
  · by_cases j : i=0
    · subst i; simp [prev,next,show ¬n-1+1<n by omega]
    simp [prev,next,j,show i-1+1=i by omega,h]
  by_cases q : i+1<n
  · simp [prev,next,q]
  simp [prev,next,q];omega

theorem different {n i : Nat} (h : i<n) (g : 3≤n) :
    next n i ≠ i ∧ prev n i ≠ i ∧ next n i ≠ prev n i := by
  unfold next prev;split <;> split <;> omega

theorem stepMod {n i : Nat} (h : i<n) : (i+1)%n=next n i := by
  unfold next
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [show i+1=n by omega,Nat.mod_self]

theorem successor {n : Nat} (hn : 0<n) (t : Nat) :
    (t+1)%n=next n (t%n) := by
  rw [←stepMod (Nat.mod_lt t hn),Nat.mod_add_mod]

def tone (n i t : Nat) : Cell :=
  if t=i then fire else if t=next n i then cool else quiet

theorem advance {n i t : Nat} (hn : 3≤n) (hi : i<n) (ht : t<n) :
    rule (tone n (prev n i) t) (tone n i t) (tone n (next n i) t)
       = tone n i (next n t) := by
  have e : next n t=i ↔ t=prev n i := by
    constructor
    · intro k; exact (inv ht).2.symm.trans (congrArg (prev n) k)
    intro k; rw [k,(inv hi).1]
  have f : next n t=next n i ↔ t=i := by
    constructor
    · intro h;exact (inv ht).2.symm.trans ((congrArg (prev n) h).trans (inv hi).2)
    exact congrArg _
  have a := different hi hn
  have fires (j) : tone n j t=fire ↔ t=j := by
    by_cases k : t=j
    · simp [tone,k]
    by_cases s : t=next n j <;> simp [tone,k,s]
  have r : tone n i (next n t) =
      if t=prev n i then fire else if t=i then cool else quiet := by
    simp only [tone,e,f]
  rw [r]
  by_cases u : t=i
  · have v : t≠prev n i := by rw [u];exact Ne.symm a.2.1
    rw [if_neg v,if_pos u,show tone n i t=fire by simp [tone,u]];rfl
  by_cases v : t=next n i
  · rw [if_neg (show t≠prev n i by rw [v];exact a.2.2),if_neg u,
         show tone n i t=cool by simp [tone,u,v,a.1]]
    rfl
  rw [if_neg u,show tone n i t=quiet by simp [tone,u,v]]
  simp [rule,fires,v]

def schedule (n : Nat) (forward : Bool) (a i : Nat) :=
  if forward then (a+i)%n else (a+(n-i))%n
def wave (n : Nat) (f : Bool) (a t : Nat) : Ring :=
  fun i => tone n (schedule n f a i) (t%n)

theorem ordered {n i : Nat} (hi : i<n) (a : Nat) :
    schedule n true a (next n i)=next n (schedule n true a i) ∧
    schedule n false a i=next n (schedule n false a (next n i)) := by
  have p : 0<n := by omega
  simp only [schedule,if_true,Bool.false_eq_true,if_false,←successor p]
  unfold next
  split
  · constructor
    · rw [Nat.add_assoc]
    rw [show a+(n-(i+1))+1=a+(n-i) by omega]
  have q : i+1=n := by omega
  rw [show a+i+1=a+n by omega,show a+(n-i)=a+1 by omega,Nat.sub_zero,Nat.add_zero,
    Nat.add_mod_right,show a+n+1=a+1+n by omega,Nat.add_mod_right]
  exact ⟨rfl,rfl⟩

theorem moves {n : Nat} (g : 3≤n) (f : Bool) (a t i : Nat) (hi : i<n) :
    tick n (wave n f a t) i=wave n f a (t+1) i := by
  have p : 0<n := by omega
  have valid (j) : schedule n f a j<n := by unfold schedule;split <;> exact Nat.mod_lt _ p
  have left := ordered (neighbors hi).1 a
  rw [(inv hi).1] at left
  have right := ordered hi a
  have e := advance g (valid i) (Nat.mod_lt t p)
  unfold tick wave
  rw [successor p]
  cases f with
  | true =>
    have v : schedule n true a (prev n i)=prev n (schedule n true a i) := by
      rw [left.1,(inv (valid (prev n i))).2]
    rw [v,right.1];exact e
  | false =>
    have v : schedule n false a (next n i)=prev n (schedule n false a i) := by
      rw [right.2,(inv (valid (next n i))).2]
    rw [symmetric,v,left.2];exact e

theorem orbit {n : Nat} (g : 3≤n) {x : Ring} (f : Bool) (a : Nat)
    (init : ∀ i, i<n → x i=wave n f a 0 i) (t i : Nat) (hi : i<n) :
    atTime n x t i=wave n f a t i := by
  induction t generalizing i with
  | zero => exact init _ hi
  | succ t ih =>
    change tick n (atTime n x t) i=_
    rw [←moves g f a t i hi]
    unfold tick
    rw [ih _ hi,ih _ (neighbors hi).1,ih _ (neighbors hi).2]

theorem repeats {n : Nat} (g : 3≤n) (f : Bool) (a t i : Nat) (h : i<n) :
    atTime n (wave n f a 0) (t+n) i = atTime n (wave n f a 0) t i := by
  rw [orbit g f a (fun _ _ => rfl) _ _ h,orbit g f a (fun _ _ => rfl) _ _ h]
  simp [wave,Nat.add_mod_right]
end Arrow


-- source: Birth.lean

namespace Arrow
open Cell

def start (n : Nat) (on refractory forward : Bool) : Ring :=
  fun i => if on && i==0 then fire
           else if refractory && i==(if forward then n-1 else 1) then cool else quiet

def radius (n i : Nat) := min i (n-i)
def front (n t i : Nat) :=
  if radius n i=t then fire else if radius n i+1=t then cool else quiet

theorem nearby {n i : Nat} (h : i<n) :
    radius n i ≤ radius n (prev n i)+1 ∧ radius n (prev n i)≤radius n i+1 ∧
    radius n i ≤ radius n (next n i)+1 ∧ radius n (next n i)≤radius n i+1 ∧
    (0<radius n i → radius n (prev n i)+1=radius n i ∨ radius n (next n i)+1=radius n i) := by
  unfold radius next prev
  split <;> split <;> omega

theorem frontAdvance {n i : Nat} (h : i<n) (t : Nat) :
    tick n (front n t) i=front n (t+1) i := by
  have p := nearby h
  have hot (j : Nat) : front n t j=fire ↔ radius n j=t := by
    unfold front
    split
    · simp_all
    split <;> simp_all
  unfold tick
  by_cases a : radius n i=t
  · rw [show front n t i=fire from (hot i).mpr a]
    simp [rule,front,a]
  by_cases b : radius n i+1=t
  · rw [show front n t i=cool by simp [front,a,b]]
    rw [show front n (t+1) i=quiet by unfold front;split <;> first | omega | (split <;> first | omega | rfl)]
    rfl
  rw [show front n t i=quiet by simp [front,a,b]]
  simp only [rule,hot]
  by_cases l : radius n i=t+1
  · have e : radius n (prev n i)=t ∨ radius n (next n i)=t := by omega
    rw [if_pos e];simp [front,l]
  have e : ¬(radius n (prev n i)=t ∨ radius n (next n i)=t) := by omega
  rw [if_neg e]
  simp [front,l,a]

theorem lone {n : Nat} (t i : Nat) (h : i<n) (f : Bool) :
    atTime n (start n true false f) t i=front n t i := by
  induction t generalizing i with
  | zero =>
    change start n true false f i=_
    have z : radius n i=0 ↔ i=0 := by unfold radius; omega
    simp [start,front,z]
  | succ t ih =>
    change tick n (atTime n _ t) i=_
    rw [←frontAdvance h t]
    unfold tick
    rw [ih _ h,ih _ (neighbors h).1,ih _ (neighbors h).2]

theorem fade {n : Nat} (f : Bool) {t : Nat} (late : n/2+2≤t)
    (i : Nat) (h : i<n) : atTime n (start n true false f) t i=quiet := by
  rw [lone t i h f]
  unfold front radius
  split <;> first | omega | (split <;> first | omega | rfl)

theorem noTrigger {n : Nat} (f cool : Bool) (t i : Nat) (h : i<n) :
    atTime n (start n false cool f) (t+1) i=quiet := by
  induction t generalizing i with
  | zero =>
    change tick n (start n false cool f) i=quiet
    have no (j) : start n false cool f j≠fire := by
      simp only [start,Bool.false_and,Bool.false_eq_true,if_false];split <;> split <;> decide
    have here := no i
    unfold tick
    cases e : start n false cool f i <;> simp [rule,no,e] at here ⊢
  | succ t ih =>
    change tick n (atTime n _ (t+1)) i=_
    unfold tick
    rw [ih _ h,ih _ (neighbors h).1,ih _ (neighbors h).2]
    rfl

theorem seed {n i : Nat} (g : 3≤n) (f : Bool) (h : i<n) :
    start n true true f i=wave n f 0 0 i := by
  have z : 0%n=0 := Nat.mod_eq_of_lt (by omega)
  have m : (n-i)%n = if i=0 then 0 else n-i := by
    split
    · subst i;simp
    exact Nat.mod_eq_of_lt (by omega)
  cases f
  · by_cases b : i=0
    · subst i;simp [start,wave,schedule,tone,z]
    simp [start,wave,schedule,tone,z,m,b,next,show 0≠n-i by omega]
    split <;> split <;> first | omega | rfl
  simp [start,wave,schedule,tone,z,Nat.mod_eq_of_lt h,next]
  have q : (0=if i+1<n then i+1 else 0) ↔ i=n-1 := by split <;> omega
  simp only [q,show (0=i)↔(i=0) from eq_comm]

theorem combined {n : Nat} (g : 3≤n) (f : Bool) (t i : Nat) (h : i<n) :
    atTime n (start n true true f) t i=wave n f 0 t i :=
  orbit g f 0 (fun _ k => seed g f k) t i h

theorem visits {n : Nat} (g : 3≤n) (f : Bool) (i : Nat) (h : i<n) (N : Nat) :
    ∃ t≥N, atTime n (start n true true f) t i=fire := by
  let a := schedule n f 0 i
  have k : a<n := by unfold a schedule;split <;> exact Nat.mod_lt _ (by omega)
  have b : N≤N*n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨a+N*n,by omega,?_⟩
  rw [combined g f _ _ h]
  change tone n a ((a+N*n)%n)=fire
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt k]
  simp [tone]

def persistent (n : Nat) (x : Ring) :=
  ∀ i, i<n → ∀ N, ∃ t≥N, atTime n x t i=fire

theorem interactionIff {n : Nat} (g : 3≤n) (a b f : Bool) :
    persistent n (start n a b f) ↔ a=true ∧ b=true := by
  constructor
  · intro p
    obtain ⟨t,l,e⟩ := p 0 (by omega) (n/2+2)
    cases a
    · cases t with
      | zero => omega
      | succ k => rw [noTrigger f b k _ (by omega)] at e;contradiction
    cases b
    · rw [fade f l _ (by omega)] at e;contradiction
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact visits g f
end Arrow


-- source: Sight.lean


namespace Arrow
open Cell
abbrev Bits := Nat → Bool

def add (n x a : Nat) := (x+a)%n
def lamp (n x : Nat) : Bits := fun t => decide (t%n=x)
def listen (n : Nat) (world : Ring) (i : Nat) : Bits :=
  fun t => decide (atTime n world t i=fire)

theorem hot (n i t : Nat) : tone n i t = fire ↔ t=i := by
  by_cases h : t=i
  · simp [tone,h]
  by_cases j : t=next n i <;> simp [tone,h,j]

theorem actual {n i : Nat} (g : 3≤n) (hi : i<n) (f : Bool) (x : Nat) :
    listen n (wave n f x 0) i = lamp n (schedule n f x i) := by
  funext t
  unfold listen lamp
  rw [orbit g f x (fun _ _ => rfl) t i hi]
  simp [wave,hot]

theorem atOrigin (n : Nat) (f : Bool) (x : Nat) (h : x<n) : schedule n f x 0=x := by
  cases f <;> simp [schedule,Nat.mod_eq_of_lt h]

-- Label the forward wave by the firing time of sensor 0. Label the
-- reverse wave instead by the firing time of sensor s. Both clocks
-- use the same tick zero. Each phase is freely chosen.
def forward (n a : Nat) := wave n true a 0
def backward (n s b : Nat) := wave n false (add n b s) 0
def pair (n s : Nat) (x : Ring) := (listen n x 0,listen n x s)

theorem traces {n s : Nat} (g : 3≤n) (l : s<n) (a b : Nat) (ha : a<n) (hb : b<n) :
    pair n s (forward n a)=(lamp n a,lamp n (add n a s)) ∧
    pair n s (backward n s b)=(lamp n (add n b s),lamp n b) := by
  have m : add n b s<n := Nat.mod_lt _ (by omega)
  have p : schedule n false (add n b s) s=b := by
    simp only [schedule,Bool.false_eq_true,if_false,add,Nat.mod_add_mod]
    rw [show b+s+(n-s)=b+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hb]
  unfold pair forward backward
  rw [actual g (by omega),actual g l,actual g (by omega),actual g l,
    atOrigin _ _ _ ha,atOrigin _ _ _ m,p]
  exact ⟨rfl,rfl⟩

-- The same local ternary history at any chosen site, including cool.
-- Quantifiers: for each site there are opposite delays. The witnesses
-- can depend on that site. We do not identify whole configurations.
theorem blindSpot {n i : Nat} (g : 3≤n) (h : i<n) :
    ∃ a b : Nat, a<n ∧ b<n ∧
      ∀ t, atTime n (wave n true a 0) t i = atTime n (wave n false b 0) t i := by
  let b := (i+i)%n
  refine ⟨0,b,by omega,Nat.mod_lt _ (by omega),?_⟩
  intro t
  rw [orbit g true 0 (fun _ _ => rfl) t i h,orbit g false b (fun _ _ => rfl) t i h]
  simp only [wave,schedule,b,if_true,Bool.false_eq_true,if_false,Nat.zero_add,Nat.mod_add_mod]
  rw [show i+i+(n-i)=i+n by omega,Nat.add_mod_right]

theorem noOne {n i : Nat} (g : 3≤n) (h : i<n) :
    ¬∃ f : (Nat → Cell) → Bool, ∀ d a, a<n →
      f (fun t => atTime n (wave n d a 0) t i)=d := by
  rintro ⟨f,ok⟩
  obtain ⟨a,b,x,y,u⟩ := blindSpot g h
  exact (by decide : true≠false) ((ok true a x).symm.trans
    ((congrArg f (funext u)).trans (ok false b y)))

theorem uniquePhase {n i j : Nat} (hi : i<n) (hj : j<n) (f : Bool) (a : Nat)
    (eq : schedule n f a i=schedule n f a j) : i=j := by
  have simple (x : Nat) (h : x≤n) : (a%n+x)%n=a%n+x ∨ (a%n+x)%n+n=a%n+x := by
    have := Nat.mod_lt a (by omega : 0<n)
    by_cases small : a%n+x<n
    · exact Or.inl (Nat.mod_eq_of_lt small)
    right
    rw [Nat.mod_eq_sub_mod (by omega : a%n+x ≥ n),Nat.mod_eq_of_lt (by omega : a%n+x-n<n)]
    omega
  cases f
  · simp only [schedule,Bool.false_eq_true,if_false] at eq
    have l := simple (n-i) (by omega)
    have r := simple (n-j) (by omega)
    rw [Nat.mod_add_mod] at l r;omega
  simp only [schedule,if_true] at eq
  have l := simple i (by omega)
  have r := simple j (by omega)
  rw [Nat.mod_add_mod] at l r;omega

theorem oneFire {n i j : Nat} (g : 3≤n) (hi : i<n) (hj : j<n) (f : Bool) (a t : Nat)
    (x : atTime n (wave n f a 0) t i=fire)
    (y : atTime n (wave n f a 0) t j=fire) : i=j := by
  rw [orbit g f a (fun _ _ => rfl) t i hi] at x
  rw [orbit g f a (fun _ _ => rfl) t j hj] at y
  exact uniquePhase hi hj f a (((hot ..).mp x).symm.trans ((hot ..).mp y))
end Arrow


-- source: Tape.lean

namespace Arrow
open Nine.Sep Nine.Bridge Nine.ISEI
abbrev Marks := Nat → Option Bool
abbrev Pair := Bits × Bits
def weave (p : Pair) : Bits :=
  fun t => if t%2=0 then p.1 (t/2) else p.2 (t/2)
def distance (n : Nat) (p q : Pair) := dist (weave p) (weave q) (2*n)

theorem even (p : Pair) (j : Nat) : weave p (2*j)=p.1 j := by
  simp [weave]
theorem odd (p : Pair) (j : Nat) : weave p (2*j+1)=p.2 j := by
  unfold weave
  rw [show (2*j+1)/2=j by omega,if_neg (by omega : (2*j+1)%2≠0)]

theorem decompose (m : Nat) (p q : Pair) :
    distance m p q=dist p.1 q.1 m + dist p.2 q.2 m := by
  unfold distance
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,dist,dist,ih,dist.eq_2 p.1 q.1 m,dist.eq_2 p.2 q.2 m]
    simp only [err,odd,even]
    omega

def seen (r t : Nat) := if r<t then 1 else 0
def cost (k t x y : Nat) := if x=y then 0 else 2*k+seen x t+seen y t

theorem prefixCost {n x y : Nat} (ne : x≠y) (t : Nat) (lt : t≤n) :
    dist (lamp n x) (lamp n y) t=seen x t+seen y t := by
  induction t with
  | zero => simp [dist,seen]
  | succ t ih =>
    rw [dist,ih (by omega)]
    unfold err
    simp only [lamp,Nat.mod_eq_of_lt (by omega : t<n)]
    by_cases a : t=x
    · subst x
      simp [ne,seen]
      split <;> first | omega | (split <;> omega)
    by_cases b : t=y
    · subst y
      simp [a,seen]
      split <;> first | omega | (split <;> omega)
    simp [a,b,seen]
    split <;> split <;> split <;> split <;> omega

theorem window {n x y : Nat} (hx : x<n) (hy : y<n) (k t : Nat) (ht : t<n) :
    dist (lamp n x) (lamp n y) (k*n+t)=cost k t x y := by
  by_cases e : x=y
  · subst y
    unfold cost
    rw [if_pos rfl]
    suffices ∀ j, dist (lamp n x) (lamp n x) j=0 from this _
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [dist,err,ih]
  rw [cost,if_neg e]
  induction k with
  | zero => simpa using prefixCost e t (by omega : t≤n)
  | succ k ih =>
    have eq (r) : skip (lamp n r) n=lamp n r := by
      funext j;simp [skip,lamp,Nat.add_mod_right]
    rw [show (k+1)*n+t=n+(k*n+t) by rw [Nat.succ_mul];omega,join,eq,eq,
        prefixCost e _ (Nat.le_refl n),ih]
    simp only [seen,if_pos hx,if_pos hy];omega

-- One output bit is required even on damaged tapes. A visible hole
-- is not a substitution. Budgets apply to both channels together.
def selects (pos neg : Pair → Prop) (L e s : Nat) :=
  ∃ dec : (Fin (2*L) → Option Bool) → Bool,
    (∀ x z, pos x → faithful (weave x) z (2*L) e s → dec (cue z (2*L))=true) ∧
    (∀ x z, neg x → faithful (weave x) z (2*L) e s → dec (cue z (2*L))=false)

theorem correctIff (pos neg : Pair → Prop) (L e s : Nat) :
    selects pos neg L e s ↔
      ∀ x y, pos x → neg y → 2*e+s<distance L x y := by
  classical
  constructor
  · rintro ⟨dec,p,q⟩ x y a b
    apply Nat.lt_of_not_ge
    intro h
    unfold distance at h
    obtain ⟨z,ix,iy,v⟩ := (overlapIff (weave x) (weave y) (2*L) e e s).mpr (by omega)
    exact Bool.false_ne_true ((q y z b ⟨iy,v⟩).symm.trans (p x z a ⟨ix,v⟩))
  intro sep
  let ok := fun o => ∃ x z, pos x ∧ faithful (weave x) z (2*L) e s ∧ cue z (2*L)=o
  refine ⟨fun o => decide (ok o),fun x z a h => decide_eq_true ⟨x,z,a,h,rfl⟩,?_⟩
  intro y z b k
  simp only [decide_eq_false_iff_not]
  rintro ⟨x,v,a,h,p⟩
  have l := locality (weave x) v z (2*L) p
  have d := (overlapIff (weave x) (weave y) (2*L) e e s).mp
    ⟨z,l.1 ▸ h.1,k.1,k.2⟩
  have m := sep x y a b
  unfold distance at m
  omega
end Arrow


-- source: Spacing.lean

namespace Arrow
variable {n a b x y : Nat}

structure Split (n a b : Nat) : Prop where
  positive : 0<a
  negative : 0<b
  shortA : 2*a≤n
  shortB : 2*b≤n
  distinct : a+b<n

def gap (n u : Nat) := min u (n-u)
def matched (n a b : Nat) := gap n (a+b)
def cleanCut (n a b : Nat) := min (max a b) (matched n a b)
def cut (n a b k : Nat) := if k=0 then cleanCut n a b else matched n a b
def floorD (n a b k t : Nat) := 2*k + if n≤t+cut n a b k then 1 else 0

def pos (n a x : Nat) : Pair := (lamp n x,lamp n (add n x a))
def neg (n b y : Nat) : Pair := (lamp n (add n y b),lamp n y)
def jointCost (n a b k t x y : Nat) :=
  cost k t x (add n y b) + cost k t (add n x a) y

theorem arith (g : Split n a b) :
    0<matched n a b ∧ matched n a b<n ∧ 0<cleanCut n a b ∧ cleanCut n a b<n := by
  obtain ⟨_,_,_,_,_⟩ := g
  unfold cleanCut matched gap
  omega

theorem joint {k t : Nat} (u : t<n) (hx : x<n) (hy : y<n) :
    distance (k*n+t) (pos n a x) (neg n b y)=jointCost n a b k t x y := by
  have h (x y) : add n x y<n := Nat.mod_lt _ (by omega)
  rw [decompose]
  unfold jointCost pos neg
  dsimp only
  rw [window hx (h y b) k t u,window (h x a) hy k t u]

theorem stepCases (hx : x<n) (ha : a<n) :
    add n x a=x+a ∨ add n x a+n=x+a := by
  unfold add
  by_cases k : x+a<n
  · exact Or.inl (Nat.mod_eq_of_lt k)
  right
  rw [Nat.mod_eq_sub_mod (by omega : x+a≥n),Nat.mod_eq_of_lt (by omega : x+a-n<n)]
  omega

theorem wrap (hx : x<n) (ha : a<n) (ap : 0<a) :
    add n x a≠x ∧ ∀ t, n≤t+gap n a → 1≤seen x t+seen (add n x a) t := by
  have d := stepCases hx ha
  have y : add n x a<n := Nat.mod_lt _ (by omega)
  refine ⟨by omega,?_⟩
  intro t h
  unfold gap at h
  unfold seen
  split <;> split <;> omega

theorem hidden (g : Split n a b) (k t : Nat) (hx : x<n) (hy : y<n)
    (left : x≠add n y b) (right : add n x a≠y) :
    floorD n a b k t ≤ jointCost n a b k t x y := by
  rw [jointCost,cost,if_neg left,cost,if_neg right,floorD]
  by_cases e : k=0
  · rw [cut,if_pos e]
    split
    · have f := g.distinct
      obtain ⟨_,i⟩ := wrap hx (by omega : a<n) g.positive
      obtain ⟨_,j⟩ := wrap hy (by omega : b<n) g.negative
      have u := g.shortA
      have v := g.shortB
      unfold cleanCut at *
      by_cases z : a≤b
      · have := j t (by unfold gap;omega);omega
      have := i t (by unfold gap;omega);omega
    omega
  split <;> omega

theorem lower (g : Split n a b) (k t : Nat) (hx : x<n) (hy : y<n) :
    floorD n a b k t ≤ jointCost n a b k t x y := by
  have l : cut n a b k≤gap n (a+b) := by
    unfold cut cleanCut matched
    split <;> omega
  have f := g.positive
  have u (j : Nat) : add n (add n j b) a=add n j (a+b) := by
    unfold add
    rw [Nat.mod_add_mod,show j+b+a=j+(a+b) by omega]
  have v (j : Nat) : add n (add n j a) b=add n j (a+b) := by
    unfold add
    rw [Nat.mod_add_mod,Nat.add_assoc]
  by_cases p : x=add n y b
  · obtain ⟨diff,yes⟩ := wrap hy g.distinct (by omega)
    rw [jointCost,p,u,cost,if_pos rfl,cost,if_neg diff,floorD]
    split
    · have := yes t (by omega);omega
    omega
  by_cases q : add n x a=y
  · obtain ⟨diff,yes⟩ := wrap hx g.distinct (by omega)
    rw [jointCost,←q,v,cost,if_neg (Ne.symm diff),cost,if_pos rfl,floorD]
    split
    · have := yes t (by omega);omega
    omega
  exact hidden g k t hx hy p q

-- An aligned channel makes its entire contribution zero. Choose the
-- other two pulses at the ends of the shortest circular gap.
theorem align (g : Split n a b) (k t : Nat) (ht : t<n) :
    ∃ x y, x<n ∧ y<n ∧ jointCost n a b k t x y ≤
      2*k + if n≤t+matched n a b then 1 else 0 := by
  have p := g.positive
  have q := g.distinct
  have aux (j : Nat) (hj : j<n) :
      jointCost n a b k t (add n j b) j =
      2*k+seen (add n j (a+b)) t+seen j t := by
    have d := (wrap hj q (by omega)).1
    rw [jointCost,show add n (add n j b) a=add n j (a+b) by
      unfold add;rw [Nat.mod_add_mod,show j+b+a=j+(a+b) by omega],
      cost,if_pos rfl,cost,if_neg d,Nat.zero_add]
  have h (j : Nat) : add n j b<n := Nat.mod_lt _ (by omega)
  by_cases e : n≤t+matched n a b
  · have lt : t<n := ht
    refine ⟨_,_,h t,lt,?_⟩
    rw [aux t lt,if_pos e]
    unfold seen
    split <;> split <;> omega
  rw [if_neg e]
  unfold matched gap at e
  by_cases s : 2*(a+b)≤n
  · have ht : t<n := ht
    refine ⟨_,_,h t,ht,?_⟩
    rw [aux t ht,add,Nat.mod_eq_of_lt (by omega : t+(a+b)<n)]
    unfold seen
    split <;> split <;> omega
  let j := t+(n-(a+b))
  have lt : j<n := by unfold j;omega
  have back : add n j (a+b)=t := by
    unfold add
    rw [show j+(a+b)=t+n by unfold j;omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : t<n)]
  refine ⟨_,_,h j,lt,?_⟩
  rw [aux j lt,back]
  have le : t≤j := by unfold j;omega
  unfold seen
  split <;> split <;> omega

theorem tight (g : Split n a b) (k t : Nat) (ht : t<n) :
    ∃ x y, x<n ∧ y<n ∧ jointCost n a b k t x y=floorD n a b k t := by
  by_cases hide : k=0 ∧ t+max a b<n
  · obtain ⟨r,s⟩ := hide
    refine ⟨t,t,ht,ht,?_⟩
    apply Nat.le_antisymm _ (lower g k t ht ht)
    rw [jointCost,r,add,add,Nat.mod_eq_of_lt (by omega : t+b<n),Nat.mod_eq_of_lt (by omega : t+a<n)]
    simp [cost,seen,Nat.ne_of_gt g.positive,Nat.ne_of_gt g.negative,show ¬t+a<t by omega,show ¬t+b<t by omega]
  obtain ⟨x,y,hx,hy,d⟩ := align g k t ht
  refine ⟨x,y,hx,hy,Nat.le_antisymm (Nat.le_trans d ?_) (lower g _ _ hx hy)⟩
  unfold floorD cut cleanCut
  split <;> split <;> first | omega | (split <;> omega)
end Arrow


-- source: Deadline.lean

namespace Arrow
abbrev Menu := Nat → Prop
variable {n a b : Nat}

-- Menus need not be the same. No regime label is supplied to decoder.
def plus (n : Nat) (A : Menu) (p : Pair) := ∃ a x, A a ∧ x<n ∧ p=pos n a x
def minus (n : Nat) (B : Menu) (p : Pair) := ∃ b y, B b ∧ y<n ∧ p=neg n b y
def named (s : Nat) : Menu := fun a => a=s

def possible (n : Nat) (A B : Menu) (L e h : Nat) :=
  selects (plus n A) (minus n B) L e h

-- The common transcript may contain e incorrect entries per candidate
-- and h shared marked holes. L counts ticks, hence 2L entries.
theorem pairwise (A B : Menu) (ok : ∀ a b, A a → B b → Split n a b)
    (k t e h : Nat) (ht : t<n) :
    possible n A B (k*n+t) e h ↔
    ∀ a b, A a → B b → 2*e+h<floorD n a b k t := by
  unfold possible
  rw [correctIff]
  constructor
  · intro win a b m j
    obtain ⟨x,y,hx,hy,u⟩ := tight (ok a b m j) k t ht
    have f := win _ _ ⟨a,x,m,hx,rfl⟩ ⟨b,y,j,hy,rfl⟩
    rw [joint ht hx hy,u] at f
    exact f
  rintro win _ _ ⟨a,x,m,hx,rfl⟩ ⟨b,y,j,hy,rfl⟩
  rw [joint ht hx hy]
  exact Nat.lt_of_lt_of_le (win a b m j) (lower (ok a b m j) k t hx hy)

def limit (n a b u : Nat) :=
  (u/2+1)*n - (if u%2=0 then cut n a b (u/2) else 0)

theorem threshold (g : Split n a b) (k t u : Nat) (ht : t<n) :
    u<floorD n a b k t ↔ limit n a b u≤k*n+t := by
  unfold limit floorD
  have cap (j) : cut n a b j<n := by
    have h := arith g
    unfold cut;split <;> omega
  rcases Nat.lt_trichotomy k (u/2) with l|eq|h
  · have f := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul] at f
    have := cap (u/2)
    rw [Nat.add_mul (u/2),Nat.one_mul]
    split <;> split <;> omega
  · rw [eq,Nat.add_mul (u/2),Nat.one_mul]
    split <;> split <;> omega
  have f : (u/2+1)*n≤k*n := Nat.mul_le_mul_right n h
  split <;> split <;> omega

theorem deadlineIff (A B : Menu) (hn : 0<n) (ok : ∀ a b, A a → B b → Split n a b)
    (L e h : Nat) :
    possible n A B L e h ↔ ∀ a b, A a → B b → limit n a b (2*e+h)≤L := by
  have eq := pairwise A B ok (L/n) (L%n) e h (Nat.mod_lt _ hn)
  have d : L/n*n+L%n=L := by rw [Nat.mul_comm,Nat.div_add_mod]
  constructor
  · intro p a b m j
    have w := eq.mp (d.symm ▸ p)
    rw [←d]
    exact (threshold (ok _ _ m j) _ _ _ (Nat.mod_lt _ hn)).mp (w _ _ m j)
  intro p
  rw [←d]
  apply eq.mpr
  intro a b m j
  exact (threshold (ok _ _ m j) _ _ _ (Nat.mod_lt _ hn)).mpr
    (Nat.le_trans (p _ _ m j) (Nat.le_of_eq d.symm))

theorem synced (g : Split n a a) (L e h : Nat) :
    possible n (named a) (named a) L e h ↔ limit n a a (2*e+h)≤L := by
  have z := g.distinct
  rw [deadlineIff _ _ (by omega : 0<n) (by rintro _ _ rfl rfl;exact g)]
  exact ⟨fun p => p a a rfl rfl,by rintro p _ _ rfl rfl;exact p⟩

theorem errors (n a b e : Nat) :
    limit n a b (2*e)=(e+1)*n-cut n a b e := by
  unfold limit
  rw [show 2*e/2=e by omega,if_pos (by omega : 2*e%2=0)]

theorem oddErrors (n a b k : Nat) :
    limit n a b (2*k+1)=(k+1)*n := by
  unfold limit
  rw [show (2*k+1)/2=k by omega,if_neg (by omega : (2*k+1)%2≠0),Nat.sub_zero]

def genuine (n s L e h : Nat) :=
  selects (fun p => ∃ a, a<n ∧ p=pair n s (forward n a))
          (fun p => ∃ b, b<n ∧ p=pair n s (backward n s b)) L e h

theorem sensorBridge {s : Nat} (hn : 3≤n) (hs : s<n) (L e h : Nat) :
    genuine n s L e h ↔ possible n (named s) (named s) L e h := by
  have posEq : (fun p => ∃ a, a<n ∧ p=pair n s (forward n a)) = plus n (named s) := by
    funext p
    apply propext
    constructor
    · rintro ⟨a,l,rfl⟩
      exact ⟨s,a,rfl,l,(traces hn hs a a l l).1⟩
    rintro ⟨_,a,rfl,l,rfl⟩
    exact ⟨a,l,(traces hn hs a a l l).1.symm⟩
  have negEq : (fun p => ∃ b, b<n ∧ p=pair n s (backward n s b)) = minus n (named s) := by
    funext p
    apply propext
    constructor
    · rintro ⟨b,l,rfl⟩
      exact ⟨s,b,rfl,l,(traces hn hs b b l l).2⟩
    rintro ⟨_,b,rfl,l,rfl⟩
    exact ⟨b,l,(traces hn hs b b l l).2.symm⟩
  unfold genuine possible
  rw [posEq,negEq]

theorem dynamicsIff (hn : 3≤n) (g : Split n a a) (L e h : Nat) :
    genuine n a L e h ↔ limit n a a (2*e+h)≤L := by
  have := g.distinct
  rw [sensorBridge hn (by omega),synced g]
end Arrow


-- source: Calibration.lean

namespace Arrow
variable {n s u a b : Nat}

-- One fixed offset per run, not an independently jumping clock.
-- The sign of a clock discrepancy may differ between candidate histories.
def band (s u : Nat) : Menu := fun a => s-u≤a ∧ a≤s+u
def usable (n s u : Nat) := u<s ∧ 2*(s+u)<n
def robust (n s u L e h : Nat) := possible n (band s u) (band s u) L e h
def margin (n s u k : Nat) :=
  min (if k=0 then s-u else 2*(s-u)) (n-2*(s+u))
def bill (n s u e : Nat) := (e+1)*n-margin n s u e

theorem splitBand (v : usable n s u) (aa : band s u a) (bb : band s u b) :
    Split n a b := by
  unfold usable at v
  unfold band at aa bb
  constructor <;> omega

theorem leastCut (v : usable n s u) (k : Nat) :
    (∀ a b, band s u a → band s u b → margin n s u k ≤ cut n a b k) ∧
    ∃ a, band s u a ∧ margin n s u k = cut n a a k := by
  unfold usable at v
  constructor
  · intro i j a b
    unfold band at a b
    unfold margin cut cleanCut matched gap
    split <;> omega
  have both : band s u (s-u) ∧ band s u (s+u) := by unfold band;omega
  by_cases m : (if k=0 then s-u else 2*(s-u)) ≤ n-2*(s+u)
  · refine ⟨s-u,both.1,?_⟩
    unfold margin cut cleanCut matched gap
    by_cases z : k=0 <;> simp only [z,if_pos,if_neg,if_true,if_false] at * <;> omega
  refine ⟨s+u,both.2,?_⟩
  unfold margin cut cleanCut matched gap
  by_cases z : k=0 <;> simp only [z,if_pos,if_neg,if_true,if_false] at * <;> omega

theorem goodBill (v : usable n s u) (L e : Nat) :
    robust n s u L e 0 ↔ bill n s u e ≤ L := by
  have h : 0<n := by unfold usable at v;omega
  obtain ⟨low,i,mem,witness⟩ := leastCut v e
  unfold robust bill
  rw [deadlineIff _ _ h (fun _ _ => splitBand v)]
  constructor
  · intro ok
    have p := ok i i mem mem
    rw [Nat.add_zero,errors,←witness] at p
    exact p
  intro ok a b l r
  rw [Nat.add_zero,errors]
  exact Nat.le_trans (Nat.sub_le_sub_left (low a b l r) _) ok

theorem collision (A B : Menu) (p : 0<n) (ha : A a) (hb : B b)
    (hb' : b<n) (same : a+b=0 ∨ a+b=n) (L e h : Nat) :
    ¬possible n A B L e h := by
  have ab : add n b a=0 := by
    unfold add
    rcases same with z|z
    · rw [show b+a=0 by omega,Nat.mod_eq_of_lt p]
    rw [show b+a=n by omega,Nat.mod_self]
  have eq : pos n a b=neg n b 0 := by
    unfold pos neg
    rw [ab,add,Nat.zero_add,Nat.mod_eq_of_lt hb']
  intro yes
  have bad := (correctIff ..).mp yes _ _ ⟨a,b,ha,hb',rfl⟩ ⟨b,0,hb,p,rfl⟩
  have zero (t : Bits) (i : Nat) : Nine.Sep.dist t t i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [Nine.Sep.dist,ih,Nine.Sep.err]
  rw [eq,distance,zero] at bad
  omega

theorem blindBand (p : 0<n) (short : 2*s≤n) (v : ¬usable n s u)
    (L e h : Nat) : ¬robust n s u L e h := by
  unfold usable at v
  by_cases z : s≤u
  · have q : band s u 0 := by unfold band;omega
    exact collision _ _ p q q p (.inl rfl) L e h
  have k : band s u (n/2) := by unfold band;omega
  have l : band s u (n-n/2) := by unfold band;omega
  exact collision _ _ p k l (by omega) (.inr (by omega)) L e h

theorem robustIff (p : 0<n) (short : 2*s≤n) (L e : Nat) :
    robust n s u L e 0 ↔ usable n s u ∧ bill n s u e ≤ L := by
  by_cases v : usable n s u
  · rw [goodBill v];simp [v]
  exact ⟨fun w => False.elim (blindBand p short v _ _ _ w),fun w => False.elim (v w.1)⟩

-- The zero-offset instance refers to actual automaton outputs.
theorem transfer (g : 3≤n) (short : 2*s≤n) (L e : Nat) :
    genuine n s L e 0 ↔ usable n s 0 ∧ bill n s 0 e ≤ L := by
  have same : band s 0=named s := by funext a; apply propext;unfold band named;omega
  have k := robustIff (u:=0) (by omega : 0<n) short L e
  rw [robust,same] at k
  rw [sensorBridge g (by omega),k]
end Arrow


-- source: Design.lean

namespace Arrow

variable {n s u e : Nat}
-- Choose one integer spacing realizing the optimum, ties allowed.
def choose (n u e : Nat) :=
  u + if e=0 then (n-4*u)/3 else (n-4*u+1)/4

theorem enoughRoom (n u : Nat) :
    (∃ s, usable n s u) ↔ 4*u+3≤n := by
  unfold usable
  constructor
  · rintro ⟨s,h,t⟩;omega
  exact fun h => ⟨u+1,by omega⟩

theorem feasible (h : 4*u+3≤n) (e : Nat) : usable n (choose n u e) u := by
  unfold usable choose
  split <;> omega

theorem maximum (v : usable n s u) (e : Nat) :
    margin n s u e≤margin n (choose n u e) u e := by
  unfold usable at v
  unfold margin choose
  split <;> omega

theorem fastest (h : 4*u+3≤n) (L e : Nat) :
    (∃ s, 2*s≤n ∧ robust n s u L e 0) ↔ bill n (choose n u e) u e ≤ L := by
  constructor
  · rintro ⟨s,l,ok⟩
    obtain ⟨v,w⟩ := (robustIff (by omega) l L e).mp ok
    exact Nat.le_trans (Nat.sub_le_sub_left (maximum v e) _) w
  intro ok
  have f := feasible h e
  exact ⟨_,by have := f.2;omega,(goodBill f L e).mpr ok⟩

-- What changes with noise is not just how long to observe.
theorem third (m : Nat) (h : 0<m) :
    bill (12*m) (4*m) 0 0=8*m ∧
    (∀ s, 2*s≤12*m → (genuine (12*m) s (8*m) 0 0 ↔ s=4*m)) ∧
    ¬∃ s, 2*s≤12*m ∧ genuine (12*m) s (8*m-1) 0 0 := by
  unfold bill margin
  refine ⟨by simp;omega,?_,?_⟩
  · intro s l
    rw [transfer (by omega) l]
    unfold usable bill margin
    simp;omega
  rintro ⟨s,l,p⟩
  rw [transfer (by omega) l] at p
  unfold usable bill margin at p
  simp at p;omega

theorem quarter (m e : Nat) (h : 0<m) (hot : 0<e) :
    let deadline := e*(12*m)+6*m
    bill (12*m) (3*m) 0 e=deadline ∧
    (∀ s, 2*s≤12*m → (genuine (12*m) s deadline e 0 ↔ s=3*m)) ∧
    ¬∃ s, 2*s≤12*m ∧ genuine (12*m) s (deadline-1) e 0 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold bill margin
    rw [if_neg (by omega : e≠0),Nat.add_mul e 1,Nat.one_mul];omega
  · intro s l
    rw [transfer (by omega) l]
    unfold usable bill margin
    rw [if_neg (by omega : e≠0),Nat.add_mul e 1,Nat.one_mul];omega
  rintro ⟨s,l,p⟩
  rw [transfer (by omega) l] at p
  unfold usable bill margin at p
  rw [if_neg (by omega : e≠0),Nat.add_mul e 1,Nat.one_mul] at p
  omega

theorem reversal (m : Nat) (h : 0<m) :
    genuine (12*m) (4*m) (8*m) 0 0 ∧ ¬genuine (12*m) (3*m) (8*m) 0 0 ∧
    genuine (12*m) (3*m) (18*m) 1 0 ∧ ¬genuine (12*m) (4*m) (18*m) 1 0 := by
  have a := (third m h).2.1
  have b := (quarter m 1 h (by decide)).2.1
  rw [show 1*(12*m)+6*m=18*m by omega] at b
  exact ⟨(a _ (by omega)).mpr rfl, fun q => by have := (a _ (by omega)).mp q;omega,
    (b _ (by omega)).mpr rfl,fun q => by have := (b _ (by omega)).mp q;omega⟩
end Arrow


-- source: Trains.lean


namespace Arrow.Trains
open Cell Nine.ISEI Nine.Sep

structure Legal (n : Nat) (x : Bits) : Prop where
  cyc : Nine.ISEI.repeats x n
  live : ∃ t, x t=true
  space : ∀ t, x t=true → x (t+1)=false ∧ x (t+2)=false

def color (n : Nat) (x : Bits) (i : Nat) : Cell :=
  if x i then fire else if x (i+(n-1)) then cool else quiet

theorem fires (n : Nat) (x : Bits) (i : Nat) :
    color n x i=fire ↔ x i=true := by
  unfold color
  cases x i <;> cases x (i+(n-1)) <;> decide

variable {n : Nat} {x y : Bits}

theorem advance (g : 3≤n) (v : Legal n x) (l r : Cell) (j : Nat)
    (neighbor : (l=fire ∨ r=fire) ↔ (x (j+1)=true ∨ x (j+(n-1))=true)) :
    rule l (color n x j) r=color n x (j+1) := by
  have after : x (j+1+(n-1))=x j := by
    rw [show j+1+(n-1)=j+n by omega,v.cyc]
  have skip2 (u : x (j+(n-1))=true) : x (j+1)=false := by
    have e := (v.space _ u).2
    rw [show j+(n-1)+2=j+1+n by omega,v.cyc] at e
    exact e
  unfold color
  rw [after]
  cases p : x j with
  | true => simp [rule,(v.space _ p).1]
  | false =>
    cases a : x (j+(n-1)) with
    | true => simp [rule,skip2 a]
    | false => simp [rule,neighbor,a]

-- d=true propagates toward increasing site indices. Use the phase at
-- site 0 as the reference; there is no master clock in the update rule.
def row (n : Nat) (x : Bits) (d : Bool) (t : Nat) : Ring :=
  fun i => color n x (t+schedule n (!d) 0 i)

theorem nextTime (_g : 3≤n) (v : Legal n x) (t : Nat) {i : Nat} (h : i<n) :
    x (t+next n i)=x (t+i+1) := by
  unfold next;split
  · rw [Nat.add_assoc]
  rw [show t+i+1=t+n by omega,v.cyc,Nat.add_zero]

theorem prevTime (_g : 3≤n) (v : Legal n x) (t : Nat) {i : Nat} (_h : i<n) :
    x (t+prev n i)=x (t+i+(n-1)) := by
  unfold prev;split
  · rename_i e;rw [e,Nat.add_zero]
  rw [show t+i+(n-1)=t+(i-1)+n by omega,v.cyc]

theorem localRule (g : 3≤n) (v : Legal n x) (d : Bool) (t i : Nat) (h : i<n) :
    tick n (row n x d t) i=row n x d (t+1) i := by
  have valid (j) : schedule n (!d) 0 j<n := by
    unfold schedule;split <;> exact Nat.mod_lt _ (by omega)
  have a := ordered (neighbors h).1 0
  rw [(inv h).1] at a
  have b := ordered h 0
  unfold tick row
  rw [Nat.add_right_comm t 1]
  apply advance g v
  rw [fires,fires]
  cases d with
  | false =>
    simp only [Bool.not_false] at valid ⊢
    have r : schedule n true 0 (prev n i)=prev n (schedule n true 0 i) := by
      rw [a.1,(inv (valid (prev n i))).2]
    simp only [Bool.not_false,r,b.1,nextTime g v t (valid i),prevTime g v t (valid i),or_comm]
  | true =>
    simp only [Bool.not_true] at valid ⊢
    have r : schedule n false 0 (next n i)=prev n (schedule n false 0 i) := by
      rw [b.2,(inv (valid (next n i))).2]
    simp only [Bool.not_true,r,a.2,nextTime g v t (valid i),prevTime g v t (valid i)]

theorem propagates (g : 3≤n) (v : Legal n x) (d : Bool) (t i : Nat) (h : i<n) :
    atTime n (row n x d 0) t i=row n x d t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change tick n (atTime n _ t) i=_
    rw [←localRule g v _ _ _ h]
    unfold tick
    rw [ih _ h,ih _ (neighbors h).1,ih _ (neighbors h).2]

theorem tap (g : 3≤n) (v : Legal n x) (d : Bool) (t i : Nat) (h : i<n) :
    listen n (row n x d 0) i t = x (t+if d then n-i else i) := by
  have k (j) : x (t+j%n)=x (t+j) := by
    simpa [skip,Nat.add_comm] using modulo (translate v.cyc t) j
  unfold listen
  rw [propagates g v _ _ _ h]
  cases d <;> simp [row,fires,schedule,k]

theorem shifted (pos : 0<n) (v : Legal n x) (k : Nat) : Legal n (skip x k) := by
  refine ⟨translate v.cyc _,?_,?_⟩
  · obtain ⟨i,e⟩ := v.live
    have l : k≤k*n := Nat.le_mul_of_pos_right _ pos
    exact ⟨i+k*n-k,by unfold skip;rw [Nat.sub_add_cancel (by omega : k≤i+k*n),cycles v.cyc,e]⟩
  intro t h
  unfold skip at h ⊢
  rw [Nat.add_right_comm t 1,Nat.add_right_comm t 2]
  exact v.space _ h
end Arrow.Trains


-- source: Coalition.lean


namespace Arrow.Trains
open Nine.Sep
abbrev period (x : Bits) := Nine.ISEI.repeats x
variable {n p k : Nat} {x y : Bits}

theorem primitive (g : 3≤n) (h : Legal n x) :
    ∃ p, 3≤p ∧ p∣n ∧ ∀ k, period x k → p∣k := by
  obtain ⟨s,⟨pos,per⟩,least⟩ := Nine.TDR.least
    (fun j => 0<j ∧ period x j) ⟨n,by omega,h.cyc⟩
  have three : 3≤s := by
    obtain ⟨i,e⟩ := h.live
    have a := h.space i e
    have l := per i
    rw [e] at l
    by_cases m : s=1
    · rw [m,a.1] at l;contradiction
    by_cases j : s=2
    · rw [j,a.2] at l;contradiction
    omega
  have divides (k) (f : period x k) : s∣k := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases z : k%s=0
    · exact z
    have rem : period x (k%s) := by
      intro i
      calc
        _ = x (i+k%s+(k/s)*s) := (cycles per _ _).symm
        _ = x (i+k) := by rw [Nat.add_assoc,Nat.mul_comm (k/s),Nat.mod_add_div]
        _ = _ := f i
    have := least _ ⟨by omega,rem⟩
    have := Nat.mod_lt k pos
    omega
  exact ⟨s,three,divides n h.cyc,divides⟩

theorem scale (h : period x p) (e : p∣k) : period x k := by
  obtain ⟨i,rfl⟩ := e
  intro t
  rw [Nat.mul_comm p i,cycles h]

def regular (p : Nat) : Bits := fun t => decide (t%p=0)

theorem regularPeriod (p : Nat) : period (regular p) p := by
  intro i;simp [regular,Nat.add_mod_right]

theorem legalRegular (d : 3≤p) (u : p∣n) : Legal n (regular p) := by
  refine ⟨scale (regularPeriod p) u,⟨0,by simp [regular]⟩,?_⟩
  intro i h
  simp [regular] at h
  have v : Nine.ISEI.repeats (regular p) p := regularPeriod p
  have agree (j) : regular p (i+j) = regular p j := by
    rw [Nat.add_comm i]
    have eq := Nat.mod_add_div i p
    rw [h,Nat.zero_add] at eq
    have k := cycles v j (i/p)
    rw [Nat.mul_comm (i/p),eq] at k
    exact k
  rw [agree 1,agree 2]
  simp [regular,Nat.mod_eq_of_lt (by omega : 1<p),Nat.mod_eq_of_lt (by omega : 2<p)]

-- No hidden model parameter reaches the classifier: it is given
-- only labeled firing bits at the installed sites, from one circuit.
def view (n : Nat) (S : Nat → Prop) (x : Bits) (d : Bool) :=
  fun i : {j // S j} => fun t : Fin n => listen n (row n x d 0) i.val t.val

def solves (n : Nat) (S : Nat → Prop) :=
  ∃ f : ({j // S j} → Fin n → Bool) → Bool,
    ∀ x d, Legal n x → f (view n S x d)=d

def aliases (n : Nat) (S : Nat → Prop) :=
  ∃ p, 3≤p ∧ p∣n ∧ ∀ i j, S i → S j → p∣2*(j-i)

theorem projection (g : 3≤n) (h : Legal n x) (l : Legal n y)
    (i : Nat) (hi : i<n)
    (eq : ∀ t<n, listen n (row n x true 0) i t=listen n (row n y false 0) i t) :
    ∀ t, x t=y (t+2*i) := by
  have k : skip x (n-i)=skip y i := by
    apply Nine.ISEI.block (translate h.cyc _) (translate l.cyc _) (by omega : 0<n)
    intro t a
    have e := eq t a
    rw [tap g h true t i hi,tap g l false t i hi] at e
    exact e
  intro t
  have a := congrFun k (t+i)
  unfold skip at a
  rwa [show t+i+(n-i)=t+n by omega,h.cyc,show t+i+i=t+2*i by omega] at a

theorem sound {S : Nat → Prop} (g : 3≤n) (valid : ∀ i, S i → i<n)
    (h : Legal n x) (l : Legal n y) (eq : view n S x true = view n S y false) :
    aliases n S := by
  have loc (i) (v : S i) := projection g h l i (valid i v)
    (fun t u => congrFun (congrFun eq ⟨i,v⟩) ⟨t,u⟩)
  obtain ⟨q,a,b,c⟩ := primitive g l
  refine ⟨q,a,b,?_⟩
  intro i j m k
  by_cases less : j≤i
  · rw [Nat.sub_eq_zero_of_le less,Nat.mul_zero]
    exact Nat.dvd_zero _
  apply c
  intro t
  have hi := valid i m
  let z := t+n+n-2*i
  have v := (loc j k z).symm.trans (loc i m z)
  rw [show z+2*j=(t+2*(j-i))+n+n by unfold z;omega,
      show z+2*i=t+n+n by unfold z;omega,l.cyc,l.cyc,l.cyc,l.cyc] at v
  exact v

-- The converse actually aliases the whole infinite observation, not
-- just the n samples used in the positive theorem.
theorem everlasting {S : Nat → Prop} (g : 3≤n) (valid : ∀ i, S i → i<n)
    (root : Nat) (mem : S root) (minimal : ∀ i, S i → root≤i)
    (bad : aliases n S) :
    ∃ x y, Legal n x ∧ Legal n y ∧ ∀ i, S i → ∀ t,
      listen n (row n x true 0) i t=listen n (row n y false 0) i t := by
  obtain ⟨q,a,b,c⟩ := bad
  have h := legalRegular a b
  have k := shifted (by omega : 0<n) h (2*(n-root))
  refine ⟨_,_,h,k,?_⟩
  intro i z t
  have hi := valid i z
  have r := minimal i z
  have d := scale (regularPeriod q) (c root i mem z)
  rw [tap g h true t i hi,tap g k false t i hi]
  change regular q (t+(n-i))=regular q (t+i+2*(n-root))
  rw [show t+i+2*(n-root)=t+(n-i)+n+2*(i-root) by omega,d,h.cyc]

theorem coalitionIff {S : Nat → Prop} (g : 3≤n) (valid : ∀ i, S i → i<n)
    (member : ∃ j, S j) :
    solves n S ↔ ¬aliases n S := by
  classical
  constructor
  · rintro ⟨f,k⟩ no
    obtain ⟨r,m,l⟩ := Nine.TDR.least _ member
    obtain ⟨x,y,a,b,h⟩ := everlasting g valid r m l no
    have eq : view n S x true = view n S y false :=
      funext fun i => funext fun t => h i.val i.property t.val
    exact (by decide : true≠false) ((k x true a).symm.trans
      ((congrArg f eq).trans (k y false b)))
  intro no
  let test := fun o => ∃ x, Legal n x ∧ view n S x true=o
  refine ⟨fun o => decide (test o),?_⟩
  intro x d h
  cases d with
  | true => exact decide_eq_true ⟨x,h,rfl⟩
  | false =>
    simp only [decide_eq_false_iff_not]
    rintro ⟨y,v,e⟩
    exact no (sound g valid v h e)
end Arrow.Trains


-- source: Higher.lean

namespace Arrow.Higher
open Trains

-- The layout and its arithmetic certificate contain no decoder.
structure Layout (k : Nat) where
  n : Nat
  cells : 3≤n
  site : Fin k → Nat
  inside : ∀ i, 0<site i ∧ site i<n
  span : ∀ p c : Nat, p∣c*n →
    (∀ i j, p∣c*(site j-site i)) → p∣c
  missing : ∀ i, ∃ p, 3≤p ∧ p∣n ∧ ∀ j, j≠i → p∣2*site j

variable {k : Nat}
def roster (L : Layout k) (keep : Fin k → Prop) : Nat → Prop :=
  fun x => ∃ i, keep i ∧ L.site i=x

theorem located (L : Layout k) (keep : Fin k → Prop) (x : Nat) (h : roster L keep x) :
    x<L.n := by
  obtain ⟨i,_,rfl⟩ := h
  exact (L.inside i).2

theorem allWork (L : Layout k) (pos : 0<k) : solves L.n (roster L (fun _ => True)) := by
  have mem (i) : roster L (fun _ => True) (L.site i) := ⟨i,trivial,rfl⟩
  apply (coalitionIff L.cells (located L _) ⟨_,mem ⟨0,pos⟩⟩).mpr
  rintro ⟨p,ge,dvd,h⟩
  have e : p∣2 := L.span p 2 (Nat.dvd_trans dvd (Nat.dvd_mul_left _ 2))
    (fun i j => h _ _ (mem i) (mem j))
  have := Nat.le_of_dvd (by decide : 0<2) e
  omega

theorem anyOmission (L : Layout k) (keep : Fin k → Prop) (omitOne : ∃ i, ¬keep i) :
    ∃ x y, Legal L.n x ∧ Legal L.n y ∧ ∀ i, roster L keep i → ∀ t,
      listen L.n (row L.n x true 0) i t=listen L.n (row L.n y false 0) i t := by
  obtain ⟨i,no⟩ := omitOne
  obtain ⟨p,h,dvd,w⟩ := L.missing i
  have ok := legalRegular h dvd
  refine ⟨_,_,ok,ok,?_⟩
  rintro _ ⟨j,u,rfl⟩ t
  have ne : j≠i := by rintro rfl;contradiction
  have lt := (L.inside j).2
  have d := scale (regularPeriod p) (w j ne)
  rw [tap L.cells ok true t _ lt,tap L.cells ok false t _ lt]
  change regular p (t+(L.n-L.site j))=regular p (t+L.site j)
  have eq := d (t+(L.n-L.site j))
  rw [show t+(L.n-L.site j)+2*L.site j=t+L.site j+L.n by omega,ok.cyc] at eq
  exact eq.symm

theorem irreducible (L : Layout k) (pos : 0<k) (keep : Fin k → Prop) :
    solves L.n (roster L keep) ↔ ∀ i, keep i := by
  classical
  constructor
  · rintro ⟨f,good⟩ i
    apply Classical.byContradiction
    intro no
    obtain ⟨x,y,h,v,k⟩ := anyOmission L keep ⟨i,no⟩
    have eq : view L.n (roster L keep) x true=view L.n (roster L keep) y false :=
      funext fun j => funext fun t => k _ j.property _
    exact (by decide : true≠false) ((good x true h).symm.trans
      ((congrArg f eq).trans (good y false v)))
  intro yes
  have e : keep=(fun _ => True) := funext fun i => propext ⟨fun _ => trivial,fun _ => yes i⟩
  rw [e]
  exact allWork L pos

theorem distinct (L : Layout k) (i j : Fin k) (same : L.site i=L.site j) : i=j := by
  by_cases eq : i=j
  · exact eq
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let keep := fun x => x≠i
  have full : roster L keep=roster L (fun _ => True) := by
    funext x
    apply propext
    constructor
    · rintro ⟨a,_,v⟩
      exact ⟨a,trivial,v⟩
    rintro ⟨a,_,rfl⟩
    by_cases t : a=i
    · subst a;exact ⟨j,Ne.symm eq,same.symm⟩
    exact ⟨a,t,rfl⟩
  have impossible := (irreducible L pos keep).mp (by rw [full];exact allWork L pos) i
  exact False.elim (impossible rfl)

def twin : Layout 2 where
  n := 12
  cells := by decide
  site i := if i.val=0 then 2 else 3
  inside i := by split <;> decide
  span p c _ d := by
    have k : p∣c*(3-2) := d 0 1
    simpa using k
  missing i := by
    by_cases e : i.val=0
    · refine ⟨3,by decide,by decide,?_⟩
      intro j ne
      have k : j.val≠0 := fun x => ne (Fin.ext (by omega))
      rw [if_neg k];decide
    refine ⟨4,by decide,by decide,?_⟩
    intro j ne
    have u : j.val=0 := by
      by_cases q : j.val=0
      · exact q
      exact False.elim (ne (Fin.ext (by omega)))
    rw [if_pos u];decide

-- The small triple 6,10,15 in 60: differences 4 and 5 already
-- force a common period to divide 2. Erasing one leaves a train
-- of spacing 5,3 or 4 compatible with both directions.
def triSite (i : Fin 3) := if i.val=0 then 6 else if i.val=1 then 10 else 15
def triad : Layout 3 where
  n := 60
  cells := by decide
  site := triSite
  inside i := by unfold triSite;split <;> first | decide | (split <;> decide)
  span p c _ d := by
    have x : p∣c*4 := d 0 1
    have y : p∣c*5 := d 1 2
    have t := Nat.dvd_sub y x
    rw [←Nat.mul_sub,show (5:Nat)-4=1 by decide,Nat.mul_one] at t
    exact t
  missing i := by
    have casesI : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases casesI with e|e|e
    · refine ⟨5,by decide,by decide,?_⟩
      intro j ne
      have k : j.val≠0 := fun x => ne (Fin.ext (by omega))
      unfold triSite
      rw [if_neg k];split <;> decide
    · refine ⟨3,by decide,by decide,?_⟩
      intro j ne
      have k : j.val≠1 := fun x => ne (Fin.ext (by omega))
      unfold triSite
      rw [if_neg k];split <;> decide
    refine ⟨4,by decide,by decide,?_⟩
    intro j ne
    have k : j.val≠2 := fun x => ne (Fin.ext (by omega))
    unfold triSite
    split
    · decide
    rw [if_pos (by omega : j.val=1)];decide

theorem threeWay (keep : Fin 3 → Prop) :
    solves 60 (roster triad keep) ↔ ∀ i, keep i := irreducible triad (by decide) keep

end Arrow.Higher


-- source: Orders.lean

namespace Arrow.Higher
open Trains
variable {k : Nat}

def position (L : Layout k) : Fin (k+1) → Nat :=
  Fin.cases L.n (fun i => L.site i * (L.n+1))

theorem enclosed (L : Layout k) (i : Fin (k+1)) :
    0<position L i ∧ position L i < L.n*(L.n+1) := by
  have h := L.cells
  induction i using Fin.cases with
  | zero =>
    change 0<L.n ∧ L.n<L.n*(L.n+1)
    have p := Nat.mul_lt_mul_of_pos_left (by omega : 1<L.n+1) (by omega : 0<L.n)
    rw [Nat.mul_one] at p
    exact ⟨by omega,p⟩
  | succ i =>
    have a := L.inside i
    exact ⟨Nat.mul_pos a.1 (by omega : 0<L.n+1),
      Nat.mul_lt_mul_of_pos_right a.2 (by omega)⟩

theorem force (L : Layout k) (pos : 0<k) (p c : Nat) (total : p∣c*(L.n*(L.n+1)))
    (data : ∀ i j, p∣c*(position L j-position L i)) : p∣c := by
  have old : p∣c*(L.n+1) := by
    apply L.span p (c*(L.n+1))
    · rw [Nat.mul_assoc,Nat.mul_comm (L.n+1)]
      exact total
    · intro i j
      have e := data i.succ j.succ
      simp only [position,Fin.cases_succ] at e
      rw [←Nat.sub_mul] at e
      rw [Nat.mul_assoc,Nat.mul_comm (L.n+1)]
      exact e
  let i : Fin k := ⟨0,pos⟩
  have more : L.n ≤ L.site i*(L.n+1) := by
    have l := Nat.mul_le_mul_right (L.n+1) (L.inside i).1
    rw [Nat.one_mul] at l;omega
  have d : p∣c*(L.site i*(L.n+1)-L.n) := data 0 i.succ
  have u : p∣c*(L.site i*(L.n+1)) := by
    rw [Nat.mul_comm (L.site i),←Nat.mul_assoc]
    exact Nat.dvd_mul_right_of_dvd old _
  have t : p∣c*L.n := by
    have v := Nat.dvd_sub u d
    rw [←Nat.mul_sub,show L.site i*(L.n+1)-(L.site i*(L.n+1)-L.n)=L.n by omega] at v
    exact v
  have r := Nat.dvd_sub old t
  rw [←Nat.mul_sub,show L.n+1-L.n=1 by omega,Nat.mul_one] at r
  exact r

theorem erase (L : Layout k) (i : Fin (k+1)) :
    ∃ p, 3≤p ∧ p∣L.n*(L.n+1) ∧ ∀ j, j≠i → p∣2*position L j := by
  induction i using Fin.cases with
  | zero =>
    refine ⟨L.n+1,Nat.le_trans L.cells (Nat.le_succ _),Nat.dvd_mul_left ..,?_⟩
    intro j ne
    induction j using Fin.cases with
    | zero => contradiction
    | succ j =>
      change L.n+1∣2*(L.site j*(L.n+1))
      rw [←Nat.mul_assoc]
      exact Nat.dvd_mul_left ..
  | succ a =>
    obtain ⟨p,l,v,h⟩ := L.missing a
    refine ⟨p,l,Nat.dvd_mul_right_of_dvd v _,?_⟩
    intro j ne
    induction j using Fin.cases with
    | zero => exact Nat.dvd_trans v (Nat.dvd_mul_left L.n 2)
    | succ j =>
      change p∣2*(L.site j*(L.n+1))
      rw [←Nat.mul_assoc]
      exact Nat.dvd_mul_right_of_dvd (h j (fun e => ne (congrArg Fin.succ e))) _

def grow (L : Layout k) (hk : 0<k) : Layout (k+1) where
  n := L.n*(L.n+1)
  cells := Nat.le_trans L.cells (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  site := position L
  inside := enclosed L
  span := force L hk
  missing := erase L

def witness : (k : Nat) → Layout (k+2)
  | 0 => twin
  | k+1 => grow (witness k) (by omega)

-- Quantifier order: each omitted coalition has its own adversarial
-- pair; no one pair is claimed to hide simultaneously from all.
theorem arbitraryOrder (k : Nat) :
    ∃ L : Layout (k+2),
      (∀ i j, L.site i=L.site j → i=j) ∧
      solves L.n (roster L (fun _ => True)) ∧
      ∀ keep : Fin (k+2) → Prop, (∃ i, ¬keep i) →
       ∃ x y, Legal L.n x ∧ Legal L.n y ∧ ∀ i, roster L keep i → ∀ t,
        listen L.n (row L.n x true 0) i t=listen L.n (row L.n y false 0) i t :=
  ⟨witness k,distinct _,allWork _ (by omega),anyOmission _⟩
end Arrow.Higher


-- source: Distrust.lean

namespace Arrow.Trains
variable {n : Nat} {S : Nat → Prop}
abbrev Mask := Nat → Prop
abbrev Family := Mask → Prop
abbrev Record (n : Nat) (S : Mask) := {j // S j} → Fin n → Bool
def plausible (n : Nat) (S : Mask) (F : Family) (o : Record n S) (d : Bool) :=
  ∃ x H, Legal n x ∧ F H ∧ ∀ i : {j // S j}, H i.val → o i = view n S x d i

def resilient (n : Nat) (S : Mask) (F : Family) :=
  ∃ f : Record n S → Bool, ∀ o d, plausible n S F o d → f o=d

def common (S U V : Mask) : Mask := fun i => S i ∧ U i ∧ V i

-- No need to assume a nonempty intersection; the empty one is blind.
theorem hidden (g : 3≤n) (valid : ∀ i, S i → i<n) (bad : aliases n S) :
    ∃ x y, Legal n x ∧ Legal n y ∧ ∀ i, S i → ∀ t,
      listen n (row n x true 0) i t=listen n (row n y false 0) i t := by
  by_cases h : ∃ i, S i
  · obtain ⟨r,m,l⟩ := Nine.TDR.least _ h
    exact everlasting g valid r m l bad
  exact ⟨_,_,legalRegular g (Nat.dvd_refl n),legalRegular g (Nat.dvd_refl n),
    fun i m => False.elim (h ⟨i,m⟩)⟩

-- One unknown set of reliable whole records per execution; no failure
-- probabilities or independence. The two explanations can use distinct sets.
theorem maskLaw (g : 3≤n) (valid : ∀ i, S i → i<n) (F : Family) :
    resilient n S F ↔ ∀ U V, F U → F V → ¬aliases n (common S U V) := by
  classical
  constructor
  · rintro ⟨f,k⟩ U V u v bad
    obtain ⟨x,y,h,l,e⟩ := hidden g (fun i p => valid i p.1) bad
    let o : Record n S := fun i => if U i.val then view n S x true i else view n S y false i
    have a : plausible n S F o true := ⟨x,U,h,u,fun _ w => if_pos w⟩
    have b : plausible n S F o false := by
      refine ⟨y,V,l,v,?_⟩
      intro i w
      by_cases m : U i.val
      · unfold o; rw [if_pos m]
        exact funext fun t => e i.val ⟨i.property,m,w⟩ t.val
      exact if_neg m
    exact (by decide : true≠false) ((k _ _ a).symm.trans (k _ _ b))
  intro ok
  refine ⟨fun o => decide (plausible n S F o true),?_⟩
  intro o d h
  cases d with
  | true => exact decide_eq_true h
  | false =>
    simp only [decide_eq_false_iff_not]
    obtain ⟨y,V,l,v,b⟩ := h
    rintro ⟨x,U,r,u,a⟩
    apply ok U V u v
    apply sound g (fun i m => valid i m.1) r l
    funext i
    exact (a ⟨i.val,i.property.1⟩ i.property.2.1).symm.trans
      (b ⟨i.val,i.property.1⟩ i.property.2.2)

def duo (s : Nat) : Mask := fun i => i=0 ∨ i=s

theorem resonant {s : Nat} (g : 3≤n) (small : s<n)
    (hs : 3≤s) (part : s∣n) : ¬solves n (duo s) := by
  have valid : ∀ i, duo s i → i<n := by
    intro i h; unfold duo at h;omega
  rw [coalitionIff g valid ⟨0,Or.inl rfl⟩]
  apply not_not_intro
  refine ⟨s,hs,part,?_⟩
  intro i j a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp
  exact Nat.dvd_mul_left ..

-- The fastest two one-pulse designs, in their respective regimes,
-- both lose the direction guarantee completely when pulse count is hidden.
theorem priceOfSpeed (m : Nat) (p : 0<m) :
    (genuine (12*m) (4*m) (8*m) 0 0 ∧ ¬solves (12*m) (duo (4*m))) ∧
    (genuine (12*m) (3*m) (18*m) 1 0 ∧ ¬solves (12*m) (duo (3*m))) := by
  have r := reversal m p
  exact ⟨⟨r.1,resonant (by omega) (by omega) (by omega) ⟨3,by omega⟩⟩,
    ⟨r.2.2.1,resonant (by omega) (by omega) (by omega) ⟨4,by omega⟩⟩⟩

theorem adjacent (g : 3≤n) : solves n (duo 1) := by
  have valid : ∀ i, duo 1 i → i<n := by
    intro i h;unfold duo at h;omega
  apply (coalitionIff g valid ⟨0,Or.inl rfl⟩).mpr
  rintro ⟨p,h,_,w⟩
  have l : p∣2 := w 0 1 (Or.inl rfl) (Or.inr rfl)
  have := Nat.le_of_dvd (by decide : 0<2) l
  omega
end Arrow.Trains


-- source: Adaptive.lean

namespace Arrow.Trains
variable {n : Nat} {S : Nat → Prop}
abbrev Site (S : Mask) := {i // S i}
abbrev Frame (n : Nat) := Fin n → Bool

-- A single site's tape fixes the whole train given the direction.
theorem determines (g : 3≤n) (valid : ∀ i, S i → i<n)
    (r : Site S) (x y : Bits) (d : Bool) (a : Legal n x) (b : Legal n y)
    (h : view n S x d r=view n S y d r) : x=y := by
  let l := if d then n-r.val else r.val
  have same : Nine.Sep.skip x l = Nine.Sep.skip y l := by
    apply Nine.ISEI.block (Nine.Sep.translate a.cyc _) (Nine.Sep.translate b.cyc _) (by omega : 0<n)
    intro t ht
    have e := congrFun h ⟨t,ht⟩
    unfold view at e
    rw [tap g a d t _ (valid _ r.property),tap g b d t _ (valid _ r.property)] at e
    exact e
  exact Classical.byContradiction fun e =>
    Nine.Sep.shiftedNe a.cyc b.cyc (by omega) (by omega) e l same

def separatesAt (n : Nat) (S : Mask) (r j : Site S) (o : Frame n) :=
  ∀ x y, Legal n x → Legal n y → view n S x true r=o → view n S y false r=o →
    view n S x true j ≠ view n S y false j

theorem discriminator (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) (ok : solves n S)
    (o : Frame n) : ∃ j, separatesAt n S r j o := by
  classical
  by_cases both : ∃ x y, Legal n x ∧ Legal n y ∧
      view n S x true r=o ∧ view n S y false r=o
  · obtain ⟨x,y,a,b,u,v⟩ := both
    obtain ⟨f,h⟩ := ok
    have diff : ∃ j, view n S x true j ≠ view n S y false j := by
      apply Classical.byContradiction
      intro no
      have eq : view n S x true=view n S y false :=
        funext fun j => Classical.byContradiction (fun bad => no ⟨j,bad⟩)
      exact (by decide : true≠false) ((h x true a).symm.trans
        ((congrArg f eq).trans (h y false b)))
    obtain ⟨j,e⟩ := diff
    refine ⟨j,?_⟩
    intro z w l k u' v'
    rw [determines g valid r z x true l a (u'.trans u.symm),
        determines g valid r w y false k b (v'.trans v.symm)]
    exact e
  exact ⟨r,fun x y a b u v => False.elim (both ⟨x,y,a,b,u,v⟩)⟩

-- The choice function sees ONLY the first frame. Observation budgets
-- count site records, not elapsed time or communication.
def twoReads (n : Nat) (S : Mask) (r : Site S) :=
  ∃ (pick : Frame n → Site S) (f : Frame n → Frame n → Bool),
    ∀ x d, Legal n x →
      f (view n S x d r) (view n S x d (pick (view n S x d r)))=d

theorem adaptiveIff (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) :
    twoReads n S r ↔ solves n S := by
  classical
  constructor
  · rintro ⟨pick,f,h⟩
    exact ⟨fun v => f (v r) (v (pick (v r))),h⟩
  intro ok
  let pick := fun o => Classical.choose (discriminator g valid r ok o)
  let trial := fun o z => ∃ x, Legal n x ∧ view n S x true r=o ∧ view n S x true (pick o)=z
  refine ⟨pick,fun o z => decide (trial o z),?_⟩
  intro x d h
  cases d with
  | true => exact decide_eq_true ⟨x,h,rfl,rfl⟩
  | false =>
    simp only [decide_eq_false_iff_not]
    rintro ⟨y,a,u,v⟩
    exact Classical.choose_spec (discriminator g valid r ok (view n S x false r)) y x a h u rfl v

theorem oneReadFails (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) :
    ¬∃ f : Frame n → Bool, ∀ x d, Legal n x → f (view n S x d r)=d := by
  rintro ⟨f,q⟩
  have hi := valid r.val r.property
  have h := legalRegular g (Nat.dvd_refl n)
  have l := shifted (by omega : 0<n) h (2*(n-r.val))
  have eq : view n S (regular n) true r =
      view n S (Nine.Sep.skip (regular n) (2*(n-r.val))) false r := by
    funext t
    unfold view
    rw [tap g h true _ _ hi,tap g l false _ _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte,Nine.Sep.skip]
    rw [show t.val+r.val+2*(n-r.val)=t.val+(n-r.val)+n by omega,h.cyc]
  exact (by decide : true≠false) ((q _ true h).symm.trans
    ((congrArg f eq).trans (q _ false l)))

theorem unboundedGap (k : Nat) :
    ∃ L : Higher.Layout (k+2),
      (∀ keep, solves L.n (Higher.roster L keep) ↔ ∀ i, keep i) ∧
      (∃ r, twoReads L.n (Higher.roster L (fun _ => True)) r) ∧
      (∀ r, twoReads L.n (Higher.roster L (fun _ => True)) r) := by
  let L := Higher.witness k
  have a := Higher.allWork L (by omega)
  have b := fun r => (adaptiveIff L.cells (Higher.located L _) r).mpr a
  exact ⟨L,Higher.irreducible L (by omega),⟨⟨_,⟨0,trivial,rfl⟩⟩,b _⟩,b⟩
-- No need to have recorded the other sites while choosing.
def later (n : Nat) (S : Mask) (x : Bits) (d : Bool) (j : Site S) : Frame n :=
  fun t => listen n (row n x d 0) j.val (t.val+n)

theorem online (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) :
    solves n S ↔
      ∃ (pick : Frame n → Site S) (f : Frame n → Frame n → Bool),
      ∀ x d, Legal n x →
        f (view n S x d r) (later n S x d (pick (view n S x d r)))=d := by
  have same (x d) (h : Legal n x) (j : Site S) : later n S x d j=view n S x d j := by
    funext t
    unfold later view
    rw [tap g h d _ _ (valid _ j.property),tap g h d _ _ (valid _ j.property),
      Nat.add_right_comm,h.cyc]
  rw [← adaptiveIff g valid r]
  constructor
  · rintro ⟨pick,f,e⟩
    exact ⟨pick,f,fun x d h => by rw [same _ _ h];exact e x d h⟩
  rintro ⟨pick,f,e⟩
  exact ⟨pick,f,fun x d h => by rw [← same _ _ h (pick _)];exact e x d h⟩
end Arrow.Trains


-- source: Reset.lean


namespace Arrow.Trains
open Nine.Sep
variable {n : Nat} {S : Mask}
-- Fix one direction for the entire run. Only an initial rotation may
-- change at circuit boundaries. The train has one pulse, never vanishes.
abbrev Policy (n : Nat) (S : Mask) :=
  (t : Nat) → (Fin t → Frame n) → Site S

def encounter (n : Nat) (S : Mask) (q : Policy n S) (d : Bool)
    (phase : Nat → Fin n) (o : Nat → Frame n) :=
  ∀ t, view n S (skip (regular n) (phase t).val) d
      (q t (fun i => o i.val)) = o t

theorem possibleRotation (g : 3≤n) (u : Fin n) :
    Legal n (skip (regular n) u.val) :=
  shifted (by omega : 0<n) (legalRegular g (Nat.dvd_refl _)) _

def zeroFrame (n : Nat) : Frame n := fun i => regular n i.val

theorem center (g : 3≤n) (valid : ∀ i, S i → i<n) (d : Bool) (j : Site S) :
    ∃ u : Fin n, view n S (skip (regular n) u.val) d j = zeroFrame n := by
  let c := if d then j.val else n-j.val
  have h := valid j.val j.property
  have pos : 0<n := by omega
  let u : Fin n := ⟨c%n,Nat.mod_lt _ pos⟩
  refine ⟨u,?_⟩
  funext i
  unfold view zeroFrame
  rw [tap g (possibleRotation g u) d i.val j.val h]
  let z := i.val+(if d then n-j.val else j.val)
  change regular n (z+c%n)=regular n i.val
  have eq := modulo (translate (regularPeriod n) z) c
  change regular n (c%n+z)=regular n (c+z) at eq
  rw [Nat.add_comm z,eq,show c+z=i.val+n by unfold c z;cases d <;> simp <;> omega,
      regularPeriod]

-- For a known policy, the phase sequence can be fixed from a common
-- transcript, not chosen by an oracle after seeing the actual run.
theorem resetTrap (g : 3≤n) (valid : ∀ i, S i → i<n) (q : Policy n S) :
    ∃ o, ∀ d, ∃ phase, encounter n S q d phase o := by
  refine ⟨fun _ => zeroFrame n,?_⟩
  intro d
  have k (t : Nat) := center g valid d (q t (fun _ => zeroFrame n))
  exact ⟨fun t => Classical.choose (k t),fun t => Classical.choose_spec (k t)⟩

theorem noSerial (g : 3≤n) (valid : ∀ i, S i → i<n) :
    ¬∃ (q : Policy n S) (f : (Nat → Frame n) → Bool),
       ∀ d phase o, encounter n S q d phase o → f o=d := by
  rintro ⟨q,f,w⟩
  obtain ⟨o,h⟩ := resetTrap g valid q
  obtain ⟨a,b⟩ := h true
  obtain ⟨c,e⟩ := h false
  exact (by decide : true≠false) ((w _ a o b).symm.trans (w _ c o e))

theorem concurrent (g : 3≤n) :
    ∃ f : Record n (duo 1) → Bool, ∀ d (phase : Nat → Fin n) t,
       f (view n (duo 1) (skip (regular n) (phase t).val) d)=d := by
  obtain ⟨f,h⟩ := adjacent g
  exact ⟨f,fun d p t => h _ d (possibleRotation g (p t))⟩
end Arrow.Trains


-- source: Drift.lean

namespace Arrow.Drift

-- Normalized observations: first read reveals a regime p independent of the
-- unknown sign. Each subsequent read gives an allowed displacement y.
-- Reads are nondestructive. Any allowed reply can follow any feasible prefix.
variable {I P Y : Type}
abbrev Channel (I P Y : Type) := P → Bool → I → I → Y → Prop
structure Plan (I P Y : Type) where
  first : I
  ask : P → List Y → I

-- Replies stored newest first. A policy gets no sign or future reply.
def last (q : Plan I P Y) (p : P) : List Y → I
  | [] => q.first
  | _::l => q.ask p l

variable (R : Channel I P Y)
def feasible (q : Plan I P Y) (p : P) (d : Bool) : List Y → Prop
  | [] => True
  | y::l => feasible q p d l ∧ R p d (last q p l) (q.ask p l) y

def solvesIn (m : Nat) :=
  ∃ (q : Plan I P Y) (f : P → List Y → Bool),
    ∀ p d l, l.length=m → feasible R q p d l → f p l=d

def edge (p : P) (i j : I) :=
  ∀ y, R p true i j y → R p false i j y → False

def hub := ∃ i, ∀ p, ∃ j, edge R p i j
def covered := ∀ p, ∃ i j, edge R p i j

theorem decision (m : Nat) :
    solvesIn R m ↔ ∃ q, ∀ p l, l.length=m →
    feasible R q p true l → feasible R q p false l → False := by
  classical
  constructor
  · rintro ⟨q,f,h⟩
    exact ⟨q,fun p l a u v => (by decide : true≠false)
      ((h p true l a u).symm.trans (h p false l a v))⟩
  rintro ⟨q,h⟩
  refine ⟨q,fun p l => decide (feasible R q p true l),?_⟩
  intro p d l a b
  cases d with
  | true => exact decide_eq_true b
  | false => exact decide_eq_false fun z => h p l a z b

theorem one [Nonempty P] : ¬solvesIn R 0 := by
  rintro ⟨q,f,h⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  exact (by decide : true≠false) ((h p true [] rfl trivial).symm.trans (h p false [] rfl trivial))

theorem two : solvesIn R 1 ↔ hub R := by
  rw [decision]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q.first,fun p => ⟨q.ask p [],fun y a b => h p [y] rfl ⟨trivial,a⟩ ⟨trivial,b⟩⟩⟩
  rintro ⟨i,k⟩
  refine ⟨⟨i,fun p _ => Classical.choose (k p)⟩,?_⟩
  intro p l a u v
  match l with
  | [y] => exact Classical.choose_spec (k p) y u.2 v.2
  | [] | _::_::_ => simp at a

theorem badRegime (p : P) (bad : ¬∃ i j, edge R p i j) (q : Plan I P Y) :
    ∃ tape : Nat → List Y, (tape 0=[]) ∧
    (∀ t, ∃ y, tape (t+1)=y::tape t) ∧
    (∀ t, (tape t).length=t ∧ feasible R q p true (tape t) ∧ feasible R q p false (tape t)) := by
  classical
  have same (l : List Y) :
      ∃ y, R p true (last q p l) (q.ask p l) y ∧ R p false (last q p l) (q.ask p l) y := by
    apply Classical.byContradiction
    intro e
    exact bad ⟨_,_,fun y a b => e ⟨y,a,b⟩⟩
  let tape := fun n => Nat.rec (motive:=fun _ => List Y) [] (fun _ l => Classical.choose (same l)::l) n
  refine ⟨tape,rfl,fun _ => ⟨_,rfl⟩,?_⟩
  intro t
  induction t with
  | zero => exact ⟨rfl,trivial,trivial⟩
  | succ t h =>
    have e := Classical.choose_spec (same (tape t))
    exact ⟨congrArg Nat.succ h.1,⟨h.2.1,e.1⟩,⟨h.2.2,e.2⟩⟩

theorem requiresPair (m : Nat) (ok : solvesIn R m) : covered R := by
  obtain ⟨q,h⟩ := (decision R m).mp ok
  intro p
  apply Classical.byContradiction
  intro bad
  obtain ⟨tape,_,_,u⟩ := badRegime R p bad q
  exact h p _ (u m).1 (u m).2.1 (u m).2.2

theorem three [Nonempty I] : solvesIn R 2 ↔ covered R := by
  refine ⟨requiresPair R 2,?_⟩
  intro h
  let i := fun p => Classical.choose (h p)
  have k (p) : ∃ j, edge R p (i p) j := Classical.choose_spec (h p)
  obtain ⟨r⟩ := (inferInstance : Nonempty I)
  apply (decision R 2).mpr
  refine ⟨⟨r,fun p l => if l.isEmpty then i p else Classical.choose (k p)⟩,?_⟩
  intro p l a u v
  match l with
  | [y,z] => exact Classical.choose_spec (k p) y u.2 v.2
  | [] | [_] | _::_::_::_ => simp at a

theorem trichotomy [Nonempty I] [Nonempty P] :
    ¬solvesIn R 0 ∧ (solvesIn R 1 ↔ hub R) ∧ (solvesIn R 2 ↔ covered R) ∧
      ((∃ m, solvesIn R m) ↔ solvesIn R 2) :=
  ⟨one R,two R,three R,fun ⟨m,h⟩ => (three R).mpr (requiresPair R m h),fun h => ⟨_,h⟩⟩
end Arrow.Drift


-- source: Thousand.lean

namespace Arrow.Drift
abbrev Three := Fin 3
def address (i : Three) := if i.val=0 then 0 else if i.val=1 then 505 else 636
def cycle (p : Three) := if p.val=0 then 7 else if p.val=1 then 11 else 13
-- Encode a shift in {-1,0,1} with an added 1 on both sides; the
-- modulus divides 1001, so the added circumference changes no residue.
def report (p : Three) (d : Bool) (i j e : Three) :=
  let offset := if d then address j + 1001 - address i else address i + 1001 - address j
  (offset + e.val) % cycle p

def bounded : Channel Three Three Nat :=
  fun p d i j y => ∃ e, report p d i j e=y
def clean : Channel Three Three Nat :=
  fun p d i j y => report p d i j 1=y

def diff (p i j : Three) :=
  ∀ a b, report p true i j a≠report p false i j b
instance decDiff (p i j : Three) : Decidable (diff p i j) := by unfold diff;infer_instance

theorem boundedEdge (p i j : Three) :
    edge bounded p i j ↔ diff p i j := by
  constructor
  · intro h a b eq
    exact h _ ⟨a,eq⟩ ⟨b,rfl⟩
  rintro h _ ⟨a,rfl⟩ ⟨b,e⟩
  exact h a b e.symm

theorem pairs : ∀ p i j, diff p i j ↔ i≠j ∧ i≠p ∧ j≠p := by decide +kernel

theorem needThree :
    ¬solvesIn bounded 0 ∧ ¬solvesIn bounded 1 ∧ solvesIn bounded 2 := by
  refine ⟨one _,?_,?_⟩
  · rw [two]
    rintro ⟨i,h⟩
    obtain ⟨j,k⟩ := h i
    exact ((pairs i i j).mp ((boundedEdge ..).mp k)).2.1 rfl
  apply (three bounded).mpr
  intro p
  have s : ∀ p : Three, p+1≠p+2 ∧ p+1≠p ∧ p+2≠p := by decide +kernel
  exact ⟨p+1,p+2,(boundedEdge ..).mpr ((pairs ..).mpr (s p))⟩

theorem cleanTwo : ¬solvesIn clean 0 ∧ solvesIn clean 1 := by
  refine ⟨one _,(two clean).mpr ⟨0,?_⟩⟩
  intro p
  have sep : ∀ p : Three, report p true 0 1 1 ≠ report p false 0 1 1 := by decide +kernel
  exact ⟨1,fun _ a b => sep p (a.trans b.symm)⟩
end Arrow.Drift


-- source: ReadGame.lean


/- No query can see a hidden world or a future answer. The list is an
   inventory of unused coordinates. A duplicate label denotes a second
   independent channel, not a free reread. The main construction is distinct. -/
namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]

structure System (W I Y : Type) where
  value : W → Bool
  read : I → W → Y

def miss (u v : Y) : Nat := if u=v then 0 else 1

theorem triangle (u v z : Y) : miss u v ≤ miss u z + miss v z := by
  by_cases h : u=z
  · subst z; simp [miss,eq_comm]
  simp [miss,h];split <;> omega

variable (C : System W I Y)
def dist (x y : W) : List I → Nat
  | [] => 0
  | i::s => miss (C.read i x) (C.read i y) + dist x y s

theorem across (x y : W) (s t : List I) :
    dist C x y (s++t)=dist C x y s+dist C x y t := by
  induction s with
  | nil => simp [dist]
  | cons i s h => simp [dist,h,Nat.add_assoc]

theorem permutation (x y : W) {s t : List I} (p : s.Perm t) :
    dist C x y s = dist C x y t := by
  induction p with
  | nil => rfl
  | cons i _ h => simp [dist,h]
  | swap => simp only [dist]; omega
  | trans _ _ h k => exact h.trans k

theorem lengthCap (x y : W) (s : List I) : dist C x y s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s h => rw [dist,List.length_cons];unfold miss;split <;> omega

theorem aligned (x y : W) (s : List I) :
    dist C x y s=0 ↔ ∀ i ∈ s, C.read i x=C.read i y := by
  induction s with
  | nil => simp [dist]
  | cons i s h =>
    simp [dist,miss,h]

def close (C : System W I Y) (b : Nat) (l : W → Nat) :=
  ∀ x y, l x≤b → l y≤b → C.value x=C.value y

def bump (l : W → Nat) (i : I) (r : Y) :=
  fun x => l x+miss (C.read i x) r

-- Win is a finite decision tree with arbitrary branching alphabets.
-- Erasures are marked and do not spend the substitution budget.
def win (b : Nat) : Nat → List I → (W → Nat) → Nat → Prop
  | 0,_,l,_ => close C b l
  | m+1,s,l,h => close C b l ∨
    ∃ i t, s.Perm (i::t) ∧
    (∀ r, win b m t (bump C l i r) h) ∧ (0<h → win b m t l (h-1))

def can (s : List I) (b h m : Nat) := win C b m s (fun _ => 0) h
def enough (s : List I) (b h : Nat) :=
  ∀ x y, C.value x ≠ C.value y → 2*b+h<dist C x y s
def thin (s : List I) (a : Nat) :=
  ∀ x y, C.value x = C.value y → x≠y → s.length≤a+dist C x y s

theorem noConfusion {b m h : Nat} {s : List I} {l : W → Nat}
    (w : win C b m s l h) (x y : W) (ne : C.value x ≠ C.value y)
    (lx : l x ≤ b) (ly : l y ≤ b) :
    2*b+h < l x+l y+dist C x y s ∧ 2*b+h < l x+l y+m := by
  induction m generalizing s l h with
  | zero => exact False.elim (ne (w x y lx ly))
  | succ m ih =>
    rw [win] at w
    rcases w with z | ⟨i,t,p,r,e⟩
    · exact False.elim (ne (z x y lx ly))
    rw [permutation C x y p,dist]
    by_cases j : C.read i x=C.read i y
    · have a : bump C l i (C.read i y) x=l x := by simp [bump,miss,j]
      have c : bump C l i (C.read i y) y=l y := by simp [bump,miss]
      have u := ih (r _) (a.symm ▸ lx : bump C l i (C.read i y) x≤b) (by rwa [c])
      omega
    have d : miss (C.read i x) (C.read i y)=1 := if_neg j
    by_cases k : 0<h
    · have u := ih (e k) lx ly
      omega
    by_cases q : l x<b
    · have a : bump C l i (C.read i y) x=l x+1 := by simp [bump,d]
      have c : bump C l i (C.read i y) y=l y := by simp [bump,miss]
      have u := ih (r (C.read i y)) (by omega) (by omega)
      omega
    by_cases v : l y<b
    · have a : bump C l i (C.read i x) y=l y+1 := by simp [bump,miss,Ne.symm j]
      have c : bump C l i (C.read i x) x=l x := by simp [bump,miss]
      have u := ih (r (C.read i x)) (by omega) (by omega)
      omega
    omega

theorem necessity {s : List I} {b h m : Nat} (w : can C s b h m) : enough C s b h := by
  intro x y ne
  simpa using (noConfusion C w x y ne (Nat.zero_le b) (Nat.zero_le b)).1
end ReadGame


-- source: Policy.lean

namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]
variable (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h a t m : Nat}

-- t counts only non-erased replies. The third inequality prevents
-- excessive future ambiguity by steering the next read at equality.
structure Ledger (s : List I) (l : W → Nat) (b h a t : Nat) : Prop where
  reserve : ∀ x y, C.value x≠C.value y → 2*b+h<l x+l y+dist C x y s
  same : ∀ x y, C.value x=C.value y → x≠y →
    t+s.length≤a+l x+l y+dist C x y s
  balance : ∀ x y, C.value x≠C.value y → l x≤b → l y≤b →
    t≤a+b+1+l x+l y

def tight (l : W → Nat) (b a t : Nat) (x y : W) :=
  C.value x≠C.value y ∧ l x≤b ∧ l y≤b ∧ t=a+b+1+l x+l y

def focus (l : W → Nat) (b a t : Nat) (i : I) :=
  ∀ x y, tight C l b a t x y → C.read i x≠C.read i y

theorem single (v : Ledger C s l b h a t) {x y : W} (r : tight C l b a t x y)
    (z : W) (lz : l z≤b) : z=x ∨ z=y := by
  obtain ⟨k,_,_,eq⟩ := r
  by_cases p : z=x
  · exact .inl p
  by_cases q : z=y
  · exact .inr q
  by_cases e : C.value x=C.value z
  · have := v.same x z e (Ne.symm p)
    have := lengthCap C x z s
    omega
  have f : C.value y=C.value z := by
    cases a1 : C.value x <;> cases a2 : C.value y <;> cases a3 : C.value z <;>
      simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true]
  have := v.same y z f (Ne.symm q)
  have := lengthCap C y z s
  omega

theorem pick (v : Ledger C s l b h a t) (pending : ¬close C b l) :
    ∃ i u, s.Perm (i::u) ∧ focus C l b a t i := by
  classical
  have find (x y) (ne : C.value x≠C.value y) (lx : l x≤b) (ly : l y≤b) :
      ∃ i u, s.Perm (i::u) ∧ C.read i x≠C.read i y := by
    have pos := v.reserve x y ne
    have some : ∃ i ∈ s, C.read i x≠C.read i y := by
      apply Classical.byContradiction
      intro no
      have q := (aligned C x y s).mpr
        (fun i m => Classical.byContradiction fun e => no ⟨i,m,e⟩)
      omega
    obtain ⟨i,mem,k⟩ := some
    obtain ⟨u,w,eq⟩ := List.mem_iff_append.mp mem
    exact ⟨i,u++w,eq.symm ▸ List.perm_middle,k⟩
  by_cases r : ∃ x y, tight C l b a t x y
  · obtain ⟨x,y,z⟩ := r
    obtain ⟨i,u,d,q⟩ := find x y z.1 z.2.1 z.2.2.1
    refine ⟨i,u,d,?_⟩
    intro f g k
    have ne := k.1
    rcases single C v z f k.2.1 with rfl|rfl <;>
      rcases single C v z g k.2.2.1 with rfl|rfl <;> first | exact q | exact Ne.symm q | contradiction
  have e : ∃ x y, C.value x≠C.value y ∧ l x≤b ∧ l y≤b := by
    apply Classical.byContradiction
    intro no
    exact pending fun x y hx hy => Classical.byContradiction fun ne => no ⟨x,y,ne,hx,hy⟩
  obtain ⟨x,y,ne,hx,hy⟩ := e
  obtain ⟨i,u,d,_⟩ := find x y ne hx hy
  exact ⟨i,u,d,fun z w k => False.elim (r ⟨z,w,k⟩)⟩

theorem answer (v : Ledger C s l b h a t) {u : List I} {i : I}
    (p : s.Perm (i::u)) (f : focus C l b a t i) (r : Y) :
    Ledger C u (bump C l i r) b h a (t+1) := by
  constructor
  · intro x y ne
    have m := v.reserve x y ne
    rw [permutation C x y p,dist] at m
    have := triangle (C.read i x) (C.read i y) r
    unfold bump;omega
  · intro x y eq ne
    have m := v.same x y eq ne
    rw [permutation C x y p,dist,p.length_eq,List.length_cons] at m
    have := triangle (C.read i x) (C.read i y) r
    unfold bump;omega
  intro x y ne hx hy
  unfold bump at hx hy ⊢
  have m := v.balance x y ne (by omega) (by omega)
  by_cases eq : t=a+b+1+l x+l y
  · have z : miss (C.read i x) (C.read i y)=1 := if_neg (f x y ⟨ne,by omega,by omega,eq⟩)
    have := triangle (C.read i x) (C.read i y) r
    omega
  omega

theorem hole (v : Ledger C s l b h a t) {u : List I} {i : I}
    (p : s.Perm (i::u)) (k : 0<h) : Ledger C u l b (h-1) a t := by
  have e (x y) : miss (C.read i x) (C.read i y)≤1 := by unfold miss;split <;> omega
  refine ⟨?_,?_,v.balance⟩
  · intro x y ne
    have m := v.reserve x y ne
    rw [permutation C x y p,dist] at m
    have := e x y
    omega
  intro x y eq ne
  have m := v.same x y eq ne
  rw [permutation C x y p,dist,p.length_eq,List.length_cons] at m
  have := e x y
  omega

theorem finish (v : Ledger C s l b h a t) (room : a+3*b+2+h≤m+t) : win C b m s l h := by
  classical
  induction m generalizing s l h t with
  | zero =>
    intro x y hx hy
    apply Classical.byContradiction
    intro no
    have := v.balance x y no hx hy
    omega
  | succ m ih =>
    rw [win]
    by_cases e : close C b l
    · exact Or.inl e
    obtain ⟨i,u,p,f⟩ := pick C v e
    exact Or.inr ⟨i,u,p,fun r => ih (answer C v p f r) (by omega),
      fun k => ih (hole C v p k) (by omega)⟩

theorem budgetIff (n : thin C s a) (room : a+3*b+2+h≤m) :
    can C s b h m ↔ enough C s b h := by
  refine ⟨necessity C,?_⟩
  intro ok
  have v : Ledger C s (fun _ => 0) b h a 0 := by
    constructor
    · simpa using ok
    · simpa using n
    exact fun _ _ _ _ _ => Nat.zero_le _
  exact finish C v (by omega)

end ReadGame


-- source: Fork.lean

namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]
variable (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h m : Nat}

-- Along the truthful x-path at most one of y,z incurs a mismatch per step.
def fork :=
  ∃ x y z, C.value x≠C.value y ∧ C.value x≠C.value z ∧
    ∀ i, C.read i x=C.read i y ∨ C.read i x=C.read i z

theorem lower (x y z : W) (p : C.value x≠C.value y) (q : C.value x≠C.value z)
    (branch : ∀ i, C.read i x=C.read i y ∨ C.read i x=C.read i z)
    (w : win C b m s l h) (zero : l x=0) (small : l y+l z≤2*b+1) :
    3*b+2+h≤m+l y+l z := by
  induction m generalizing s l with
  | zero =>
    have a : l y>b := Nat.lt_of_not_ge fun a => p (w x y (by omega) a)
    have b' : l z>b := Nat.lt_of_not_ge fun a => q (w x z (by omega) a)
    omega
  | succ m ih =>
    by_cases atLimit : l y+l z=2*b+1
    · by_cases a : l y≤b
      · have := (noConfusion C w x y p (by omega) a).2
        omega
      have := (noConfusion C w x z q (by omega) (by omega)).2
      omega
    rw [win] at w
    rcases w with closed|⟨i,t,_,step,_⟩
    · have a : l y>b := Nat.lt_of_not_ge fun a => p (closed x y (by omega) a)
      have b' : l z>b := Nat.lt_of_not_ge fun a => q (closed x z (by omega) a)
      omega
    have bound : bump C l i (C.read i x) y + bump C l i (C.read i x) z ≤ l y+l z+1 := by
      unfold bump miss
      rcases branch i with r|r <;> simp only [r, ↓reduceIte] <;> split <;> omega
    have := ih (step (C.read i x)) (by simp [bump,miss,zero]) (by omega)
    omega

theorem forkBound (f : fork C) (w : can C s b h m) : 3*b+2+h≤m := by
  obtain ⟨x,y,z,p,q,d⟩ := f
  exact lower C x y z p q d w rfl (by simp)

theorem sharp (n : thin C s 0) (f : fork C) (b h m : Nat) :
    can C s b h m ↔ enough C s b h ∧ 3*b+2+h≤m := by
  constructor
  · exact fun w => ⟨necessity C w,forkBound C f w⟩
  rintro ⟨d,r⟩
  exact (budgetIff C n (by omega)).mpr d

end ReadGame


-- source: RingRead.lean

namespace Panel
open scoped Classical
open Arrow Arrow.Trains ReadGame
abbrev World (n : Nat) := Bool × {x : Bits // Legal n x}
def channel (n : Nat) : System (World n) (Fin n) (Frame n) where
  value w := w.1
  read i w := view n (fun j => j<n) w.2.val w.1 ⟨i.val,i.isLt⟩

variable {n : Nat}
theorem injective (g : 3≤n) (x y : World n) (d : x.1=y.1) (i : Fin n)
    (eq : (channel n).read i x=(channel n).read i y) : x=y := by
  rcases x with ⟨a,⟨x,h⟩⟩
  rcases y with ⟨b,⟨y,k⟩⟩
  change a=b at d
  subst b
  have e := determines (S:=fun j => j<n) g (fun _ h => h) ⟨i.val,i.isLt⟩ x y a h k eq
  subst y;rfl

theorem noSlack (g : 3≤n) (s : List (Fin n)) : thin (channel n) s 0 := by
  intro x y eq ne
  induction s with
  | nil => simp [dist]
  | cons i s ih =>
    have e : (channel n).read i x≠(channel n).read i y :=
      fun h => ne (injective g x y eq i h)
    rw [dist,miss,if_neg e,List.length_cons];omega

theorem ringFork (g : 3≤n) (four : 4∣n) : fork (channel n) := by
  have a := legalRegular (by decide : 3≤4) four
  have c := shifted (by omega : 0<n) a 2
  refine ⟨⟨true,_,a⟩,⟨false,_,a⟩,⟨false,_,c⟩,(by decide : true≠false),(by decide : true≠false),?_⟩
  intro i
  have hi := i.isLt
  have same (k t : Nat) (r : (2*i.val+k)%4=0) :
      regular 4 (t+(n-i.val)) = regular 4 (t+i.val+k) := by
    unfold regular
    rw [show (t+(n-i.val))%4=(t+i.val+k)%4 by omega]
  by_cases p : (2*i.val)%4=0
  · left
    funext t
    change listen n (row n (regular 4) true 0) i.val t.val =
      listen n (row n (regular 4) false 0) i.val t.val
    rw [tap g a true _ _ hi,tap g a false _ _ hi]
    exact same 0 _ p
  right
  funext t
  change listen n (row n (regular 4) true 0) i.val t.val =
    listen n (row n (Nine.Sep.skip (regular 4) 2) false 0) i.val t.val
  rw [tap g a true _ _ hi,tap g c false _ _ hi]
  exact same 2 _ (by omega)

theorem frontier (g : 3≤n) (four : 4∣n) (s : List (Fin n)) (b h m : Nat) :
    can (channel n) s b h m ↔ enough (channel n) s b h ∧ 3*b+2+h≤m :=
  sharp _ (noSlack g s) (ringFork g four) b h m
end Panel


-- source: Lift.lean

namespace Panel
open Arrow Arrow.Higher ReadGame
open scoped Classical
variable {I W Y : Type} {k n N : Nat}

-- Enumerate an indexed block without passing an oracle to the reader.
def block : {j : Nat} → (Fin j → I) → List I
  | 0, _ => []
  | j+1, f => f 0 :: block (fun i : Fin j => f i.succ)

theorem size (f : Fin k → I) : (block f).length=k := by
  induction k with
  | zero => rfl
  | succ k h => rw [block,List.length_cons,h]

theorem member (f : Fin k → I) (u : I) :
    u ∈ block f ↔ ∃ i, f i=u := by
  induction k with
  | zero => simp [block];exact fun i => Fin.elim0 i
  | succ k h =>
    rw [block,List.mem_cons,h]
    constructor
    · rintro (rfl|⟨i,e⟩)
      · exact ⟨0,rfl⟩
      exact ⟨i.succ,e⟩
    rintro ⟨i,rfl⟩
    induction i using Fin.cases with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i,rfl⟩

theorem separate (f : Fin k → I) (unique : ∀ i j, f i=f j → i=j) :
    (block f).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k h =>
    rw [block,List.nodup_cons,member]
    constructor
    · rintro ⟨i,e⟩
      exact Fin.succ_ne_zero i (unique _ _ e)
    exact h _ (fun i j e => Fin.succ_inj.mp (unique _ _ e))

theorem cap [DecidableEq Y] (C : System W I Y) (f : Fin k → I) (r : Fin k) (x y : W)
    (same : ∀ i, i≠r → C.read (f i) x=C.read (f i) y) : dist C x y (block f)≤1 := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k h =>
    rw [block,dist]
    induction r using Fin.cases with
    | zero =>
      have v : dist C x y (block (fun i : Fin k => f i.succ))=0 := by
        apply (aligned ..).mpr
        intro z hz
        obtain ⟨i,rfl⟩ := (member ..).mp hz
        exact same i.succ i.succ_ne_zero
      rw [v];unfold miss;split <;> omega
    | succ r =>
      rw [miss,if_pos (same _ (Ne.symm r.succ_ne_zero)),Nat.zero_add]
      exact h _ r (fun i ne => same i.succ (fun z => ne (Fin.succ_inj.mp z)))

def cover (n N : Nat) :=
  n∣N ∧ ∀ p, 3≤p → p∣N → ∃ q, 3≤q ∧ q∣n ∧ q∣p

theorem double (four : 4∣n) (g : cover n N) : cover n (2*N) := by
  refine ⟨Nat.dvd_mul_left_of_dvd g.1 2,?_⟩
  rintro p hp ⟨t,e⟩
  by_cases a : t%2=0
  · have k : p∣N := by
      refine ⟨t/2,?_⟩
      rw [show t=2*(t/2) by omega] at e
      rw [Nat.mul_left_comm] at e
      omega
    exact g.2 _ hp k
  have eq : p*t=p*2*(t/2)+p := by
    rw [Nat.mul_assoc,Nat.mul_comm 2,← Nat.mul_succ]
    congr 1;omega
  rw [show p*2*(t/2)=p*(t/2)*2 by ac_rfl] at eq
  have h : p=2*(p/2) := by omega
  by_cases small : p<6
  · exact ⟨4,by decide,four,by rw [show p=4 by omega]; decide⟩
  have k : p/2∣N := by
    refine ⟨t,?_⟩
    rw [h,Nat.mul_assoc] at e;omega
  obtain ⟨q,lo,d,j⟩ := g.2 _ (by omega) k
  exact ⟨q,lo,d,Nat.dvd_trans j ⟨2,by omega⟩⟩

theorem wide (four : 4∣n) (d : Nat) : ∃ N, cover n N ∧ d*n≤N := by
  induction d with
  | zero => exact ⟨n,⟨Nat.dvd_refl _,fun p e h => ⟨p,e,h,Nat.dvd_refl _⟩⟩,by simp⟩
  | succ d h =>
    by_cases z : d=0
    · exact ⟨n,⟨Nat.dvd_refl _,fun p e a => ⟨p,e,a,Nat.dvd_refl _⟩⟩,by simp [z]⟩
    obtain ⟨m,r,a⟩ := h
    have := Nat.le_mul_of_pos_left n (by omega : 0<d)
    exact ⟨2*m,double four r,by rw [Nat.succ_mul];omega⟩

theorem fourWitness (k : Nat) : 4∣(witness k).n := by
  induction k with
  | zero => exact (by decide : 4∣12)
  | succ k h => exact Nat.dvd_mul_right_of_dvd h _
end Panel


-- source: Array.lean

namespace Panel
open Arrow Arrow.Trains Arrow.Higher ReadGame
open scoped Classical
variable {k N d : Nat} (L : Layout k)
def pin (r : Nat) (h : (r+1)*L.n≤N) (i : Fin k) : Fin N :=
  ⟨r*L.n+L.site i,by have := (L.inside i).2;rw [Nat.succ_mul] at h;omega⟩

def array : (r : Nat) → r*L.n≤N → List (Fin N)
  | 0,_ => []
  | r+1,h => block (pin L r h) ++ array r (by rw [Nat.succ_mul] at h;omega)

theorem contained (hd : d*L.n≤N) (i : Fin N) (m : i ∈ array L d hd) : i.val<d*L.n := by
  induction d with
  | zero => simp [array] at m
  | succ r a =>
    rw [array,List.mem_append] at m
    rw [Nat.succ_mul]
    rcases m with x|x
    · obtain ⟨j,rfl⟩ := (member ..).mp x
      exact Nat.add_lt_add_left (L.inside j).2 _
    have := a _ x
    omega

theorem geometry (hd : d*L.n≤N) :
    (array L d hd).length=d*k ∧ (array L d hd).Nodup := by
  induction d with
  | zero => simp [array]
  | succ r a =>
    have h : r*L.n≤N := by rw [Nat.succ_mul] at hd;omega
    obtain ⟨len,uniq⟩ := a h
    rw [array,List.length_append,size,len,Nat.succ_mul]
    refine ⟨by omega,List.pairwise_append.mpr ⟨separate _ ?_,uniq,?_⟩⟩
    · intro i j same
      have e := congrArg Fin.val same
      exact distinct L i j (Nat.add_left_cancel e)
    intro i u j v
    obtain ⟨x,rfl⟩ := (member ..).mp u
    intro same
    subst j
    have e := contained L h _ v
    unfold pin at e;simp at e;omega

theorem rowWorks (g : 3≤N) (ok : cover L.n N) (r : Nat) (h : (r+1)*L.n≤N)
    (x y : World N) (ne : (channel N).value x≠(channel N).value y) :
    0<dist (channel N) x y (block (pin L r h)) := by
  let S := fun i => ∃ j, r*L.n+L.site j=i
  have valid : ∀ i, S i → i<N := by
    rintro i ⟨j,rfl⟩;exact (pin L r h j).isLt
  apply Nat.pos_of_ne_zero
  intro zero
  have same := (aligned ..).mp zero
  have mem (j) : S (r*L.n+L.site j) := ⟨j,rfl⟩
  have e : view N S x.2.val x.1=view N S y.2.val y.1 := by
    funext j
    rcases j with ⟨i,⟨a,rfl⟩⟩
    exact same (pin L r h a) ((member ..).mpr ⟨a,rfl⟩)
  have bad : aliases N S := by
    change x.1≠y.1 at ne
    cases dx : x.1 <;> cases dy : y.1
    · exact False.elim (ne (dx.trans dy.symm))
    · rw [dx,dy] at e
      exact sound g valid y.2.property x.2.property e.symm
    · rw [dx,dy] at e
      exact sound g valid x.2.property y.2.property e
    exact False.elim (ne (dx.trans dy.symm))
  obtain ⟨p,hp,pN,split⟩ := bad
  obtain ⟨q,l,a,b⟩ := ok.2 p hp pN
  have u : q∣2 := by
    apply L.span q 2 (Nat.dvd_mul_left_of_dvd a 2)
    intro i j
    have v := Nat.dvd_trans b (split _ _ (mem i) (mem j))
    rw [Nat.add_sub_add_left] at v
    exact v
  have := Nat.le_of_dvd (by decide : 0<2) u
  omega

theorem separation (g : 3≤N) (ok : cover L.n N) (hd : d*L.n≤N)
    (x y : World N) (ne : (channel N).value x≠(channel N).value y) :
    d≤dist (channel N) x y (array L d hd) := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have a := rowWorks L g ok r hd x y ne
    have b := ih (by rw [Nat.succ_mul] at hd;omega)
    rw [array,across]
    omega
end Panel


-- source: Critical.lean

namespace Panel
open Arrow Arrow.Trains Arrow.Higher ReadGame
open scoped Classical
variable {k N d : Nat} (L : Layout k)

theorem columnLaw (g : 3≤N) (ok : cover L.n N) (j : Fin k) :
    ∃ x y : World N, (channel N).value x≠(channel N).value y ∧
    ∀ r (h : (r+1)*L.n≤N) i,
     ((channel N).read (pin L r h i) x = (channel N).read (pin L r h i) y ↔ i≠j) := by
  obtain ⟨p,a,b,w⟩ := L.missing j
  have v := legalRegular a (Nat.dvd_trans b ok.1)
  let x : World N := ⟨true,_,v⟩
  let y : World N := ⟨false,_,v⟩
  have ne : (channel N).value x≠(channel N).value y := by exact (by decide : true≠false)
  refine ⟨x,y,ne,?_⟩
  intro r h
  have localEq (i : Fin k) (u : i≠j) :
      (channel N).read (pin L r h i) x = (channel N).read (pin L r h i) y := by
    let z := pin L r h i
    have hi := z.isLt
    have q : p∣2*z.val := by
      change p∣2*(r*L.n+L.site i)
      rw [Nat.mul_add]
      exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd b r) 2) (w i u)
    have per := scale (regularPeriod p) q
    funext t
    change listen N (row N (regular p) true 0) z.val t.val =
      listen N (row N (regular p) false 0) z.val t.val
    rw [tap g v true _ _ hi,tap g v false _ _ hi]
    have e := per (t.val+(N-z.val))
    rw [show t.val+(N-z.val)+2*z.val=t.val+z.val+N by omega,v.cyc] at e
    exact e.symm
  intro i
  refine ⟨?_,localEq i⟩
  rintro eq rfl
  have m := rowWorks L g ok r h x y ne
  have z : dist (channel N) x y (block (pin L r h))=0 := by
    apply (aligned ..).mpr
    intro u hu
    obtain ⟨a,rfl⟩ := (member ..).mp hu
    by_cases e : a=i
    · subst a;exact eq
    exact localEq a e
  omega

theorem identify (hd : d*L.n≤N) (i : Fin N) (v : i ∈ array L d hd) :
    ∃ r, ∃ (h : (r+1)*L.n≤N), ∃ j, pin L r h j=i := by
  induction d with
  | zero => simp [array] at v
  | succ r ih =>
    rw [array,List.mem_append] at v
    rcases v with w|w
    · exact ⟨r,hd,(member ..).mp w⟩
    exact ih _ w

theorem tightColumn (hd : d*L.n≤N) (x y : World N) (j : Fin k)
    (u : ∀ r (h : (r+1)*L.n≤N) i, i≠j →
       (channel N).read (pin L r h i) x=(channel N).read (pin L r h i) y) :
    dist (channel N) x y (array L d hd)≤d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [array,across]
    have e := cap (channel N) (pin L r hd) j x y (u r hd)
    have a := ih (by rw [Nat.succ_mul] at hd;omega)
    omega

def critical (s : List (Fin N)) (b h : Nat) :=
  ∀ i t, s.Perm (i::t) → ∀ m, ¬can (channel N) t b h m

theorem indispensable (g : 3≤N) (ok : cover L.n N) (b h : Nat)
    (hd : (2*b+h+1)*L.n≤N) : critical (array L (2*b+h+1) hd) b h := by
  intro i t perm m possible
  have mem := perm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨r,u,j,rfl⟩ := identify L hd i mem
  obtain ⟨x,y,ne,pair⟩ := columnLaw L g ok j
  have top := tightColumn L hd x y j (fun a z k => (pair a z k).mpr)
  have bot := necessity _ possible x y ne
  have diff : (channel N).read (pin L r u j) x≠(channel N).read (pin L r u j) y :=
    fun e => ((pair _ _ _).mp e) rfl
  rw [permutation _ x y perm,dist,miss,if_neg diff] at top
  omega

theorem design (k b h : Nat) :
    ∃ (n : Nat) (s : List (Fin n)), 3≤n ∧ 4∣n ∧ s.Nodup ∧
    s.length=(2*b+h+1)*(k+2) ∧ critical s b h ∧
    ∀ m, (can (channel n) s b h m ↔ 3*b+2+h≤m) := by
  let L := witness k
  let d := 2*b+h+1
  obtain ⟨n,c,w⟩ := wide (fourWitness k) d
  have base := L.cells
  have q := Nat.le_mul_of_pos_left L.n (by unfold d;omega : 0<d)
  change d*L.n≤n at w
  have g : 3≤n := by omega
  have four := Nat.dvd_trans (fourWitness k) c.1
  let s := array L d w
  obtain ⟨len,nd⟩ := geometry L w
  refine ⟨n,s,g,four,nd,len,indispensable L g c b h w,?_⟩
  intro m
  rw [frontier g four]
  exact ⟨And.right,fun ok => ⟨fun x y ne => separation L g c w x y ne,ok⟩⟩
end Panel


-- source: Economy.lean

namespace Panel
open Arrow Arrow.Trains Arrow.Higher ReadGame
open scoped Classical
variable {I W Y : Type} [DecidableEq Y]
variable {n b h m : Nat}

theorem forkSize (C : System W I Y) (f : fork C) (s : List I) (ok : enough C s b h) :
    2*(2*b+h+1)≤s.length := by
  obtain ⟨x,y,z,a,d,g⟩ := f
  have bound (u : List I) : dist C x y u + dist C x z u ≤ u.length := by
    induction u with
    | nil => simp [dist]
    | cons i t ih =>
      rw [dist,dist,List.length_cons]
      unfold miss
      rcases g i with e|e <;> simp only [e, ↓reduceIte] <;> split <;> omega
  have := bound s
  have := ok x y a
  have := ok x z d
  omega

-- A block needs no special base geometry if its displacement is 1.
def line : (d : Nat) → 2*d≤n → List (Fin n)
  | 0,_ => []
  | j+1,w => ⟨2*j,by omega⟩ :: ⟨2*j+1,by omega⟩ :: line j (by omega)

theorem insideLine {d : Nat} (w : 2*d≤n) (i : Fin n) (a : i ∈ line d w) : i.val<2*d := by
  induction d with
  | zero => simp [line] at a
  | succ j ih =>
    rw [line,List.mem_cons,List.mem_cons] at a
    rcases a with rfl|rfl|e
    · simp <;> omega
    · simp <;> omega
    have := ih _ e
    omega

theorem plain {d : Nat} (w : 2*d≤n) :
    (line d w).Nodup ∧ (line d w).length=2*d := by
  induction d with
  | zero => simp [line]
  | succ j ih =>
    have r : 2*j≤n := by omega
    obtain ⟨nd,l⟩ := ih r
    rw [line,List.nodup_cons,List.nodup_cons,List.mem_cons,List.length_cons,List.length_cons,l]
    refine ⟨⟨?_,?_,nd⟩,by omega⟩
    · rintro (u|u)
      · have e := congrArg Fin.val u
        simp only at e;omega
      have := insideLine r _ u
      simp only at this;omega
    intro e
    have := insideLine r _ e
    simp only at this;omega

theorem nearPair (g : 3≤n) (x y : World n) (ne : (channel n).value x≠(channel n).value y)
    (i j : Fin n) (a : j.val=i.val+1) :
    (channel n).read i x≠(channel n).read i y ∨
    (channel n).read j x≠(channel n).read j y := by
  let S := fun t => t=i.val ∨ t=j.val
  have valid : ∀ t, S t → t<n := by
    rintro _ (rfl|rfl) <;> exact Fin.isLt _
  have good : solves n S := by
    apply (coalitionIff g valid ⟨_,Or.inl rfl⟩).mpr
    rintro ⟨p,h,_,q⟩
    have d := q i.val j.val (.inl rfl) (.inr rfl)
    rw [a,Nat.add_sub_cancel_left,Nat.mul_one] at d
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  by_cases l : (channel n).read i x=(channel n).read i y
  · right
    intro r
    have e : view n S x.2.val x.1=view n S y.2.val y.1 := by
      funext j'
      rcases j' with ⟨a',rfl|rfl⟩
      · exact l
      exact r
    obtain ⟨f,k⟩ := good
    exact ne ((k _ _ x.2.property).symm.trans ((congrArg f e).trans (k _ _ y.2.property)))
  exact .inl l

theorem lineGap (g : 3≤n) {d : Nat} (w : 2*d≤n)
    (x y : World n) (ne : (channel n).value x≠(channel n).value y) :
    d≤dist (channel n) x y (line d w) := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have e := nearPair g x y ne ⟨2*j,by omega⟩ ⟨2*j+1,by omega⟩ rfl
    have := ih (by omega)
    rw [line,dist,dist]
    rcases e with f|f <;> rw [miss,miss] <;> simp only [if_neg f] <;> omega

theorem finCap (s : List (Fin n)) (nd : s.Nodup) : s.length≤n := by
  have fit (a t : List (Fin n)) (h : a.Nodup) (p : ∀ i ∈ a, i ∈ t) : a.length≤t.length := by
    induction a generalizing t with
    | nil => exact Nat.zero_le _
    | cons i a ih =>
      rw [List.nodup_cons] at h
      have e := p i (by simp)
      have l := ih (t.erase i) h.2 (by
        intro j b
        have ne : j≠i := by rintro rfl;exact h.1 b
        exact (List.mem_erase_of_ne ne).mpr (p j (by simp [b])))
      rw [List.length_erase_of_mem e] at l
      have := List.length_pos_of_mem e
      rw [List.length_cons];omega
  have u := fit s (block (fun i : Fin n => i)) nd
    (fun i _ => (member ..).mpr ⟨i,rfl⟩)
  rwa [size] at u

-- Joint budget frontier for freely placed distinct sensors.
theorem economic (g : 3≤n) (four : 4∣n) (b h m installed : Nat) :
    (∃ s : List (Fin n), s.Nodup ∧ s.length≤installed ∧ can (channel n) s b h m) ↔
      2*(2*b+h+1)≤min installed n ∧ 3*b+2+h≤m := by
  constructor
  · rintro ⟨s,u,l,w⟩
    obtain ⟨d,r⟩ := (frontier g four s b h m).mp w
    have e := forkSize _ (ringFork g four) _ d
    have j := finCap s u
    exact ⟨by omega,r⟩
  rintro ⟨a,c⟩
  have l : 2*(2*b+h+1)≤n := by omega
  obtain ⟨u,y⟩ := plain l
  exact ⟨_,u,by omega,(frontier g four _ b h m).mpr ⟨fun x z k => lineGap g l x z k,c⟩⟩
end Panel


-- source: Static.lean

namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]
variable (C : System W I Y)
variable {s : List I} {b h : Nat} {l : W → Nat}

-- Always reads exactly the listed coordinates in the given order.
def allReads (b : Nat) : List I → (W → Nat) → Nat → Prop
  | [],l,_ => close C b l
  | i::t,l,h => (∀ r, allReads b t (bump C l i r) h) ∧
      (0<h → allReads b t l (h-1))

def fixed (s : List I) (b h : Nat) := allReads C b s (fun _ => 0) h

theorem forget (v : allReads C b s l h) : win C b s.length s l h := by
  induction s generalizing l h with
  | nil => exact v
  | cons i t ih =>
    rw [List.length_cons,win]
    rw [allReads] at v
    exact Or.inr ⟨i,t,.refl _,fun r => ih (v.1 r),fun k => ih (v.2 k)⟩

theorem readAll (gap : ∀ x y, C.value x≠C.value y → 2*b+h<l x+l y+dist C x y s) :
    allReads C b s l h := by
  induction s generalizing l h with
  | nil =>
    intro x y u v
    apply Classical.byContradiction
    intro e
    have p := gap x y e
    rw [dist] at p;omega
  | cons i t ih =>
    rw [allReads]
    constructor
    · intro r
      apply ih
      intro x y ne
      have p := gap x y ne
      rw [dist] at p
      have := triangle (C.read i x) (C.read i y) r
      unfold bump
      omega
    intro k
    apply ih
    intro x y ne
    have p := gap x y ne
    rw [dist] at p
    unfold miss at p
    split at p <;> omega

theorem fixedIff (s : List I) (b h : Nat) : fixed C s b h ↔ enough C s b h :=
  ⟨fun v => necessity C (m:=s.length) (forget C v),fun v => readAll C (by simpa using v)⟩

theorem availability (s : List I) (b h : Nat) :
    (∃ m, can C s b h m) ↔ fixed C s b h := by
  constructor
  · rintro ⟨_,w⟩
    exact (fixedIff ..).mpr (necessity C w)
  intro v
  exact ⟨s.length,forget C v⟩

theorem restricted (w : enough C s b h) {i : I} (z : ∀ x y, C.value x≠C.value y →
    C.read i x=C.read i y) : enough C (i::s) b h := by
  intro x y a
  rw [dist,miss,if_pos (z x y a),Nat.zero_add]
  exact w x y a
end ReadGame


-- source: Residue.lean

namespace Panel
open Arrow Arrow.Trains ReadGame
open scoped Classical
variable {n : Nat} {I : Type}

def weight (f : I → Nat) : List I → Nat
  | [] => 0
  | i::s => f i + weight f s

theorem weightPerm (f : I → Nat) {s t : List I} (p : s.Perm t) : weight f s=weight f t := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [weight,h]
  | swap => simp only [weight];omega
  | trans _ _ h k => exact h.trans k

def basis (n : Nat) (B : List Nat) :=
  (∀ q ∈ B, 3≤q ∧ q∣n) ∧ ∀ p, 3≤p → p∣n → ∃ q ∈ B, q∣p
def outside (q r : Nat) (i : Fin n) := miss (2*i.val%q) r
def multi (s : List (Fin n)) (B : List Nat) (d : Nat) :=
  ∀ q ∈ B, ∀ r, d≤weight (outside q r) s

theorem modDiff (i j q : Nat) (same : 2*i%q=2*j%q) : q∣2*(j-i) := by
  have e : 2*(j-i)=q*(2*j/q)-q*(2*i/q) := by
    have a := Nat.mod_add_div (2*j) q
    have b := Nat.mod_add_div (2*i) q
    omega
  rw [e]
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

theorem diffMod (i j q : Nat) (a : q∣2*(j-i)) (b : q∣2*(i-j)) : 2*i%q=2*j%q := by
  have h (i j : Nat) (k : i≤j) (d : q∣2*(j-i)) : 2*i%q=2*j%q := by
    obtain ⟨z,u⟩ := d
    rw [show 2*j=2*i+q*z by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total i j with l|l
  · exact h i j l a
  exact (h j i l b).symm

theorem pressure (g : 3≤n) (q r : Nat) (a : 3≤q) (b : q∣n) :
    ∃ x y : World n, (channel n).value x≠(channel n).value y ∧
      ∀ s, dist (channel n) x y s ≤ weight (outside q r) s := by
  let S : Mask := fun i => i<n ∧ 2*i%q=r
  have bad : aliases n S :=
    ⟨q,a,b,fun i j h k => modDiff i j q (h.2.trans k.2.symm)⟩
  obtain ⟨x,y,v,u,e⟩ := hidden g (fun i p => p.1) bad
  let f : World n := ⟨true,_,v⟩
  let w : World n := ⟨false,_,u⟩
  refine ⟨f,w,(by decide : true≠false),?_⟩
  intro s
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    rw [dist,weight]
    apply Nat.add_le_add _ ih
    by_cases z : 2*i.val%q=r
    · have t : (channel n).read i f=(channel n).read i w :=
        funext fun m => e i.val ⟨i.isLt,z⟩ m.val
      simp [t,miss]
    simp [outside,miss,z]; split <;> omega

theorem matchClass {B : List Nat} (g : 3≤n) (c : basis n B) (x y : World n)
    (ne : (channel n).value x≠(channel n).value y) :
    ∃ q ∈ B, ∃ r, ∀ i : Fin n,
      (channel n).read i x=(channel n).read i y → 2*i.val%q=r := by
  let S : Mask := fun j => ∃ i : Fin n, i.val=j ∧ (channel n).read i x=(channel n).read i y
  have valid : ∀ i, S i → i<n := by rintro _ ⟨i,rfl,_⟩;exact i.isLt
  have e : view n S x.2.val x.1=view n S y.2.val y.1 := by
    funext j
    rcases j with ⟨_,⟨i,rfl,z⟩⟩
    exact z
  have bad : aliases n S := by
    change x.1≠y.1 at ne
    cases dx : x.1 <;> cases dy : y.1
    · exact False.elim (ne (dx.trans dy.symm))
    · rw [dx,dy] at e;exact sound g valid y.2.property x.2.property e.symm
    · rw [dx,dy] at e;exact sound g valid x.2.property y.2.property e
    exact False.elim (ne (dx.trans dy.symm))
  obtain ⟨p,hp,pn,same⟩ := bad
  obtain ⟨q,m,v⟩ := c.2 p hp pn
  refine ⟨q,m,?_⟩
  by_cases any : ∃ j, S j
  · obtain ⟨j,k⟩ := any
    refine ⟨2*j%q,?_⟩
    intro i f
    have a : S i.val := ⟨i,rfl,f⟩
    exact diffMod _ _ q (Nat.dvd_trans v (same _ _ a k)) (Nat.dvd_trans v (same _ _ k a))
  exact ⟨0,fun i f => False.elim (any ⟨_,i,rfl,f⟩)⟩

theorem residueIff {B : List Nat} (g : 3≤n) (c : basis n B)
    (s : List (Fin n)) (b h : Nat) :
    enough (channel n) s b h ↔ multi s B (2*b+h+1) := by
  constructor
  · intro d q u r
    obtain ⟨x,y,ne,p⟩ := pressure g q r (c.1 q u).1 (c.1 q u).2
    exact Nat.le_trans (d x y ne) (p s)
  intro d x y ne
  obtain ⟨q,u,r,v⟩ := matchClass g c x y ne
  apply Nat.le_trans (d q u r)
  clear d
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    rw [weight,dist]
    apply Nat.add_le_add _ ih
    by_cases e : (channel n).read i x=(channel n).read i y
    · simp [outside,miss,v i e]
    simp [outside,miss,e];split <;> omega
end Panel


-- source: Ceiling.lean

namespace Panel
open ReadGame
open scoped Classical
variable {n b h : Nat} {s : List (Fin n)} {B : List Nat}

theorem uniqueHeavy {q r z d : Nat} (large : 2*d<s.length)
    (a : weight (outside q r) s=d) (c : weight (outside q z) s=d) : r=z := by
  apply Classical.byContradiction
  intro ne
  suffices ∀ t : List (Fin n), t.length ≤ weight (outside q r) t + weight (outside q z) t by
    have := this s;omega
  intro t
  induction t with
  | nil => simp
  | cons i t ih =>
    rw [List.length_cons,weight,weight]
    have e : 1 ≤ outside q r i + outside q z i := by
      unfold outside miss
      split <;> split <;> omega
    omega

def total (f : Nat → Fin n → Nat) (B : List Nat) (i : Fin n) := weight (fun q => f q i) B

theorem bound (f : Nat → Fin n → Nat) (d : Nat) (B : List Nat)
    (lim : ∀ q ∈ B, weight (f q) s≤d) : weight (total f B) s≤B.length*d := by
  induction B with
  | nil =>
    simp
    induction s with
    | nil => rfl
    | cons i s h => simpa [weight,total] using h (by simp)
  | cons q t ih =>
    have e (l : List (Fin n)) :
        weight (total f (q::t)) l=weight (f q) l + weight (total f t) l := by
      induction l with
      | nil => rfl
      | cons i l h =>
        rw [weight,weight,weight,h]
        have k : total f (q::t) i=f q i+total f t i := rfl
        omega
    have a := lim q (by simp)
    have b := ih (fun j h => lim j (by simp [h]))
    rw [e,List.length_cons,Nat.succ_mul]
    omega

theorem assigned (f : Nat → Fin n → Nat)
    (all : ∀ i ∈ s, ∃ q ∈ B, f q i=1) : s.length≤weight (total f B) s := by
  have incl (i : Fin n) (u : i ∈ s) : 0<total f B i := by
    obtain ⟨q,k,v⟩ := all i u
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp k
    unfold total
    rw [weightPerm _ List.perm_middle,weight,v];omega
  clear all
  induction s with
  | nil => exact Nat.zero_le _
  | cons i s h =>
    have a := incl i (by simp)
    have b := h (fun j m => incl j (by simp [m]))
    rw [weight,List.length_cons];omega

-- Every essential site lies outside a tight heavy class. Each basis
-- modulus can contribute at most d sites once panel size exceeds 2*d.
theorem ceiling (g : 3≤n) (c : basis n B)
    (good : fixed (channel n) s b h) (core : critical s b h) :
    s.length≤max 2 B.length*(2*b+h+1) := by
  classical
  let d := 2*b+h+1
  by_cases small : s.length≤2*d
  · exact Nat.le_trans small (Nat.mul_le_mul_right d (Nat.le_max_left ..))
  have large : 2*d<s.length := by omega
  have m := (residueIff g c s b h).mp ((fixedIff ..).mp good)
  let tightAt (q r) := weight (outside q r) s=d
  let f (q : Nat) : Fin n → Nat :=
    if v : ∃ r, tightAt q r then outside q (Classical.choose v) else fun _ => 0
  have cap (q) (_a : q ∈ B) : weight (f q) s≤d := by
    unfold f
    split
    · rename_i e
      exact Nat.le_of_eq (Classical.choose_spec e)
    have zero (l : List (Fin n)) : weight (fun _ => 0) l=0 := by
      induction l <;> simp_all only [weight,Nat.zero_add]
    rw [zero];exact Nat.zero_le _
  have find (i : Fin n) (u : i ∈ s) : ∃ q ∈ B, f q i=1 := by
    obtain ⟨a,z,e⟩ := List.mem_iff_append.mp u
    have p : s.Perm (i::(a++z)) := e.symm ▸ List.perm_middle
    have v : ∃ q ∈ B, ∃ r, weight (outside q r) (a++z)<d := by
      apply Classical.byContradiction
      intro no
      have w : multi (a++z) B d :=
        fun q r t => Nat.le_of_not_gt fun k => no ⟨q,r,t,k⟩
      have fixed' := (fixedIff ..).mpr ((residueIff g c (a++z) b h).mpr w)
      obtain ⟨count,j⟩ := (availability ..).mpr fixed'
      exact core i _ p count j
    obtain ⟨q,l,r,y⟩ := v
    have t : d≤weight (outside q r) s := m q l r
    have le : outside q r i≤1 := by unfold outside miss;split <;> omega
    have eq := weightPerm (outside q r) p
    rw [weight] at eq
    have b' : tightAt q r := by unfold tightAt;omega
    have existsR : ∃ r, tightAt q r := ⟨r,b'⟩
    have id := uniqueHeavy large (Classical.choose_spec existsR : weight (outside q _) s=d)
        (show weight (outside q r) s=d from b')
    refine ⟨q,l,?_⟩
    unfold f
    rw [dif_pos existsR,id];omega
  exact Nat.le_trans (assigned f find)
    (Nat.le_trans (bound f d B cap) (Nat.mul_le_mul_right d (Nat.le_max_right ..)))
end Panel


-- source: DesignLaw.lean

namespace Panel
open Arrow Arrow.Higher ReadGame
open scoped Classical
variable {n : Nat} {B : List Nat}

theorem joint (g : 3≤n) (four : 4∣n) (base : basis n B)
    (s : List (Fin n)) (b h m : Nat) :
    can (channel n) s b h m ↔
    multi s B (2*b+h+1) ∧ 3*b+h+2≤m := by
  rw [frontier g four,residueIff g base]
  simp only [show 3*b+2+h=3*b+h+2 by omega]

theorem fixedGap (k b h : Nat) :
    ∃ (n : Nat) (s : List (Fin n)), 3≤n ∧ 4∣n ∧ s.Nodup ∧
    s.length=(2*b+h+1)*(k+2) ∧ fixed (channel n) s b h ∧
    (∀ i t, s.Perm (i::t) → ¬fixed (channel n) t b h) ∧
    ∀ m, (can (channel n) s b h m ↔ 3*b+h+2≤m) := by
  obtain ⟨n,s,g,f,u,l,a,w⟩ := design k b h
  refine ⟨n,s,g,f,u,l,(availability ..).mp ⟨_,(w _).mpr (Nat.le_refl _)⟩,?_,?_⟩
  · intro i t p z
    obtain ⟨m,v⟩ := (availability ..).mpr z
    exact a i t p m v
  intro m
  rw [w]
  omega

theorem liftBasis {N : Nat} (g : basis n B) (c : cover n N) : basis N B := by
  constructor
  · intro q h
    exact ⟨(g.1 _ h).1,Nat.dvd_trans (g.1 _ h).2 c.1⟩
  intro p lo h
  obtain ⟨r,l,d,t⟩ := c.2 _ lo h
  obtain ⟨q,m,v⟩ := g.2 _ l d
  exact ⟨q,m,Nat.dvd_trans v t⟩

theorem smallBasis : basis 60 [3,4,5] := by
  constructor
  · intro q h
    simp at h;rcases h with rfl|rfl|rfl <;> decide
  intro p l d
  have e : ∀ a : Fin 61, 3≤a.val → a.val∣60 →
      3∣a.val ∨ 4∣a.val ∨ 5∣a.val := by decide +kernel
  have u := Nat.le_of_dvd (by decide : 0<60) d
  rcases e ⟨p,by omega⟩ l d with v|v|v
  · exact ⟨3,by simp,v⟩
  · exact ⟨4,by simp,v⟩
  exact ⟨5,by simp,v⟩

theorem medium : cover 60 240 :=
  double (by decide : 4∣60) (double (by decide : 4∣60)
    ⟨Nat.dvd_refl _,fun p h v => ⟨p,h,v,Nat.dvd_refl _⟩⟩)

def sample := array (N:=240) triad 4 (by decide)
theorem example240 :
    sample.Nodup ∧ sample.length=12 ∧ fixed (channel 240) sample 1 1 ∧
    critical sample 1 1 ∧ (∀ m, can (channel 240) sample 1 1 m ↔ 6≤m) ∧
    (∀ t : List (Fin 240), fixed (channel 240) t 1 1 → critical t 1 1 → t.length≤12) ∧
    (∀ budget, (∃ s : List (Fin 240), s.Nodup ∧ s.length≤budget ∧
      can (channel 240) s 1 1 6) ↔ 8≤budget) := by
  have g : 3≤240 := by decide
  have f : 4∣240 := by decide
  have w : 4*triad.n≤240 := by decide
  have v : enough (channel 240) sample 1 1 :=
    fun x y ne => separation triad g medium w x y ne
  refine ⟨(geometry triad w).2,(geometry triad w).1,(fixedIff ..).mpr v,
    indispensable triad g medium 1 1 w,?_,?_,?_⟩
  · intro m
    rw [frontier g f]
    exact ⟨And.right,fun z => ⟨v,z⟩⟩
  · intro t ok z
    exact ceiling g (liftBasis smallBasis medium) ok z
  intro budget
  rw [economic g f]
  omega
end Panel


-- source: Limits.lean

namespace Limits
open ReadGame

-- No within-answer condition: a true background and one indistinguishable
-- alternative per unread address. The unrestricted lower bound grows with k.
def needles (k : Nat) : System (Option (Fin k)) (Fin k) Bool where
  value x := x.isNone
  read i x := decide (some i=x)

variable {k b h m : Nat}
theorem everyBit {s : List (Fin k)} {l : Option (Fin k) → Nat}
    (w : win (needles k) 0 m s l 0) (bg : l none=0) (r : List (Fin k))
    (uniq : r.Nodup) (live : ∀ i ∈ r, l (some i)=0) : r.length≤m := by
  have closed {a : Option (Fin k) → Nat} (z : close (needles k) 0 a) (e : a none=0)
      (t : List (Fin k)) (u : ∀ i ∈ t, a (some i)=0) : t=[] := by
    cases t with
    | nil => rfl
    | cons i t =>
      have v : true=false := z none (some i) (Nat.le_of_eq e) (Nat.le_of_eq (u i (by simp)))
      contradiction
  induction m generalizing r s l with
  | zero =>
    rw [closed w bg r live];exact Nat.le_refl _
  | succ m ih =>
    rw [win] at w
    rcases w with done'|⟨i,u,_,step,_⟩
    · rw [closed done' bg r live];simp
    have stay (j) (ne : j≠i) (a : j ∈ r) :
        bump (needles k) l i false (some j)=0 := by
      simp [bump,miss,needles,live j a,Ne.symm ne]
    have off : bump (needles k) l i false none=0 := by simp [bump,miss,needles,bg]
    by_cases h : i ∈ r
    · obtain ⟨a,c,e⟩ := List.mem_iff_append.mp h
      have p : r.Perm (i::(a++c)) := e.symm ▸ List.perm_middle
      have v := List.nodup_cons.mp (p.nodup_iff.mp uniq)
      have bound := ih (step false) off (a++c) v.2 (by
        intro j t
        exact stay j (by rintro rfl;exact v.1 t) (p.mem_iff.mpr (by simp [t])))
      rw [p.length_eq,List.length_cons];omega
    have bound := ih (step false) off r uniq (fun j t => stay j (by rintro rfl;contradiction) t)
    omega

theorem noConstant (k : Nat) :
    ∃ s, fixed (needles k) s 0 0 ∧ ∀ m, can (needles k) s 0 0 m → k≤m := by
  let s := Panel.block (fun i : Fin k => i)
  have u : s.Nodup := Panel.separate _ (fun _ _ e => e)
  have mem (i) : i ∈ s := (Panel.member ..).mpr ⟨i,rfl⟩
  refine ⟨s,(fixedIff ..).mpr ?_,?_⟩
  · intro x y d
    apply Nat.pos_of_ne_zero
    intro e
    have z := (aligned ..).mp e
    cases x with
    | none =>
      cases y with
      | none => contradiction
      | some j => simpa [needles] using z j (mem j)
    | some j =>
      cases y with
      | none => simpa [needles] using z j (mem j)
      | some a => exact d rfl
  intro m w
  have e := everyBit w rfl s u (fun _ _ => rfl)
  rwa [Panel.size] at e

-- Without a fork, every query may reveal the answer directly.
def clear : System Bool Nat Bool where
  value x := x
  read _ x := x

theorem plainIff (s : List Nat) (b h m : Nat) :
    can clear s b h m ↔ 2*b+h<min m s.length := by
  have exactDist (x y) (u : List Nat) (ne : clear.value x≠clear.value y) :
      dist clear x y u=u.length := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      have v : clear.read i x≠clear.read i y := ne
      rw [dist,miss,if_neg v,ih,List.length_cons];omega
  constructor
  · intro w
    have e : clear.value false≠clear.value true := by exact Bool.false_ne_true
    have j := noConfusion clear w false true e (Nat.zero_le _) (Nat.zero_le _)
    rw [exactDist _ _ _ e] at j
    simp at j;omega
  intro d
  suffices ∀ t (u : List Nat) (l : Bool → Nat) holes,
      t≤u.length → ∀ v, t≤v → 2*b+holes<l false+l true+t → win clear b v u l holes by
    exact this (min m s.length) s _ h (by omega) m (by omega) (by simpa)
  intro t
  induction t with
  | zero =>
    intro u l k _ v _ r
    have c : close clear b l := by
      intro x y a e
      cases x <;> cases y <;> first | rfl | omega
    cases v with
    | zero => exact c
    | succ _ => exact Or.inl c
  | succ t ih =>
    rintro (_|⟨i,u⟩) l k e (_|v) a r
    all_goals try simp at a e
    all_goals try omega
    rw [win]
    refine Or.inr ⟨i,u,.refl _,?_,?_⟩
    · intro z
      apply ih _ _ _ e _ a
      cases z <;> simp [bump,clear,miss] <;> omega
    exact fun j => ih _ _ _ e _ a (by omega)
end Limits


-- source: NoCopies.lean

namespace Panel
open Arrow Arrow.Trains ReadGame
open scoped Classical
variable {n : Nat}

def noCopies (s : List (Fin n)) :=
  ∀ i ∈ s, ∀ j ∈ s, i≠j →
   ∃ x y : World n, x.1≠y.1 ∧
    (channel n).read i x=(channel n).read i y ∧
    (channel n).read j x≠(channel n).read j y

-- For any two sites in the first half, an opposite-direction pair
-- agrees at the former and disagrees at the latter.
theorem privatePair (g : 3≤n) (i j : Fin n) (hi : 2*i.val<n) (hj : 2*j.val<n) (ne : i≠j) :
    ∃ x y : World n, x.1≠y.1 ∧ (channel n).read i x=(channel n).read i y ∧
      (channel n).read j x≠(channel n).read j y := by
  have a := legalRegular g (Nat.dvd_refl n)
  have b := shifted (by omega : 0<n) a (2*(n-i.val))
  let x : World n := ⟨true,_,a⟩
  let y : World n := ⟨false,_,b⟩
  refine ⟨x,y,(by decide : true≠false),?_,?_⟩
  · funext t
    change listen n (row n (regular n) true 0) i.val t.val =
        listen n (row n (Nine.Sep.skip (regular n) (2*(n-i.val))) false 0) i.val t.val
    rw [tap g a true _ _ i.isLt,tap g b false _ _ i.isLt]
    change regular n (t.val+(n-i.val))=regular n (t.val+i.val+2*(n-i.val))
    rw [show t.val+i.val+2*(n-i.val)=t.val+(n-i.val)+n by omega,a.cyc]
  intro eq
  have h := projection g a b j.val j.isLt (fun t v => congrFun eq ⟨t,v⟩)
  have u := h 0
  change regular n 0=regular n (0+2*j.val+2*(n-i.val)) at u
  have p : n∣2*j.val+2*(n-i.val) := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [regular] using u.symm
  have q : n∣2*i.val+2*(n-i.val) := by
    rw [show 2*i.val+2*(n-i.val)=2*n by omega]
    exact Nat.dvd_mul_left ..
  have l := diffMod _ _ n (show n ∣ 2*(j.val-i.val) by
    have l := Nat.dvd_sub p q
    rwa [show 2*j.val+2*(n-i.val)-(2*i.val+2*(n-i.val))=2*(j.val-i.val) by omega] at l)
    (show n ∣ 2*(i.val-j.val) by
      have l := Nat.dvd_sub q p
      rwa [show 2*i.val+2*(n-i.val)-(2*j.val+2*(n-i.val))=2*(i.val-j.val) by omega] at l)
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at l
  exact ne (Fin.ext (by omega))

theorem minimumWithoutCopies (b h : Nat) :
    let d := 2*b+h+1
    ∃ s : List (Fin (4*d)), s.Nodup ∧ s.length=2*d ∧ noCopies s ∧
      (∀ m, can (channel (4*d)) s b h m ↔ 3*b+h+2≤m) ∧
      (∀ t : List (Fin (4*d)), fixed (channel (4*d)) t b h → 2*d≤t.length) := by
  intro d
  have g : 3≤4*d := by unfold d;omega
  have four : 4∣4*d := Nat.dvd_mul_right ..
  have w : 2*d≤4*d := by omega
  obtain ⟨u,k⟩ := plain w
  refine ⟨line d w,u,k,?_,?_,?_⟩
  · intro i a j r v
    have := insideLine w i a
    have := insideLine w j r
    exact privatePair g i j (by omega) (by omega) v
  · intro m
    have e : enough (channel (4*d)) (line d w) b h :=
      fun x y ne => lineGap g w x y ne
    rw [frontier g four]
    exact ⟨fun v => by have := v.2;omega,fun a => ⟨e,by omega⟩⟩
  exact fun t f => forkSize _ (ringFork g four) t ((fixedIff ..).mp f)
end Panel


-- source: NoRepeat.lean

namespace Panel.Small
open Arrow Arrow.Trains ReadGame
open scoped Classical
abbrev Seat := Fin 6
abbrev Phase := Fin 3
def site (i : Seat) : Fin 12 := ⟨i.val,by omega⟩
def arrive (i : Seat) (d : Bool) (a : Phase) :=
  (a.val+(if d then i.val else 12-i.val))%3
def pulse (d : Bool) (a : Phase) : World 12 :=
  ⟨d,_,shifted (by decide : 0<12)
    (legalRegular (by decide : 3≤3) (by decide : 3∣12)) (3-a.val)⟩

theorem signal (i : Seat) (d : Bool) (a : Phase) (t : Fin 12) :
    (channel 12).read (site i) (pulse d a) t = decide (t.val%3=arrive i d a) := by
  let w := pulse d a
  change listen 12 (row 12 w.2.val d 0) i.val t.val = _
  rw [tap (by decide : 3≤12) w.2.property d _ i.val (by omega)]
  change regular 3 (t.val+(if d then 12-i.val else i.val)+(3-a.val)) = _
  unfold regular arrive
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte,decide_eq_decide] <;> omega

def matchAt (i : Seat) (a : Phase) : Phase :=
  ⟨(a.val+2*i.val)%3,by omega⟩
theorem paired (i : Seat) (a : Phase) :
    (channel 12).read (site i) (pulse true a)=
    (channel 12).read (site i) (pulse false (matchAt i a)) := by
  funext t
  rw [signal,signal]
  have e : arrive i true a = arrive i false (matchAt i a) := by
    unfold arrive matchAt
    simp only [Bool.false_eq_true, ↓reduceIte];omega
  rw [e]

-- For any three distinct sites, their matching graphs on the six
-- period-three worlds connect all positive phases through shared negatives.
theorem bridge : ∀ i j k : Seat, i≠j → i≠k → j≠k →
    ∀ a b : Phase, a=b ∨
      matchAt i a=matchAt j b ∨ matchAt i a=matchAt k b ∨
      matchAt j a=matchAt i b ∨ matchAt j a=matchAt k b ∨
      matchAt k a=matchAt i b ∨ matchAt k a=matchAt j b := by
  decide +kernel

variable {A : Type}
def extract (u : World 12 → A) (i : Seat) :=
  ∃ g : Frame 12 → A, ∀ x, g ((channel 12).read (site i) x)=u x

theorem common {u : World 12 → A} {i : Seat} (h : extract u i) (a : Phase) :
    u (pulse true a)=u (pulse false (matchAt i a)) := by
  obtain ⟨g,k⟩ := h
  exact (k _).symm.trans ((congrArg g (paired i a)).trans (k _))

theorem constant {u : World 12 → A} (i j k : Seat) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (f : extract u i) (g : extract u j) (h : extract u k) (a b : Phase) :
    u (pulse true a)=u (pulse true b) := by
  have eq {v w : Seat} (hv : extract u v) (hw : extract u w) (e : matchAt v a=matchAt w b) :
      u (pulse true a)=u (pulse true b) := by
    rw [common hv a,common hw b,e]
  rcases bridge i j k ij ik jk a b with e|e|e|e|e|e|e
  · rw [e]
  · exact eq f g e
  · exact eq f h e
  · exact eq g f e
  · exact eq g h e
  · exact eq h f e
  exact eq h g e

-- Stronger than distinct partitions: not even a common first statistic
-- on three sites plus ONE further clean raw response suffices.
theorem blocked {u : World 12 → A} (i j k : Seat) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (f : extract u i) (g : extract u j) (h : extract u k)
    (pick : A → Seat) (decode : A → Frame 12 → Bool) :
    ¬∀ x : World 12, decode (u x) ((channel 12).read (site (pick (u x))) x)=x.1 := by
  intro good
  let x := pulse true 0
  let z := pick (u x)
  let a := matchAt z 0
  let y := pulse false a
  let b : Phase := ⟨(a.val+12-2*i.val)%3,by omega⟩
  have back : matchAt i b=a := by
    apply Fin.ext
    change ((a.val+12-2*i.val)%3+2*i.val)%3=a.val
    omega
  have same : u x=u y := by
    have e := (constant i j k ij ik jk f g h 0 b).trans (common f b)
    rw [back] at e
    exact e
  have s := good y
  rw [← same,show (channel 12).read (site (pick (u x))) y=
      (channel 12).read (site (pick (u x))) x from (paired z 0).symm,good x] at s
  exact (by decide : true≠false) s
def menu := line (n:=12) 3 (by decide)

theorem six :
    menu=[4,5,2,3,0,1] ∧ menu.Nodup ∧ noCopies menu ∧
    (∀ m, can (channel 12) menu 1 0 m ↔ 5≤m) := by
  have g : 3≤12 := by decide
  have w : 2*3≤12 := by decide
  have v : enough (channel 12) menu 1 0 :=
    fun x y ne => lineGap g w x y ne
  refine ⟨by decide,(plain w).1,?_,?_⟩
  · intro i a j r e
    have := insideLine w i a
    have := insideLine w j r
    exact privatePair g i j (by omega) (by omega) e
  intro m
  rw [frontier g (by decide) _]
  exact ⟨And.right,fun h => ⟨v,h⟩⟩
end Panel.Small


-- source: Gate.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h r t : Nat}

def opposed (x y : W) := C.value x≠C.value y
def ready (s : List I) (l : W → Nat) (b h : Nat) :=
  ∀ x y, opposed C x y → 2*b+h < l x+l y+dist C x y s
def safe (l : W → Nat) (b r t : Nat) :=
  ∀ x y, opposed C x y → l x≤b → l y≤b → t≤r+l x+l y
def urgent (l : W → Nat) (b r t : Nat) (x y : W) :=
  opposed C x y ∧ l x≤b ∧ l y≤b ∧ t=r+l x+l y
def permitted (l : W → Nat) (b r t : Nat) (i : I) :=
  ∀ x y, urgent C l b r t x y → C.read i x≠C.read i y

theorem shift (p : s.Perm (i::u)) (v : ready C s l b h) (z : Y) :
    ready C u (bump C l i z) b h := by
  intro x y a
  have m := v x y a
  rw [permutation C x y p,dist] at m
  have := triangle (C.read i x) (C.read i y) z
  unfold bump;omega

theorem discard (p : s.Perm (i::u)) (v : ready C s l b h) (k : 0<h) :
    ready C u l b (h-1) := by
  intro x y a
  have m := v x y a
  rw [permutation C x y p,dist] at m
  unfold miss at m;split at m <;> omega

theorem spend (v : safe C l b r t) (p : permitted C l b r t i) (z : Y) :
    safe C (bump C l i z) b r (t+1) := by
  intro x y ne hx hy
  unfold bump at hx hy ⊢
  have m := v x y ne (by omega) (by omega)
  by_cases eq : t=r+l x+l y
  · have d : miss (C.read i x) (C.read i y)=1 := if_neg (p x y ⟨ne,by omega,by omega,eq⟩)
    have := triangle (C.read i x) (C.read i y) z
    omega
  omega

omit [DecidableEq Y] in
theorem spent (v : safe C l b r t) (k : r+2*b+1≤t) : close C b l := by
  intro x y hx hy
  apply Classical.byContradiction
  intro no
  have := v x y no hx hy
  omega

theorem splitSite (v : ready C s l b h) (x y : W) (ne : opposed C x y)
    (hx : l x≤b) (hy : l y≤b) : ∃ i ∈ s, C.read i x≠C.read i y := by
  apply Classical.byContradiction
  intro no
  have e := (aligned C x y s).mpr
    (fun i m => Classical.byContradiction fun a => no ⟨i,m,a⟩)
  have := v x y ne
  omega

theorem anySite (v : ready C s l b h) (z : ¬close C b l) : ∃ i, i ∈ s := by
  apply Classical.byContradiction
  intro no
  apply z
  intro x y a m
  apply Classical.byContradiction
  intro e
  obtain ⟨i,k,_⟩ := splitSite C v x y e a m
  exact no ⟨i,k⟩

theorem mono (s : List I) (b h m m' : Nat) (w : win C b m s l h) (le : m≤m') :
    win C b m' s l h := by
  induction m generalizing s l h m' with
  | zero =>
    cases m' with
    | zero => exact w
    | succ _ => exact Or.inl w
  | succ m ih =>
    cases m' with
    | zero => omega
    | succ r =>
      rw [win] at w ⊢
      rcases w with e|⟨i,u,p,g,v⟩
      · exact .inl e
      exact .inr ⟨i,u,p,fun z => ih _ _ _ (g z) (by omega),
        fun q => ih _ _ _ (v q) (by omega)⟩

-- A deadline-tight pair forces the next read to separate it.
theorem mandatory {m : Nat} (e : t+(m+1)=r+2*b+h+1)
    (w : ∀ z, win C b m u (bump C l i z) h) : permitted C l b r t i := by
  rintro x y ⟨ne,hx,hy,a⟩ eq
  have p : bump C l i (C.read i x) x=l x := by simp [bump,miss]
  have q : bump C l i (C.read i x) y=l y := by simp [bump,miss,eq]
  have k := (noConfusion C (w (C.read i x)) x y ne (by omega) (by omega)).2
  omega

end Inverse


-- source: Three.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h a t m : Nat}

def joint (x y z : W) (i : I) :=
  if C.read i x=C.read i y ∧ C.read i x=C.read i z then 1 else 0

def sparse (s : List I) (a : Nat) :=
  ∀ x y z, opposed C x y → z≠x → z≠y → weight (joint C x y z) s≤a

-- This retains only the incidence of triple coincidences. Even
-- arbitrarily many agreements within a label need not cost anything.
def three (s : List I) (l : W → Nat) (a t : Nat) :=
  ∀ x y z, opposed C x y → z≠x → z≠y →
    t+weight (joint C x y z) s ≤ a+l x+l y+l z

theorem relax (v : thin C s a) : sparse C s a := by
  intro x y z ne dx dy
  have upper (w : W) (same : C.value w=C.value z) (diff : w≠z)
      (sub : ∀ i, C.read i x=C.read i y → C.read i x=C.read i z → C.read i w=C.read i z) :
      weight (joint C x y z) s≤a := by
    have d := v w z same diff
    have e (l : List I) : weight (joint C x y z) l + dist C w z l ≤ l.length := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons j l ih =>
        rw [weight,dist,List.length_cons]
        have p : joint C x y z j + miss (C.read j w) (C.read j z) ≤ 1 := by
          unfold joint
          split
          · rename_i h
            simp [miss,sub j h.1 h.2]
          unfold miss;split <;> omega
        omega
    have := e s;omega
  by_cases q : C.value x=C.value z
  · exact upper x q dx.symm (fun _ _ h => h)
  have k : C.value y=C.value z := by
    unfold opposed at ne
    cases e1 : C.value x <;> cases e2 : C.value y <;> cases e3 : C.value z <;>
      simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true]
  exact upper y k dy.symm (fun _ e f => e.symm.trans f)

theorem threeStep (v : three C s l a t) (p : s.Perm (i::u)) (r : Y) :
    three C u (bump C l i r) a (t+1) := by
  intro x y z ne dx dy
  have k := v x y z ne dx dy
  rw [weightPerm _ p,weight] at k
  have guard : 1≤joint C x y z i+miss (C.read i x) r+miss (C.read i y) r+miss (C.read i z) r := by
    unfold miss
    by_cases f : C.read i x=r
    · by_cases g : C.read i y=r
      · by_cases h : C.read i z=r
        · simp [joint,f,g,h]
        rw [if_neg h];omega
      rw [if_neg g];omega
    rw [if_neg f];omega
  unfold bump;omega

theorem threeErase (v : three C s l a t) (p : s.Perm (i::u)) : three C u l a t := by
  intro x y z ne dx dy
  have k := v x y z ne dx dy
  rw [weightPerm _ p,weight] at k;omega

theorem threePolicy (v : three C s l a t) (d : ready C s l b h)
    (z : ¬close C b l) : ∃ i ∈ s, permitted C l b (a+b+1) t i := by
  classical
  by_cases hit : ∃ x y, urgent C l b (a+b+1) t x y
  · obtain ⟨x,y,e⟩ := hit
    obtain ⟨ne,hx,hy,tight⟩ := e
    obtain ⟨i,r,f⟩ := splitSite C d x y ne hx hy
    have only (w) (k : l w≤b) : w=x ∨ w=y := by
      by_cases ex : w=x
      · exact .inl ex
      by_cases ey : w=y
      · exact .inr ey
      have := v x y w ne ex ey;omega
    refine ⟨i,r,?_⟩
    rintro w j ⟨diff,m,n,_⟩
    unfold opposed at diff
    rcases only w m with rfl|rfl <;> rcases only j n with rfl|rfl <;>
      first | exact f | exact f.symm | contradiction
  obtain ⟨i,r⟩ := anySite C d z
  exact ⟨i,r,fun x y e => False.elim (hit ⟨x,y,e⟩)⟩

theorem threeWin (v : three C s l a t) (d : ready C s l b h) (p : safe C l b (a+b+1) t)
    (time : a+3*b+h+2≤m+t) : win C b m s l h := by
  classical
  induction m generalizing t s l h with
  | zero => exact spent C p (by omega)
  | succ m ih =>
    rw [win]
    by_cases z : close C b l
    · exact .inl z
    obtain ⟨i,r,f⟩ := threePolicy C v d z
    obtain ⟨w,g,rfl⟩ := List.mem_iff_append.mp r
    have e : (w++i::g).Perm (i::(w++g)) := List.perm_middle
    exact .inr ⟨i,_,e,fun y => ih (threeStep C v e y) (shift C e d y) (spend C p f y) (by omega),
      fun k => ih (threeErase C v e) (discard C e d k) p (by omega)⟩

theorem tripleLaw (g : sparse C s a) (room : a+3*b+h+2≤m) :
    can C s b h m ↔ enough C s b h := by
  refine ⟨necessity C,fun v => threeWin C (a:=a) (t:=0) ?_ ?_ ?_ room⟩
  · simpa [three] using g
  · simpa [ready,opposed] using v
  exact fun _ _ _ _ _ => Nat.zero_le _
end Inverse


-- source: CoverPair.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h t m : Nat}

def outsideBoth (x y z : W) (i : I) :=
  if C.read i x=C.read i y ∨ C.read i x=C.read i z then 0 else 1

def escape (s : List I) (h : Nat) :=
  ∀ x y z, opposed C x y → opposed C x z → y≠z → h<weight (outsideBoth C x y z) s

-- Erase only unsupported columns. Else charge at most one opponent
-- while telling the central truth, then use the live-pair obstruction.
theorem erasedLower (x y z : W) (p : opposed C x y) (q : opposed C x z)
    (w : win C b m s l h) (zero : l x=0) (small : l y+l z≤2*b+1)
    (bad : weight (outsideBoth C x y z) s≤h) : 3*b+2+h≤m+l y+l z := by
  induction m generalizing s l h with
  | zero =>
    have a : l y>b := Nat.lt_of_not_ge fun a => p (w x y (by omega) a)
    have b' : l z>b := Nat.lt_of_not_ge fun a => q (w x z (by omega) a)
    omega
  | succ m ih =>
    by_cases atLimit : l y+l z=2*b+1
    · by_cases a : l y≤b
      · have := (noConfusion C w x y p (by omega) a).2
        omega
      have := (noConfusion C w x z q (by omega) (by omega)).2
      omega
    rw [win] at w
    rcases w with closed|⟨i,u,r,step,drop⟩
    · have a : l y>b := Nat.lt_of_not_ge fun a => p (closed x y (by omega) a)
      have b' : l z>b := Nat.lt_of_not_ge fun a => q (closed x z (by omega) a)
      omega
    rw [weightPerm _ r, weight] at bad
    by_cases agree : C.read i x=C.read i y ∨ C.read i x=C.read i z
    · have bound : bump C l i (C.read i x) y + bump C l i (C.read i x) z ≤ l y+l z+1 := by
        unfold bump miss
        rcases agree with e|e <;> simp only [e, ↓reduceIte] <;> split <;> omega
      have := ih (step (C.read i x)) (by simp [bump,miss,zero]) (by omega) (by omega)
      omega
    rw [outsideBoth,if_neg agree] at bad
    have := ih (drop (by omega)) zero small (by omega)
    omega

theorem necessaryEscape (w : can C s b h (3*b+h+1)) : escape C s h := by
  intro x y z p q _
  apply Nat.lt_of_not_ge
  intro bad
  have k := erasedLower C x y z p q w rfl (by simp) bad
  omega

def distinctAt (s : List I) :=
  ∀ x y, C.value x=C.value y → x≠y → ∀ i ∈ s, C.read i x≠C.read i y

theorem unpack (v : thin C s 0) : distinctAt C s := by
  intro x y e ne j mem same
  obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp mem
  have p : (a++j::d).Perm (j::(a++d)) := List.perm_middle
  have k := v x y e ne
  rw [permutation C x y p,p.length_eq,List.length_cons,dist,miss,if_pos same] at k
  have := lengthCap C x y (a++d)
  omega

omit [DecidableEq Y] in
theorem otherLabel {x y z : W} (p : opposed C x y) (q : opposed C x z) :
    C.value y=C.value z := by
  unfold opposed at p q
  cases a : C.value x <;> cases b : C.value y <;> cases c : C.value z <;>
    simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true]

theorem sumIdentity (v : distinctAt C s) (x y z : W) (p : opposed C x y)
    (q : opposed C x z) (ne : y≠z) :
    weight (outsideBoth C x y z) s + s.length=dist C x y s+dist C x z s := by
  induction s with
  | nil => rfl
  | cons i u ih =>
    have k := ih (fun a b e t j m => v a b e t j (by simp [m]))
    have d := v y z (otherLabel C p q) ne i (by simp)
    have a : outsideBoth C x y z i+1=
        miss (C.read i x) (C.read i y)+miss (C.read i x) (C.read i z) := by
      by_cases r : C.read i x=C.read i y
      · simp [outsideBoth,r,miss,d]
      by_cases j : C.read i x=C.read i z <;> simp [outsideBoth,miss,r,j,d.symm]
    rw [weight,List.length_cons,dist,dist]
    omega
end Inverse


-- source: Moment.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h t : Nat}

structure Moment (s : List I) (l : W → Nat) (b h t : Nat) : Prop where
  sep : distinctAt C s
  room : ready C s l b h
  time : safe C l b b t
  duo : ∀ x y, C.value x=C.value y → x≠y → t≤l x+l y
  trio : ∀ x y z, C.value x=C.value y → C.value x=C.value z →
     x≠y → x≠z → y≠z → 2*t≤l x+l y+l z
  extra : ∀ x y z, opposed C x y → opposed C x z → y≠z →
    h+t < weight (outsideBoth C x y z) s+l x+l y+l z

theorem beginAt (v : thin C s 0) (d : enough C s b h) (e : escape C s h) :
    Moment C s (fun _ => 0) b h 0 := by
  refine ⟨unpack C v,?_,?_,?_,?_,?_⟩
  · simpa [ready,opposed] using d
  · exact fun _ _ _ _ _ => Nat.zero_le _
  · simp
  · simp
  simpa using e

theorem twoLoss {x y : Y} (z : Y) (e : x≠y) : 1≤miss x z+miss y z := by
  have v := triangle x y z
  rwa [miss,if_neg e] at v

theorem moreLoss {x y z : Y} (r : Y) (e : x≠y) (f : x≠z) (k : y≠z) :
    2≤miss x r+miss y r+miss z r := by
  have := twoLoss r e
  have := twoLoss r f
  have := twoLoss r k
  omega

theorem dropOne (m : Moment C s l b h t) (p : s.Perm (i::u)) (j : 0<h) :
    Moment C u l b (h-1) t := by
  refine ⟨fun x y a d k e => m.sep x y a d k (p.mem_iff.mpr (by simp [e])),
    discard C p m.room j,m.time,m.duo,m.trio,?_⟩
  intro x y z a c ne
  have e := m.extra x y z a c ne
  rw [weightPerm _ p,weight] at e
  have : outsideBoth C x y z i ≤ 1 := by unfold outsideBoth;split <;> omega
  omega

theorem addOne (m : Moment C s l b h t) (p : s.Perm (i::u))
    (w : permitted C l b b t i) (r : Y) : Moment C u (bump C l i r) b h (t+1) := by
  have mem := p.mem_iff.mpr (List.mem_cons_self ..)
  refine ⟨fun x y a d k e => m.sep x y a d k (p.mem_iff.mpr (by simp [e])),
    shift C p m.room r,spend C m.time w r,?_,?_,?_⟩
  · intro x y e ne
    have := twoLoss r (m.sep x y e ne i mem)
    have := m.duo x y e ne
    unfold bump;omega
  · intro x y z a c u v f
    have := moreLoss r (m.sep x y a u i mem) (m.sep x z c v i mem)
      (m.sep y z (a.symm.trans c) f i mem)
    have := m.trio x y z a c u v f
    unfold bump;omega
  intro x y z a c ne
  have e := m.extra x y z a c ne
  rw [weightPerm _ p,weight] at e
  have yz := m.sep y z (otherLabel C a c) ne i mem
  have v : 1+outsideBoth C x y z i ≤
       miss (C.read i x) r + miss (C.read i y) r + miss (C.read i z) r := by
    unfold outsideBoth
    split
    · have := twoLoss r yz;omega
    · rename_i o
      exact moreLoss r (fun e => o (.inl e)) (fun e => o (.inr e)) yz
  unfold bump;omega
end Inverse


-- source: OneLess.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h t m : Nat} {x y z : W}

omit [DecidableEq Y] in
theorem reverseUrgent (e : urgent C l b b t x y) : urgent C l b b t y x :=
  ⟨Ne.symm e.1,e.2.2.1,e.2.1,by rw [e.2.2.2];omega⟩

theorem star (v : Moment C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (order : l x≤l y)
    (i : I) (disc : ∀ z, urgent C l b b t x z → C.read i x≠C.read i z) :
    permitted C l b b t i := by
  have center (f g : W) (k : urgent C l b b t f g) (eq : C.value x=C.value f) :
      C.read i f≠C.read i g := by
    by_cases same : x=f
    · subst f;exact disc g k
    have := v.duo x f eq same
    obtain ⟨_,_,_,e⟩ := u
    obtain ⟨_,_,_,r⟩ := k
    omega
  intro f g k
  by_cases e : C.value x=C.value f
  · exact center f g k e
  exact Ne.symm (center g f (reverseUrgent C k) (otherLabel C (x:=f) (Ne.symm e) k.1))

theorem tension (v : Moment C s l b h t)
    (u : urgent C l b b t x y) (a : urgent C l b b t x z) (d : y≠z) :
    t=2*b ∧ l x=0 ∧ l y=b ∧ l z=b := by
  have := v.duo y z (otherLabel C u.1 a.1) d
  obtain ⟨_,_,_,_⟩ := u
  obtain ⟨_,_,_,_⟩ := a
  omega

theorem leaves (v : Moment C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (a : urgent C l b b t x z) (d : y≠z)
    (w : W) (k : urgent C l b b t x w) : w=y ∨ w=z := by
  by_cases p : w=y
  · exact .inl p
  by_cases q : w=z
  · exact .inr q
  have := v.trio y z w (otherLabel C u.1 a.1) (otherLabel C u.1 k.1) d (Ne.symm p) (Ne.symm q)
  have := tension C v u a d
  have := k.2.2.1
  omega

theorem select (v : Moment C s l b h t) (pos : 0<b) (pending : ¬close C b l) :
    ∃ i ∈ s, permitted C l b b t i := by
  classical
  by_cases k : ∃ x y, urgent C l b b t x y
  · have e : ∃ x y, urgent C l b b t x y ∧ l x≤l y := by
      obtain ⟨u,w,r⟩ := k
      rcases Nat.le_total (l u) (l w) with j|j
      · exact ⟨u,w,r,j⟩
      exact ⟨w,u,reverseUrgent C r,j⟩
    obtain ⟨x,y,q,le⟩ := e
    by_cases another : ∃ z, urgent C l b b t x z ∧ y≠z
    · obtain ⟨z,a,d⟩ := another
      have p := v.extra x y z q.1 a.1 d
      have := tension C v q a d
      have positive : 0<weight (outsideBoth C x y z) s := by omega
      have find : ∃ i ∈ s, C.read i x≠C.read i y ∧ C.read i x≠C.read i z := by
        apply Classical.byContradiction
        intro no
        have zero (g : List I) (sub : ∀ i ∈ g, i ∈ s) : weight (outsideBoth C x y z) g=0 := by
          induction g with
          | nil => rfl
          | cons i g ih =>
            have j : C.read i x=C.read i y ∨ C.read i x=C.read i z := by
              apply Classical.byContradiction
              intro f
              exact no ⟨i,sub i (by simp),fun a => f (.inl a),fun a => f (.inr a)⟩
            have a : outsideBoth C x y z i=0 := if_pos j
            rw [weight,a,ih (fun j b => sub j (by simp [b]))]
        have := zero s (fun i b => b)
        omega
      obtain ⟨i,u,f,g⟩ := find
      refine ⟨i,u,star C v pos q le i ?_⟩
      intro w k
      rcases leaves C v pos q a d w k with rfl|rfl
      · exact f
      exact g
    obtain ⟨i,u,r⟩ := splitSite C v.room x y q.1 q.2.1 q.2.2.1
    refine ⟨i,u,star C v pos q le i ?_⟩
    intro w j
    by_cases a : y=w
    · subst w;exact r
    exact False.elim (another ⟨w,j,a⟩)
  obtain ⟨i,u⟩ := anySite C v.room pending
  exact ⟨i,u,fun x y r => False.elim (k ⟨x,y,r⟩)⟩

theorem attain (v : Moment C s l b h t) (pos : 0<b) (time : 3*b+h+1≤m+t) :
    win C b m s l h := by
  classical
  induction m generalizing t s l h with
  | zero => exact spent C v.time (by omega)
  | succ m ih =>
    rw [win]
    by_cases pending : close C b l
    · exact .inl pending
    obtain ⟨i,u,w⟩ := select C v pos pending
    obtain ⟨a,g,rfl⟩ := List.mem_iff_append.mp u
    have e : (a++i::g).Perm (i::(a++g)) := List.perm_middle
    exact .inr ⟨i,_,e,fun r => ih (addOne C v e w r) (by omega),
      fun k => ih (dropOne C v e k) (by omega)⟩

theorem oneLess (v : thin C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧ escape C s h := by
  constructor
  · exact fun w => ⟨necessity C w,necessaryEscape C w⟩
  rintro ⟨d,e⟩
  exact attain C (beginAt C v d e) pos (by omega)

theorem spectrum (v : thin C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧
    ∀ x y z, opposed C x y → opposed C x z → y≠z →
      s.length+h < dist C x y s+dist C x z s := by
  rw [oneLess C v pos]
  apply and_congr_right
  intro _
  constructor
  · intro g x y z p q e
    have := sumIdentity C (unpack C v) x y z p q e
    have := g x y z p q e
    omega
  intro g x y z p q e
  have := sumIdentity C (unpack C v) x y z p q e
  have := g x y z p q e
  omega

theorem sharpIff (v : thin C s 0) (pos : 0<b) (d : enough C s b h) :
    (can C s b h (3*b+h+2) ∧ ¬can C s b h (3*b+h+1)) ↔ ¬escape C s h := by
  have w : can C s b h (3*b+h+2) := (budgetIff C v (by omega)).mpr d
  rw [oneLess C v pos]
  simp [w,d]
end Inverse


-- source: Exposure.lean

namespace Inverse
open ReadGame Panel
variable {I : Type}
noncomputable def ind (p : I → Prop) (i : I) : Nat := by
  classical
  exact if p i then 1 else 0

noncomputable def count (s : List I) (p : I → Prop) := weight (ind p) s

theorem hit {p : I → Prop} {i : I} (h : p i) : ind p i=1 := if_pos h
theorem fail {p : I → Prop} {i : I} (h : ¬p i) : ind p i=0 := if_neg h

theorem atMost (p : I → Prop) (i : I) : ind p i≤1 := by
  classical
  by_cases e : p i
  · rw [hit e];omega
  rw [fail e];omega

theorem cut {s u : List I} {i : I} (e : s.Perm (i::u)) (p : I → Prop) :
    count s p=ind p i+count u p := by
  unfold count;rw [weightPerm _ e,weight]

theorem obtainSite {s : List I} {p : I → Prop} (v : 0<count s p) :
    ∃ i u, s.Perm (i::u) ∧ p i := by
  classical
  induction s with
  | nil => simp [count,weight] at v
  | cons i u ih =>
    by_cases a : p i
    · exact ⟨i,u,.refl _,a⟩
    have e := cut (List.Perm.refl (i::u)) p
    rw [fail a] at e
    obtain ⟨j,t,o,r⟩ := ih (by omega)
    exact ⟨j,i::t,(o.cons _).trans (.swap ..),r⟩

variable {W Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {i : I} {b h t : Nat} {l : W → Nat}

def nontrivial := ∃ x y, opposed C x y
def clearAt (x : W) (i : I) := ∀ y, opposed C x y → C.read i x≠C.read i y
def fullAt (i : I) := ∀ x, clearAt C x i

-- H erasures can all be spent on mandatory questions, one by one.
theorem many {m r : Nat} (time : t+m=r+2*b+1) (w : win C b (h+m) s l h)
    (pending : ¬close C b l) (p : I → Prop)
    (needs : ∀ i, permitted C l b r t i → p i) : h<count s p := by
  induction h generalizing s with
  | zero =>
    rw [Nat.zero_add] at w
    cases m with
    | zero => exact False.elim (pending w)
    | succ m =>
      rw [win] at w
      obtain ⟨i,u,e,f,_⟩ := w.resolve_left pending
      rw [cut e p,hit (needs i (mandatory C (h:=0) (by omega) f))]
      omega
  | succ h ih =>
    rw [Nat.succ_add,win] at w
    obtain ⟨i,u,e,f,g⟩ := w.resolve_left pending
    have a := ih (g (Nat.succ_pos _))
    have d := needs i (mandatory C (by omega) f)
    rw [cut e p,hit d]
    omega

omit [DecidableEq Y] in
theorem findOther (ne : nontrivial C) (x : W) : ∃ y, opposed C x y := by
  obtain ⟨u,v,k⟩ := ne
  by_cases t : C.value x=C.value u
  · exact ⟨v,fun a => k (t.symm.trans a)⟩
  exact ⟨u,t⟩

theorem fullNecessary (ne : nontrivial C) (w : can C s b h (2*b+h+1)) :
    h<count s (fullAt C) := by
  unfold can at w
  rw [show 2*b+h+1=h+(2*b+1) by omega] at w
  apply many C (t:=0) (r:=0) (by omega) w
  · obtain ⟨x,y,e⟩ := ne
    exact fun k => e (k _ _ (Nat.zero_le _) (Nat.zero_le _))
  intro i k x y a
  exact k x y ⟨a,Nat.zero_le _,Nat.zero_le _,rfl⟩

theorem localNecessary (ne : nontrivial C) (w : can C s 1 h (h+3)) (x : W) :
    h+2≤count s (clearAt C x) := by
  obtain ⟨y,p⟩ := findOther C ne x
  let z : W → Nat := fun _ => 0
  have no : ¬close C 1 z := fun e => p (e x y (Nat.zero_le _) (Nat.zero_le _))
  unfold can at w
  rw [win] at w
  obtain ⟨i,t,e,u,_⟩ := w.resolve_left no
  have first : clearAt C x i := by
    intro a k
    exact mandatory C (r:=0) (t:=0) (by omega) u x a ⟨k,Nat.zero_le _,Nat.zero_le _,rfl⟩
  let l := bump C z i (C.read i x)
  have eq : l x=0 := by simp [l,bump,z,miss]
  have other (a) (k : opposed C x a) : l a=1 := by
    simp [l,bump,z,miss,Ne.symm (first a k)]
  have pend : ¬close C 1 l := fun a => p (a x y (by omega) (by simp [other y p]))
  have bound : h<count t (clearAt C x) := by
    apply many C (m:=2) (t:=1) (r:=0) (by decide) (u (C.read i x)) pend
    intro j q a k
    apply q x a
    change opposed C x a ∧ l x≤1 ∧ l a≤1 ∧ 1=0+l x+l a
    exact ⟨k,by omega,by simp [other a k],by rw [eq,other a k]⟩
  rw [cut e _,hit first];omega
end Inverse


-- source: Last.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {i : I} {l l' : W → Nat} {h m b : Nat}

theorem harder (v : win C b m s l h) (e : ∀ x, l x≤l' x) : win C b m s l' h := by
  induction m generalizing l l' s h with
  | zero => exact fun x y p q => v x y (Nat.le_trans (e x) p) (Nat.le_trans (e y) q)
  | succ m ih =>
    rw [win] at v ⊢
    rcases v with a|⟨j,t,g,k,r⟩
    · exact .inl (fun x y p q => a _ _ (Nat.le_trans (e x) p) (Nat.le_trans (e y) q))
    exact .inr ⟨_,_,g,fun z => ih (k z) (fun x => Nat.add_le_add_right (e x) _),
      fun j => ih (r j) e⟩

theorem meet (p : I → Prop) (s : List I) (h : Nat)
    (bound : h<count s p)
    (finish : ∀ j ∈ s, p j → ∀ r, close C b (bump C l j r)) :
    win C b (h+1) s l h := by
  induction h generalizing s with
  | zero =>
    obtain ⟨i,t,e,v⟩ := obtainSite bound
    exact Or.inr ⟨i,t,e,finish i (e.mem_iff.mpr (List.mem_cons_self ..)) v,by simp⟩
  | succ h ih =>
    obtain ⟨i,t,e,v⟩ := obtainSite (Nat.lt_trans (Nat.succ_pos h) bound)
    rw [cut e p,hit v] at bound
    have a := ih t (by omega) (fun j l => finish j (e.mem_iff.mpr (by simp [l])))
    rw [win]
    exact .inr ⟨i,t,e,fun r => Or.inl (finish i (e.mem_iff.mpr (List.mem_cons_self ..)) v r),
      fun _ => a⟩

theorem remDist (x y : W) (p : opposed C x y)
    (v : ready C s l 1 h) (a : l x≤1) (b' : l y≤1) :
    h < count s (fun j => C.read j x≠C.read j y) := by
  have e (t : List I) : count t (fun j => C.read j x≠C.read j y)=dist C x y t := by
    induction t with
    | nil => rfl
    | cons j t k =>
      rw [cut (List.Perm.refl (j::t)),dist,k]
      by_cases q : C.read j x=C.read j y
      · rw [fail (p:=fun j => C.read j x≠C.read j y) (i:=j) (show ¬(C.read j x≠C.read j y) from fun f => f q),miss,if_pos q]
      rw [hit (p:=fun j => C.read j x≠C.read j y) (i:=j) q,miss,if_neg q]
  rw [e]
  have := v x y p;omega

-- At the last stage every live world has spent its lie. If one color
-- has a unique survivor, separate that survivor from all live rivals.
theorem endGame (v : ready C s l 1 h) (x y : W) (p : opposed C x y)
    (a : l x=1) (b' : l y=1)
    (side : ∀ z, l z≤1 → opposed C x z → z=y)
    (spent' : ∀ z, l z≤1 → l z=1)
    (backup : (∃ z, l z≤1 ∧ C.value x=C.value z ∧ x≠z) →
      h<count s (clearAt C y)) : win C 1 (h+1) s l h := by
  classical
  let P : I → Prop := fun i => ∀ z, l z≤1 → C.value x=C.value z → C.read i z≠C.read i y
  have bound : h<count s P := by
    by_cases ex : ∃ z, l z≤1 ∧ C.value x=C.value z ∧ x≠z
    · have small (t : List I) : count t (clearAt C y)≤count t P := by
        induction t with
        | nil => exact Nat.le_refl _
        | cons j u ih =>
          rw [cut (List.Perm.refl (j::u)),cut (List.Perm.refl (j::u)) P]
          by_cases e : clearAt C y j
          · have q : P j := fun z _ f => Ne.symm (e z (fun r => p (f.trans r.symm)))
            rw [hit e,hit q];omega
          rw [fail e];omega
      exact Nat.lt_of_lt_of_le (backup ex) (small s)
    have eq : P=(fun j => C.read j x≠C.read j y) := by
      funext i
      apply propext
      refine ⟨fun q => q x (by omega) rfl,?_⟩
      intro q z hx e
      have k : x=z := Classical.byContradiction fun u => ex ⟨z,hx,e,u⟩
      rwa [←k]
    rw [eq];exact remDist C x y p v (by omega) (by omega)
  apply meet C P s h bound
  intro i _ ok r f g hf hg
  have good (z : W) (e : bump C l i r z≤1) : l z≤1 ∧ C.read i z=r := by
    unfold bump at e
    have := spent' z (by omega)
    unfold miss at e
    split at e
    · exact ⟨by omega,by assumption⟩
    omega
  obtain ⟨u,k⟩ := good f hf
  obtain ⟨w,j⟩ := good g hg
  by_cases a' : C.value x=C.value f <;> by_cases z : C.value x=C.value g
  · exact a'.symm.trans z
  · exact False.elim ((ok f u a') (by rw [k,←j,side g w z]))
  · exact False.elim ((ok g w z) (by rw [j,←k,side f u a']))
  rw [side f u a',side g w z]
end Inverse


-- source: OneFault.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {h : Nat}

theorem lastChoice (v : distinctAt C s) (reserve : ready C s l 1 h)
    (x : W) (loss : l x=0) (others : ∀ y, y≠x → l y=1)
    (pool : ∀ y, h<count s (clearAt C y))
    (i : I) (p : s.Perm (i::u)) (q : clearAt C x i) (r : Y) :
    win C 1 (h+1) u (bump C l i r) h := by
  classical
  let f := bump C l i r
  by_cases existsY : ∃ y, f y≤1 ∧ opposed C x y
  · obtain ⟨y,hy,k⟩ := existsY
    have same (z) (e : f z≤1) (ne : z≠x) : C.read i z=r ∧ f z=1 := by
      unfold f bump miss at e ⊢
      rw [others z ne] at e ⊢
      split at e
      · rename_i a
        simp [a]
      omega
    have yFit := same _ hy (fun e => k (congrArg C.value e.symm))
    have xFit : f x=1 := by
      unfold f bump
      rw [loss,miss,if_neg (by rw [←yFit.1];exact q _ k)]
    have mem := p.mem_iff.mpr (List.mem_cons_self ..)
    apply endGame C (shift C p reserve r) x y k xFit yFit.2
    · intro z e o
      by_cases w : z=y
      · exact w
      have fz := same _ e (fun u => o (congrArg C.value u.symm))
      exact False.elim (v z y (otherLabel C o k) w i mem (fz.1.trans yFit.1.symm))
    · intro z e
      by_cases j : z=x
      · subst z;exact xFit
      exact (same z e j).2
    rintro ⟨z,e,a,j⟩
    have b := same z e (Ne.symm j)
    have notClear : ¬clearAt C y i :=
      fun c => c z (fun u => k (a.trans u.symm)) (yFit.1.trans b.1.symm)
    have z := pool y
    rw [cut p _,fail notClear] at z
    simpa using z
  rw [win]
  left
  have sign (z) (e : f z≤1) : C.value x=C.value z :=
    Classical.byContradiction fun n => existsY ⟨z,e,n⟩
  exact fun z y a d => (sign _ a).symm.trans (sign _ d)

theorem secondChoice (v : distinctAt C s) (reserve : ready C s l 1 h)
    (x : W) (loss : l x=0) (others : ∀ y, y≠x → l y=1)
    (pool : ∀ y, h<count s (clearAt C y)) :
    win C 1 (h+2) s l h := by
  induction h generalizing s with
  | zero =>
    obtain ⟨i,u,p,q⟩ := obtainSite (pool x)
    exact Or.inr ⟨i,u,p,lastChoice C v reserve x loss others pool i p q,by simp⟩
  | succ h ih =>
    obtain ⟨i,u,p,q⟩ := obtainSite (Nat.lt_trans (Nat.succ_pos h) (pool x))
    rw [win]
    refine .inr ⟨i,u,p,lastChoice C v reserve x loss others pool i p q,fun _ => ?_⟩
    refine ih (fun a b e k j m => v a b e k j (p.mem_iff.mpr (by simp [m])))
      (discard C p reserve (by omega)) ?_
    intro z
    have := pool z
    rw [cut p _] at this
    have := atMost (clearAt C z) i
    omega

theorem firstReply (v : distinctAt C s) (ne : nontrivial C) (d : enough C s 1 h)
    (pool : ∀ x, h+2≤count s (clearAt C x)) (i : I) (p : s.Perm (i::u))
    (q : fullAt C i) (r : Y) :
    win C 1 (h+2) u (bump C (fun _ => 0) i r) h := by
  classical
  have more : ∀ x y, C.read i x=C.read i y → x=y := by
    intro x y same
    by_cases a : x=y
    · exact a
    by_cases e : C.value x=C.value y
    · exact False.elim (v x y e a i (p.mem_iff.mpr (List.mem_cons_self ..)) same)
    exact False.elim (q x y e same)
  -- A symbol outside the support is dominated by a supported answer.
  have possible : ∃ x, ∀ y, C.read i y=r → C.read i y=C.read i x := by
    by_cases e : ∃ x, C.read i x=r
    · obtain ⟨x,w⟩ := e
      exact ⟨x,fun _ j => j.trans w.symm⟩
    obtain ⟨x,_,_⟩ := ne
    exact ⟨x,fun y j => False.elim (e ⟨y,j⟩)⟩
  obtain ⟨x,w⟩ := possible
  let z : W → Nat := fun _ => 0
  apply harder C (l:=bump C z i (C.read i x))
  · apply secondChoice C (x:=x)
    · exact fun a b e k j m => v a b e k j (p.mem_iff.mpr (by simp [m]))
    · apply shift C p
      simpa [ready,opposed,z] using d
    · simp [bump,miss,z]
    · intro y a
      simp [bump,miss,z,show C.read i y≠C.read i x from fun t => a (more y x t)]
    intro a
    have := pool a
    rw [cut p _] at this
    have := atMost (clearAt C a) i
    omega
  intro y
  simp only [bump,z,Nat.zero_add]
  by_cases e : C.read i y=r
  · simp [miss,e,← w y e]
  simp [miss,e];split <;> omega

theorem firstChoice (v : distinctAt C s) (ne : nontrivial C) (d : enough C s 1 h)
    (global : h<count s (fullAt C)) (pool : ∀ x, h+2≤count s (clearAt C x)) :
    win C 1 (h+3) s (fun _ => 0) h := by
  induction h generalizing s with
  | zero =>
    obtain ⟨i,u,p,q⟩ := obtainSite global
    exact Or.inr ⟨_,_,p,firstReply C v ne d pool i p q,by simp⟩
  | succ h ih =>
    obtain ⟨i,u,p,q⟩ := obtainSite (Nat.lt_trans (Nat.succ_pos h) global)
    rw [win]
    refine Or.inr ⟨_,_,p,firstReply C v ne d pool i p q,fun _ => ?_⟩
    apply ih (fun x y e k j m => v x y e k j (p.mem_iff.mpr (by simp [m])))
    · intro x y f
      have k := d _ _ f
      rw [permutation C x y p,dist] at k
      unfold miss at k;split at k <;> omega
    · rw [cut p _,hit q] at global;omega
    intro x
    have := pool x
    rw [cut p _] at this
    have := atMost (clearAt C x) i
    omega

def opening (s : List I) (h : Nat) :=
  h<count s (fullAt C) ∧ ∀ x, h+2≤count s (clearAt C x)

theorem threeReads (ne : nontrivial C) (v : thin C s 0) (h : Nat) :
    can C s 1 h (h+3) ↔ enough C s 1 h ∧ opening C s h := by
  constructor
  · intro w
    have r : can C s 1 h (2*1+h+1) := by rwa [show 2*1+h+1=h+3 by omega]
    exact ⟨necessity C w,fullNecessary C ne r,localNecessary C ne w⟩
  exact fun e => firstChoice C (unpack C v) ne e.1 e.2.1 e.2.2

theorem allOne (ne : nontrivial C) (v : thin C s 0) (h m : Nat) :
    can C s 1 h m ↔ enough C s 1 h ∧
      ((h+3≤m ∧ opening C s h) ∨ (h+4≤m ∧ escape C s h) ∨ h+5≤m) := by
  have r : can C s 1 h (h+4) ↔ enough C s 1 h ∧ escape C s h := by
    rw [show h+4=3*1+h+1 by omega,oneLess C v (by decide)]
  constructor
  · intro w
    refine ⟨necessity C w,?_⟩
    obtain ⟨x,y,u⟩ := (show ∃ x y, opposed C x y from ne)
    have k := (noConfusion C w x y u (Nat.zero_le _) (Nat.zero_le _)).2
    by_cases a : m=h+3
    · rw [a] at w
      exact .inl ⟨by omega,((threeReads C ne v h).mp w).2⟩
    by_cases b : m=h+4
    · rw [b] at w
      exact .inr (.inl ⟨by omega,(r.mp w).2⟩)
    exact .inr (.inr (by omega))
  rintro ⟨d,⟨a,u⟩|⟨a,u⟩|a⟩
  · exact mono C s 1 h _ _ ((threeReads C ne v h).mpr ⟨d,u⟩) a
  · exact mono C s 1 h _ _ (r.mpr ⟨d,u⟩) a
  exact (budgetIff C v (by omega)).mpr d
end Inverse


-- source: InverseTree.lean

namespace Blueprint
variable {I R A Z : Type}

-- Z is the public sufficient state, e.g. the list of still possible
-- worlds and mismatch counts. It is NOT the unknown true world.
structure Game (I R A Z : Type) where
  allowed : Z → I → R → Prop
  update : Z → I → R → Z
  goal : Z → A → Prop

inductive Tree (I R A : Type) where
  | leaf (a : A)
  | ask (i : I) (next : R → Tree I R A)

abbrev Pool (I : Type) := I → Prop
def minus (U : Pool I) (i : I) : Pool I := fun j => U j ∧ j≠i
def sub (S U : Pool I) := ∀ j, S j → U j

variable (G : Game I R A Z)
-- Run semantics refer to all reachable leaves of the same tree.
inductive Lands : Tree I R A → Z → Z → A → Prop where
  | stop (a : A) (z : Z) : Lands (.leaf a) z z a
  | step {i : I} {t : R → Tree I R A} {z w : Z} {a : A} (r : R)
      (ok : G.allowed z i r) (rest : Lands (t r) (G.update z i r) w a) :
      Lands (.ask i t) z w a

def fits : Tree I R A → Z → Nat → Pool I → Prop
  | .leaf _,_,_,_ => True
  | .ask _ _,_,0,_ => False
  | .ask i k,z,m+1,S => S i ∧
      ∀ r, G.allowed z i r → fits (k r) (G.update z i r) m (minus S i)

def realizes (z : Z) (m : Nat) (S : Pool I) :=
  ∃ T : Tree I R A, fits G T z m S ∧ ∀ w a, Lands G T z w a → G.goal w a

-- Forward modal decision recursion on an installed set.
def win : Nat → Z → Pool I → Prop
  | 0,z,_ => ∃ a, G.goal z a
  | m+1,z,S => (∃ a, G.goal z a) ∨
      ∃ i, S i ∧ ∀ r, G.allowed z i r → win m (G.update z i r) (minus S i)

theorem semantics [Inhabited A] (m : Nat) (z : Z) (S : Pool I) :
    realizes G z m S ↔ win G m z S := by
  classical
  induction m generalizing z S with
  | zero =>
    constructor
    · rintro ⟨_ | ⟨i,k⟩,v,w⟩
      · exact ⟨_,w _ _ (.stop ..)⟩
      exact False.elim v
    rintro ⟨a,p⟩
    exact ⟨.leaf a,trivial,fun _ _ u => by cases u;exact p⟩
  | succ m ih =>
    rw [win]
    constructor
    · rintro ⟨T,v,w⟩
      cases T with
      | leaf a => exact .inl ⟨a,w _ _ (.stop ..)⟩
      | ask i k =>
        rw [fits] at v
        exact .inr ⟨i,v.1,fun r a => (ih ..).mp ⟨k r,v.2 r a,
          fun _ _ u => w _ _ (.step r a u)⟩⟩
    rintro (⟨a,p⟩ | ⟨i,h,k⟩)
    · exact ⟨.leaf a,trivial,fun _ _ u => by cases u;exact p⟩
    have item (r : R) : ∃ T, G.allowed z i r →
        fits G T (G.update z i r) m (minus S i) ∧
        ∀ w a, Lands G T (G.update z i r) w a → G.goal w a := by
      by_cases q : G.allowed z i r
      · obtain ⟨T,a,b⟩ := (ih ..).mpr (k r q)
        exact ⟨T,fun _ => ⟨a,b⟩⟩
      exact ⟨.leaf default,fun r => False.elim (q r)⟩
    refine ⟨.ask i (fun r => Classical.choose (item r)),?_,?_⟩
    · rw [fits]
      exact ⟨h,fun r e => (Classical.choose_spec (item r) e).1⟩
    intro w a u
    cases u with
    | step r ok rest => exact (Classical.choose_spec (item r) ok).2 w a rest

-- Installation is paid ONCE across all branches, before any observation.
def unionAt (z : Z) (i : I) (D : R → Pool I) : Pool I :=
  fun j => j=i ∨ ∃ r, G.allowed z i r ∧ D r j

-- Inverse recursion: return demands (no installed set is an input).
-- U is the menu of physically available, unused candidates.
def req : Nat → Z → Pool I → Pool I → Prop
  | 0,z,_,P => (∃ a, G.goal z a) ∧ P=(fun _ => False)
  | m+1,z,U,P => ((∃ a, G.goal z a) ∧ P=(fun _ => False)) ∨
    ∃ i D, U i ∧ (∀ r, G.allowed z i r → req m (G.update z i r) (minus U i) (D r)) ∧
      P=unionAt G z i D

theorem exactDemand (m : Nat) (z : Z) (S U : Pool I) (h : sub S U) :
    win G m z S ↔ ∃ P, req G m z U P ∧ sub P S := by
  classical
  induction m generalizing z S U with
  | zero =>
    constructor
    · exact fun a => ⟨_,⟨a,rfl⟩,fun _ e => False.elim e⟩
    rintro ⟨P,⟨a,rfl⟩,_⟩;exact a
  | succ m ih =>
    rw [win]
    have dec (i : I) : sub (minus S i) (minus U i) := fun j e => ⟨h j e.1,e.2⟩
    constructor
    · rintro (stop | ⟨i,v,k⟩)
      · exact ⟨_,Or.inl ⟨stop,rfl⟩,fun _ e => False.elim e⟩
      have ds (r : R) : ∃ D, G.allowed z i r →
          req G m (G.update z i r) (minus U i) D ∧ sub D (minus S i) := by
        by_cases q : G.allowed z i r
        · obtain ⟨D,a,b⟩ := (ih _ _ _ (dec i)).mp (k r q)
          exact ⟨D,fun _ => ⟨a,b⟩⟩
        exact ⟨fun _ => False,fun e => False.elim (q e)⟩
      let D := fun r => Classical.choose (ds r)
      refine ⟨unionAt G z i D,Or.inr ⟨i,D,h i v,fun r a => (Classical.choose_spec (ds r) a).1,rfl⟩,?_⟩
      rintro j (rfl|⟨r,a,b⟩)
      · exact v
      exact ((Classical.choose_spec (ds r) a).2 j b).1
    rintro ⟨P,p,k⟩
    rw [req] at p
    rcases p with ⟨stop,_⟩|⟨i,D,v,a,rfl⟩
    · exact .inl stop
    refine .inr ⟨i,k _ (.inl rfl),?_⟩
    intro r good
    apply (ih _ _ _ (dec i)).mpr
    refine ⟨D r,a r good,?_⟩
    intro j b
    refine ⟨k j (.inr ⟨r,good,b⟩),?_⟩
    have contained : ∀ n z U P, req G n z U P → sub P U := by
      intro n
      induction n with
      | zero =>
        rintro z U P ⟨_,rfl⟩; exact fun _ e => False.elim e
      | succ n hn =>
        intro z U P e
        rw [req] at e
        rcases e with ⟨_,rfl⟩|⟨i,D,u,v,rfl⟩
        · exact fun _ q => False.elim q
        rintro j (rfl|⟨r,a,b⟩)
        · exact u
        exact (hn _ _ _ (v r a) j b).1
    exact (contained _ _ _ _ (a r good) j b).2

theorem inverse [Inhabited A] (m : Nat) (z : Z) (U : Pool I) (permitted : Pool I → Prop) :
    (∃ S, sub S U ∧ permitted S ∧ realizes G z m S) ↔
      ∃ P, req G m z U P ∧ ∃ S, sub P S ∧ sub S U ∧ permitted S := by
  constructor
  · rintro ⟨S,h,g,q⟩
    obtain ⟨P,a,b⟩ := (exactDemand G m z S U h).mp ((semantics ..).mp q)
    exact ⟨P,a,S,b,h,g⟩
  rintro ⟨P,a,S,b,h,g⟩
  exact ⟨S,h,g,(semantics ..).mpr ((exactDemand G m z S U h).mpr ⟨P,a,b⟩)⟩
end Blueprint


-- source: Compile.lean

namespace Blueprint
variable {I R A Z : Type}
variable (G : Game I R A Z)

-- If an alternative family generates the same upward closure, it can
-- replace the full family even with non-monotone installation constraints.
def generates (F K : Pool I → Prop) :=
  ∀ S, (∃ P, F P ∧ sub P S) ↔ ∃ P, K P ∧ sub P S

theorem prune (F K : Pool I → Prop) (small : ∀ P, K P → F P)
    (below : ∀ P, F P → ∃ Q, K Q ∧ sub Q P) : generates F K := by
  intro S
  constructor
  · rintro ⟨P,p,q⟩
    obtain ⟨Q,h,u⟩ := below _ p
    exact ⟨Q,h,fun j a => q j (u j a)⟩
  exact fun ⟨P,p,q⟩ => ⟨P,small P p,q⟩

-- A lower certificate accounts for EVERY root option, not just one proposed tree.
def deny : Nat → Z → Pool I → Prop
  | 0,z,_ => ∀ a, ¬G.goal z a
  | m+1,z,S => (∀ a, ¬G.goal z a) ∧ ∀ i, S i →
    ∃ r, G.allowed z i r ∧ deny m (G.update z i r) (minus S i)

theorem dual (n : Nat) (z : Z) (S : Pool I) : deny G n z S ↔ ¬win G n z S := by
  classical
  induction n generalizing z S with
  | zero => simp [deny,win]
  | succ n ih =>
    rw [deny,win]
    constructor
    · rintro ⟨a,d⟩ (⟨x,g⟩ | ⟨i,h,t⟩)
      · exact a x g
      obtain ⟨r,k,e⟩ := d _ h
      exact (ih ..).mp e (t r k)
    intro no
    refine ⟨fun a v => no (.inl ⟨a,v⟩),?_⟩
    intro i h
    apply Classical.byContradiction
    intro block
    refine no (.inr ⟨i,h,?_⟩)
    intro r a
    exact Classical.byContradiction fun k => block ⟨r,a,(ih ..).mpr k⟩

variable {W Y : Type} [DecidableEq Y] (C : ReadGame.System W I Y)

def reader (b : Nat) : Game I (Option Y) Bool ((W → Nat) × Nat) where
  allowed z _ r := r=none → 0<z.2
  update z i r := match r with
    | none => (z.1,z.2-1)
    | some a => (ReadGame.bump C z.1 i a,z.2)
  goal z a := ∀ x, z.1 x≤b → C.value x=a

omit [DecidableEq Y] in
theorem label (b : Nat) (l : W → Nat) :
    ReadGame.close C b l ↔ ∃ a, ∀ x, l x≤b → C.value x=a := by
  classical
  constructor
  · intro ok
    by_cases e : ∃ x, l x≤b
    · obtain ⟨x,p⟩ := e
      exact ⟨_,fun z q => ok z x q p⟩
    exact ⟨false,fun x q => False.elim (e ⟨x,q⟩)⟩
  exact fun ⟨a,f⟩ x y v w => (f x v).trans (f y w).symm

def stock (s : List I) : Pool I := fun i => i ∈ s

theorem removal {s t : List I} {i : I} (d : s.Nodup) (p : s.Perm (i::t)) :
    minus (stock s) i=stock t := by
  funext j
  apply propext
  have e := (List.nodup_cons.mp (p.nodup_iff.mp d)).1
  constructor
  · rintro ⟨m,v⟩
    exact (List.mem_cons.mp (p.mem_iff.mp m)).resolve_left v
  intro q
  exact ⟨p.mem_iff.mpr (List.mem_cons_of_mem _ q),by rintro rfl;exact e q⟩

theorem compile (b m h : Nat) (l : W → Nat) (s : List I) (d : s.Nodup) :
    ReadGame.win C b m s l h ↔ win (reader C b) m (l,h) (stock s) := by
  induction m generalizing s h l with
  | zero => exact label C b l
  | succ m ih =>
    rw [ReadGame.win,win]
    constructor
    · rintro (a|⟨i,t,p,u,v⟩)
      · exact .inl ((label ..).mp a)
      refine .inr ⟨i,p.mem_iff.mpr (List.mem_cons_self ..),?_⟩
      have e := (List.nodup_cons.mp (p.nodup_iff.mp d)).2
      rw [removal d p]
      rintro (_|r) q
      · exact (ih _ _ _ e).mp (v (q rfl))
      exact (ih _ _ _ e).mp (u r)
    rintro (a|⟨i,mem,k⟩)
    · exact .inl ((label ..).mpr a)
    obtain ⟨g,r,rfl⟩ := List.mem_iff_append.mp mem
    have p : (g++i::r).Perm (i::(g++r)) := List.perm_middle
    have e := (List.nodup_cons.mp (p.nodup_iff.mp d)).2
    rw [removal d p] at k
    refine .inr ⟨i,_,p,?_,?_⟩
    · exact fun y => (ih _ _ _ e).mpr (k (some y) (fun h => Option.noConfusion h))
    exact fun a => (ih _ _ _ e).mpr (k none (fun _ => a))

theorem recover (b m h : Nat) (s : List I) (d : s.Nodup) (U : Pool I) (p : sub (stock s) U) :
    ReadGame.can C s b h m ↔
      ∃ D, req (reader C b) m (fun _ => 0,h) U D ∧ sub D (stock s) :=
  (compile C b m h _ s d).trans (exactDemand _ _ _ _ _ p)

-- An optional multi-action target: survivors may admit overlapping actions.
def actions (ok : W → A → Prop) (b : Nat) :
    Game I (Option Y) A ((W → Nat) × Nat) where
  allowed := (reader C b).allowed
  update := (reader C b).update
  goal z a := ∀ w, z.1 w≤b → ok w a

theorem target [Inhabited A] (ok : W → A → Prop) (b m h : Nat)
    (U : Pool I) (permitted : Pool I → Prop) :
    (∃ S, sub S U ∧ permitted S ∧
      realizes (actions C ok b) (fun _ => 0,h) m S) ↔
    ∃ D, req (actions C ok b) m (fun _ => 0,h) U D ∧
      ∃ S, sub D S ∧ sub S U ∧ permitted S :=
  inverse _ _ _ _ _
end Blueprint


-- source: TwoResidues.lean

namespace Geometry
open ReadGame Panel Inverse Arrow Arrow.Trains
open scoped Classical
variable {n q : Nat} {B : List Nat} {s : List (Fin n)}

def faces (n q r z : Nat) (i : Fin n) :=
  if 2*i.val%q=r ∨ 2*i.val%q=z then 0 else 1
def doubleCover (s : List (Fin n)) (B : List Nat) (h : Nat) :=
  ∀ q ∈ B, ∀ r z, h<weight (faces n q r z) s

theorem singleClass (g : 3≤n) (c : basis n B) (x : World n) :
    ∃ q ∈ B, ∀ y, opposed (channel n) x y →
      ∃ r, ∀ i, (channel n).read i x=(channel n).read i y → 2*i.val%q=r := by
  obtain ⟨p,a,b,v⟩ := primitive g x.2.property
  obtain ⟨q,m,d⟩ := c.2 p a b
  refine ⟨q,m,?_⟩
  intro y e
  change x.1≠y.1 at e
  let ok (i : Fin n) := (channel n).read i x=(channel n).read i y
  have per (i j : Fin n) (u : ok i) (w : ok j) : q∣2*(j.val-i.val) := by
    by_cases k : j.val≤i.val
    · rw [Nat.sub_eq_zero_of_le k,Nat.mul_zero]
      exact Nat.dvd_zero _
    apply Nat.dvd_trans d
    apply v
    intro t
    change view n (fun j => j<n) x.2.val x.1 ⟨i.val,i.isLt⟩ =
      view n (fun j => j<n) y.2.val y.1 ⟨i.val,i.isLt⟩ at u
    change view n (fun j => j<n) x.2.val x.1 ⟨j.val,j.isLt⟩ =
      view n (fun j => j<n) y.2.val y.1 ⟨j.val,j.isLt⟩ at w
    cases ex : x.1 <;> cases ey : y.1
    · exact False.elim (e (ex.trans ey.symm))
    · rw [ex,ey] at u w
      let z := t+n+n-2*i.val
      have l := projection g y.2.property x.2.property i.val i.isLt
        (fun t h => congrFun u.symm ⟨t,h⟩) z
      have r := projection g y.2.property x.2.property j.val j.isLt
        (fun t h => congrFun w.symm ⟨t,h⟩) z
      have eq := r.symm.trans l
      rw [show z+2*j.val=(t+2*(j.val-i.val))+n+n by unfold z;omega,
        show z+2*i.val=t+n+n by unfold z;omega,x.2.property.cyc,x.2.property.cyc,
        x.2.property.cyc,x.2.property.cyc] at eq
      exact eq
    · rw [ex,ey] at u w
      have l := projection g x.2.property y.2.property i.val i.isLt
        (fun t v => congrFun u ⟨t,v⟩) (t+2*(j.val-i.val))
      have r := projection g x.2.property y.2.property j.val j.isLt
        (fun t v => congrFun w ⟨t,v⟩) t
      rw [show t+2*(j.val-i.val)+2*i.val=t+2*j.val by omega] at l
      exact l.trans r.symm
    exact False.elim (e (ex.trans ey.symm))
  by_cases any : ∃ i, ok i
  · obtain ⟨j,l⟩ := any
    exact ⟨2*j.val%q,fun i u => diffMod _ _ _ (per i j u l) (per j i l u)⟩
  exact ⟨0,fun i u => False.elim (any ⟨i,u⟩)⟩

-- Both opponents are constructed against one and the same central world.
theorem twoPhases (g : 3≤n) (a : 3≤q) (d : q∣n) :
    ∃ x : World n, ∀ r, ∃ y, opposed (channel n) x y ∧
      ∀ i : Fin n, 2*i.val%q=r → (channel n).read i x=(channel n).read i y := by
  have h := legalRegular a d
  refine ⟨⟨true,_,h⟩,?_⟩
  intro r
  have z := shifted (by omega : 0<n) h (n-r)
  refine ⟨⟨false,_,z⟩,(by decide : true≠false),?_⟩
  intro i k
  have eq := Nat.mod_add_div (2*i.val) q
  rw [k] at eq
  have b := Nat.le_of_dvd (by omega : 0<n) d
  have v := Nat.mod_lt (2*i.val) (by omega : 0<q)
  funext t
  change listen n (row n (regular q) true 0) i.val t.val =
    listen n (row n (Nine.Sep.skip (regular q) (n-r)) false 0) i.val t.val
  rw [tap g h true _ _ i.isLt,tap g z false _ _ i.isLt]
  change regular q (t.val+(n-i.val))=regular q (t.val+i.val+(n-r))
  rw [show t.val+i.val+(n-r)=t.val+(n-i.val)+(2*i.val/q)*q by
        rw [Nat.mul_comm (2*i.val/q)];omega, Nine.Sep.cycles (regularPeriod q)]

theorem weightLE {I : Type} {f k : I → Nat} (l : List I)
    (h : ∀ i, f i≤k i) : weight f l≤weight k l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i t ih => exact Nat.add_le_add (h i) ih

theorem equalFace (x y : World n) (s : List (Fin n)) :
    weight (outsideBoth (channel n) x y y) s = dist (channel n) x y s := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    rw [weight,dist,ih]
    simp [outsideBoth,miss]

theorem equivalence (g : 3≤n) (c : basis n B) {b h : Nat} (d : enough (channel n) s b h) :
    escape (channel n) s h ↔ doubleCover s B h := by
  constructor
  · intro v q m r z
    obtain ⟨x,f⟩ := twoPhases g (c.1 q m).1 (c.1 q m).2
    obtain ⟨y,u,k⟩ := f r
    obtain ⟨w,l,t⟩ := f z
    have low : h<weight (outsideBoth (channel n) x y w) s := by
      by_cases eq : y=w
      · subst w
        rw [equalFace]
        have := d x y u;omega
      exact v _ _ _ u l eq
    apply Nat.lt_of_lt_of_le low
    apply weightLE
    intro i
    unfold outsideBoth
    split
    · exact Nat.zero_le _
    rename_i no
    unfold faces
    split
    · rename_i e
      rcases e with e|e
      · exact False.elim (no (.inl (k i e)))
      exact False.elim (no (.inr (t i e)))
    omega
  intro v x y z a b' _
  obtain ⟨q,m,k⟩ := singleClass g c x
  obtain ⟨r,e⟩ := k y a
  obtain ⟨j,f⟩ := k z b'
  apply Nat.lt_of_lt_of_le (v q m r j)
  apply weightLE
  intro i
  unfold faces
  split
  · exact Nat.zero_le _
  rename_i no
  unfold outsideBoth
  split
  · rename_i p
    rcases p with p|p
    · exact False.elim (no (.inl (e i p)))
    exact False.elim (no (.inr (f i p)))
  omega
end Geometry


-- source: RingInverse.lean

namespace Geometry
open ReadGame Panel Arrow Arrow.Trains Inverse
open scoped Classical
variable {n : Nat} {B : List Nat} {s : List (Fin n)}

theorem realTask (g : 3≤n) : nontrivial (channel n) := by
  have h := legalRegular g (Nat.dvd_refl n)
  exact ⟨⟨true,_,h⟩,⟨false,_,h⟩,(by decide : true≠false)⟩

theorem notFull (g : 3≤n) (i : Fin n) : ¬fullAt (channel n) i := by
  intro full
  obtain ⟨x,h⟩ := twoPhases g g (Nat.dvd_refl n)
  obtain ⟨y,v,s⟩ := h (2*i.val%n)
  exact full x y v (s i rfl)

theorem noOpening (g : 3≤n) (s : List (Fin n)) (h : Nat) :
    ¬opening (channel n) s h := by
  have k : count s (fullAt (channel n))=0 := by
    induction s with
    | nil => rfl
    | cons i s ih => rw [cut (List.Perm.refl (i::s)),fail (notFull g i),ih]
  intro v
  have := v.1;omega

theorem fastBand (g : 3≤n) (c : basis n B) {b h : Nat} (p : 0<b) :
    can (channel n) s b h (3*b+h+1) ↔
      multi s B (2*b+h+1) ∧ doubleCover s B h := by
  rw [oneLess _ (noSlack g s) p,←residueIff g c]
  exact and_congr_right (equivalence g c)

theorem allDeadlines (g : 3≤n) (c : basis n B) (s : List (Fin n)) (h m : Nat) :
    can (channel n) s 1 h m ↔
      multi s B (h+3) ∧ ((h+4≤m ∧ doubleCover s B h) ∨ h+5≤m) := by
  rw [allOne _ (realTask g) (noSlack g s)]
  have k : enough (channel n) s 1 h ↔ multi s B (h+3) := by
    rw [residueIff g c,show 2*1+h+1=h+3 by omega]
  rw [←k]
  apply and_congr_right
  intro a
  simp only [equivalence g c a,noOpening g s h,and_false,false_or]

theorem installIff (g : 3≤n) (c : basis n B) (h m : Nat)
    (allow : List (Fin n) → Prop) :
    (∃ s, s.Nodup ∧ allow s ∧ can (channel n) s 1 h m) ↔
    ∃ s, s.Nodup ∧ allow s ∧ multi s B (h+3) ∧
      ((h+4≤m ∧ doubleCover s B h) ∨ h+5≤m) := by
  simp only [allDeadlines g c]

end Geometry


-- source: Trade.lean

namespace Geometry
open ReadGame Panel
open scoped Classical
variable {n : Nat}

theorem basis9 : basis 9 [3] := by
  constructor
  · intro i e
    simp at e;subst i;decide
  intro p a d
  have := Nat.le_of_dvd (by decide : 0<9) d
  refine ⟨3,by simp,?_⟩
  have v : ∀ i : Fin 10, 3≤i.val → i.val∣9 → 3∣i.val := by decide +kernel
  exact v ⟨p,by omega⟩ a d

theorem budgets3 (s : List (Fin n)) :
    weight (outside 3 0) s + weight (outside 3 1) s + weight (outside 3 2) s=2*s.length ∧
    weight (faces n 3 0 1) s + weight (faces n 3 0 2) s +
       weight (faces n 3 1 2) s=s.length := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i s ih =>
    simp only [weight,List.length_cons]
    have E (i : Fin n) : outside 3 0 i+outside 3 1 i+outside 3 2 i=2 ∧
        faces n 3 0 1 i+faces n 3 0 2 i+faces n 3 1 2 i=1 := by
      have := (show 2*i.val%3=0 ∨ 2*i.val%3=1 ∨ 2*i.val%3=2 by omega)
      rcases this with e|e|e <;> simp [outside,miss,faces,e]
    have := E i
    omega

theorem sizeFloor (s : List (Fin n)) (h : Nat) (a : multi s [3] (h+3)) :
    3*(h+3)≤2*s.length := by
  have k := (budgets3 s).1
  have e := a 3 (by simp)
  have := e 0;have := e 1;have := e 2
  omega

theorem fastFloor (s : List (Fin n)) (h : Nat) (a : doubleCover s [3] h) :
    3*(h+1)≤s.length := by
  have k := (budgets3 s).2
  have e := a 3 (by simp)
  have := e 0 1;have := e 0 2;have := e 1 2
  omega

def eight : List (Fin 9) := [0,1,2,3,4,5,6,7]
def nine : List (Fin 9) := 8::eight

-- Reduce unbounded residue names to three finite representatives.
theorem mod3 (s : List (Fin 9)) (h : Nat)
    (ok : ∀ r : Fin 3, h+3≤weight (outside 3 r.val) s) : multi s [3] (h+3) := by
  intro p m r
  simp at m;subst p
  apply Nat.le_trans (ok ⟨r%3,by omega⟩)
  apply weightLE
  intro j
  change miss (2*j.val%3) (r%3)≤miss (2*j.val%3) r
  unfold miss;split <;> split <;> omega

theorem fastNine : doubleCover nine [3] 2 := by
  have small : ∀ r z : Fin 3, 2<weight (faces 9 3 r.val z.val) nine := by decide +kernel
  intro q m r z
  simp at m;subst q
  apply Nat.lt_of_lt_of_le (small ⟨r%3,by omega⟩ ⟨z%3,by omega⟩)
  apply weightLE
  intro i
  change faces 9 3 (r%3) (z%3) i ≤ faces 9 3 r z i
  unfold faces;split <;> split <;> omega

-- Exact inverse frontier: all installation and time budgets.
theorem exchange (K m : Nat) :
    (∃ s : List (Fin 9), s.Nodup ∧ s.length≤K ∧ can (channel 9) s 1 2 m) ↔
      (8≤K ∧ 7≤m) ∨ (9≤K ∧ 6≤m) := by
  rw [installIff (by decide) basis9]
  constructor
  · rintro ⟨s,_,cap,v,r⟩
    have := sizeFloor s 2 v
    rcases r with ⟨a,k⟩|a
    · have := fastFloor s 2 k;omega
    omega
  rintro (⟨a,k⟩|⟨a,k⟩)
  · exact ⟨eight,by decide +kernel,a,mod3 eight 2 (by decide +kernel),.inr k⟩
  exact ⟨nine,by decide +kernel,a,mod3 nine 2 (by decide +kernel),.inl ⟨k,fastNine⟩⟩
end Geometry


-- source: Triad.lean

namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {i : I} {b h t : Nat}

def dispersed (s : List I) :=
  ∀ x y z, opposed C x y → z≠x → z≠y → ∀ i ∈ s,
    C.read i x=C.read i y → C.read i x≠C.read i z

theorem sameCondition (s : List I) : sparse C s 0 ↔ dispersed C s := by
  constructor
  · intro k x y z p e f j m r v
    obtain ⟨a,d,g⟩ := List.mem_iff_append.mp m
    have w := k _ _ _ p e f
    have q : s.Perm (j::(a++d)) := g.symm ▸ List.perm_middle
    have h : joint C x y z j=1 := if_pos ⟨r,v⟩
    rw [weightPerm _ q,weight,h] at w;omega
  intro k x y z p e f
  have v := k x y z p e f
  clear k
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    have a : joint C x y z i=0 := if_neg (fun h => v i (by simp) h.1 h.2)
    rw [weight,a,Nat.zero_add]
    exact ih (fun j m => v j (by simp [m]))

-- Three different symbols; weaker alternative counts all sites
-- separating the center even when the two rivals agree with each other.
def rainbow (x y z : W) (i : I) :=
  if C.read i y=C.read i z then 0 else outsideBoth C x y z i

def robust (s : List I) (b h : Nat) :=
  ∀ x y z, opposed C x y → opposed C x z → y≠z →
    h<weight (rainbow C x y z) s ∨ b+h<weight (outsideBoth C x y z) s

-- These disjuncts are alternative protections, not additive budgets.
structure State (s : List I) (l : W → Nat) (b h t : Nat) : Prop where
  sep : dispersed C s
  room : ready C s l b h
  time : safe C l b b t
  triple : ∀ x y z, opposed C x y → z≠x → z≠y → t ≤ l x+l y+l z
  crossing : ∀ x y u v, opposed C x y → opposed C u v → u≠x → u≠y → v≠x → v≠y →
    2*t ≤ l x+l y+l u+l v
  fan : ∀ x y z w, opposed C x y → opposed C x z → opposed C x w →
    y≠z → y≠w → z≠w → 2*t ≤ 2*l x+l y+l z+l w
  reserve : ∀ x y z, opposed C x y → opposed C x z → y≠z →
    h+t<weight (rainbow C x y z) s+l x+l y+l z ∨
    b+h+t<weight (outsideBoth C x y z) s+2*l x+l y+l z

theorem init (p : dispersed C s) (d : enough C s b h) (r : robust C s b h) :
    State C s (fun _ => 0) b h 0 := by
  refine ⟨p,?_,?_,?_,?_,?_,?_⟩
  · simpa [ready,opposed] using d
  · exact fun _ _ _ _ _ => Nat.zero_le _
  · simp
  · simp
  · simp
  simpa [robust] using r

theorem charges (d : dispersed C s) (m : i ∈ s) (a : Y)
    (x y z : W) (p : opposed C x y) (u : z≠x) (v : z≠y) :
    1 ≤ miss (C.read i x) a+miss (C.read i y) a+miss (C.read i z) a := by
  have j := d x y z p u v i m
  by_cases r : C.read i x=a
  · by_cases k : C.read i y=a
    · have e : C.read i z≠a := fun f => j (r.trans k.symm) (r.trans f.symm)
      unfold miss;rw [if_neg e];omega
    unfold miss;rw [if_neg k];omega
  unfold miss;rw [if_neg r];omega

theorem carry (v : State C s l b h t) (e : s.Perm (i::u)) (k : 0<h) :
    State C u l b (h-1) t := by
  refine ⟨fun x y z p a b j m => v.sep x y z p a b j (e.mem_iff.mpr (by simp [m])),
    discard C e v.room k,v.time,v.triple,v.crossing,v.fan,?_⟩
  intro x y z g f ne
  have r := v.reserve x y z g f ne
  rw [weightPerm _ e,weightPerm (outsideBoth C x y z) e,weight,weight] at r
  have a : outsideBoth C x y z i≤1 := by unfold outsideBoth;split <;> omega
  have c : rainbow C x y z i≤1 := by unfold rainbow;split <;> omega
  omega

theorem update (v : State C s l b h t) (e : s.Perm (i::u))
    (k : permitted C l b b t i) (r : Y) : State C u (bump C l i r) b h (t+1) := by
  have mem := e.mem_iff.mpr (List.mem_cons_self ..)
  have cost := charges C v.sep mem r
  refine ⟨fun x y z p a b j m => v.sep x y z p a b j (e.mem_iff.mpr (by simp [m])),
    shift C e v.room r,spend C v.time k r,?_,?_,?_,?_⟩
  · intro x y z g a d
    have := v.triple x y z g a d
    have := cost x y z g a d
    unfold bump;omega
  · intro x y z w a c l f n m
    have := v.crossing x y z w a c l f n m
    have := cost x y z a l f
    have := cost x y w a n m
    have := cost z w x c (Ne.symm l) (Ne.symm n)
    have := cost z w y c (Ne.symm f) (Ne.symm m)
    unfold bump;omega
  · intro x y z w p q a yz yw zw
    have := v.fan x y z w p q a yz yw zw
    have := cost x y z p (fun j => q (congrArg C.value j.symm)) (Ne.symm yz)
    have := cost x y w p (fun j => a (congrArg C.value j.symm)) (Ne.symm yw)
    have := cost x z w q (fun j => a (congrArg C.value j.symm)) (Ne.symm zw)
    unfold bump;omega
  intro x y z p q ne
  have main := v.reserve x y z p q ne
  rw [weightPerm _ e,weightPerm (outsideBoth C x y z) e,weight,weight] at main
  have base := cost x y z p (fun j => q (congrArg C.value j.symm)) (Ne.symm ne)
  have a : 1+rainbow C x y z i≤miss (C.read i x) r+miss (C.read i y) r+miss (C.read i z) r := by
    unfold rainbow outsideBoth
    split
    · omega
    · rename_i yz
      split
      · omega
      · rename_i nx
        exact moreLoss r (fun j => nx (.inl j)) (fun j => nx (.inr j)) yz
  have c : 1+outsideBoth C x y z i≤
      2*miss (C.read i x) r+miss (C.read i y) r+miss (C.read i z) r := by
    unfold outsideBoth
    split
    · omega
    · rename_i nx
      have := twoLoss r (show C.read i x≠C.read i y from fun j => nx (.inl j))
      have := twoLoss r (show C.read i x≠C.read i z from fun j => nx (.inr j))
      omega
  unfold bump;omega
end Triangular


-- source: Star.lean

namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h t m : Nat} {x y z f g : W}

theorem touch (v : State C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (w : urgent C l b b t f g) :
    f=x ∨ f=y ∨ g=x ∨ g=y := by
  by_cases a : f=x
  · exact .inl a
  by_cases d : f=y
  · exact .inr (.inl d)
  by_cases c : g=x
  · exact .inr (.inr (.inl c))
  by_cases e : g=y
  · exact .inr (.inr (.inr e))
  have := v.crossing _ _ _ _ u.1 w.1 a d c e
  have := u.2.2.2
  have := w.2.2.2
  omega

theorem forcedCosts (v : State C s l b h t)
    (u : urgent C l b b t x y) (w : urgent C l b b t x z) (d : y≠z) :
    l y=b ∧ l z=b ∧ t=2*b+l x := by
  have := v.triple x y z u.1 (fun e => w.1 (congrArg C.value e.symm)) (Ne.symm d)
  have := u.2
  have := w.2
  omega

theorem chooseBoth (v : State C s l b h t) (pos : 0<b)
    (u : urgent C l b b t x y) (w : urgent C l b b t x z) (d : y≠z) :
    ∃ i ∈ s, permitted C l b b t i := by
  classical
  have costs := forcedCosts C v u w d
  have room := v.reserve x y z u.1 w.1 d
  have lx := u.2.1
  have sub : weight (rainbow C x y z) s≤weight (outsideBoth C x y z) s := by
    apply Geometry.weightLE
    intro i
    unfold rainbow;split <;> omega
  have ok : 0<weight (outsideBoth C x y z) s := by omega
  have get : ∃ i ∈ s, C.read i x≠C.read i y ∧ C.read i x≠C.read i z := by
    have aux (r : List I) (e : 0<weight (outsideBoth C x y z) r) :
        ∃ i ∈ r, C.read i x≠C.read i y ∧ C.read i x≠C.read i z := by
      induction r with
      | nil => simp [weight] at e
      | cons j t ih =>
        rw [weight] at e
        by_cases a : C.read j x=C.read j y ∨ C.read j x=C.read j z
        · have f : outsideBoth C x y z j=0 := if_pos a
          obtain ⟨i,m,k⟩ := ih (by omega)
          exact ⟨i,List.mem_cons_of_mem _ m,k⟩
        exact ⟨j,by simp,fun l => a (.inl l),fun l => a (.inr l)⟩
    exact aux s ok
  obtain ⟨i,m,k,r⟩ := get
  have edges (a) (j : urgent C l b b t x a) : C.read i x≠C.read i a := by
    by_cases e : y=a
    · rwa [←e]
    by_cases n : z=a
    · rwa [←n]
    have := v.fan x y z a u.1 w.1 j.1 d e n
    have := j.2.2.1;omega
  refine ⟨i,m,?_⟩
  intro a c j
  have left := touch C v pos u j
  have right := touch C v pos w j
  by_cases e : a=x
  · subst a;exact edges c j
  by_cases n : c=x
  · subst c;exact Ne.symm (edges a (reverseUrgent C j))
  have bad := j.1
  unfold opposed at bad
  have same := otherLabel C u.1 w.1
  rcases left with f|f|f|f <;> rcases right with g|g|g|g <;>
    first | contradiction | (simp_all only [ne_eq,not_true_eq_false])
  
theorem selectSite (v : State C s l b h t) (pos : 0<b) (pending : ¬close C b l) :
    ∃ i ∈ s, permitted C l b b t i := by
  classical
  by_cases e : ∃ x y, urgent C l b b t x y
  · obtain ⟨x,y,k⟩ := e
    by_cases a : ∃ z, urgent C l b b t x z ∧ y≠z
    · obtain ⟨z,u,d⟩ := a
      exact chooseBoth C v pos k u d
    by_cases o : ∃ z, urgent C l b b t y z ∧ x≠z
    · obtain ⟨z,u,d⟩ := o
      exact chooseBoth C v pos (reverseUrgent C k) u d
    obtain ⟨i,m,r⟩ := splitSite C v.room x y k.1 k.2.1 k.2.2.1
    have j (z) (f : urgent C l b b t x z) : C.read i x≠C.read i z := by
      have : y=z := Classical.byContradiction (fun l => a ⟨z,f,l⟩)
      rwa [←this]
    have b' (z) (f : urgent C l b b t y z) : C.read i y≠C.read i z := by
      have : x=z := Classical.byContradiction (fun l => o ⟨z,f,l⟩)
      rw [←this];exact Ne.symm r
    refine ⟨i,m,?_⟩
    intro f g u
    rcases touch C v pos k u with rfl|rfl|rfl|rfl
    · exact j _ u
    · exact b' _ u
    · exact Ne.symm (j _ (reverseUrgent C u))
    exact Ne.symm (b' _ (reverseUrgent C u))
  obtain ⟨i,m⟩ := anySite C v.room pending
  exact ⟨i,m,fun x y k => False.elim (e ⟨x,y,k⟩)⟩

theorem finish (v : State C s l b h t) (pos : 0<b) (time : 3*b+h+1≤m+t) :
    win C b m s l h := by
  classical
  induction m generalizing t s l h with
  | zero => exact spent C v.time (by omega)
  | succ m ih =>
    rw [win]
    by_cases pending : close C b l
    · exact .inl pending
    obtain ⟨i,u,w⟩ := selectSite C v pos pending
    obtain ⟨a,g,rfl⟩ := List.mem_iff_append.mp u
    have e : (a++i::g).Perm (i::(a++g)) := List.perm_middle
    exact .inr ⟨i,_,e,fun r => ih (update C v e w r) (by omega),
      fun k => ih (carry C v e k) (by omega)⟩
end Triangular


-- source: ExactCost.lean

namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h m : Nat}

-- Attack the deadline, not soundness. Preserve two challengers as long
-- as possible. If the center differs from both, either erase the site,
-- or answer as both challengers and spend a lie against the center.
theorem counter (x y z : W) (a : opposed C x y) (e : opposed C x z)
    (w : win C b m s l h) (live : l x≤b) (notYet : l y+l z≤2*b+1)
    (red : weight (rainbow C x y z) s≤h)
    (blue : weight (outsideBoth C x y z) s+l x≤b+h) :
    3*b+h+2≤m+l x+l y+l z := by
  induction m generalizing s l h with
  | zero =>
    have u : l y>b := Nat.lt_of_not_ge fun j => a (w x y live j)
    have v : l z>b := Nat.lt_of_not_ge fun j => e (w x z live j)
    omega
  | succ m ih =>
    by_cases stop : l y+l z=2*b+1
    · by_cases u : l y≤b
      · have := (noConfusion C w x y a live u).2;omega
      have := (noConfusion C w x z e live (by omega)).2;omega
    rw [win] at w
    rcases w with p|⟨i,t,g,k,r⟩
    · have u : l y>b := Nat.lt_of_not_ge fun j => a (p x y live j)
      have v : l z>b := Nat.lt_of_not_ge fun j => e (p x z live j)
      omega
    rw [weightPerm _ g,weight] at red blue
    by_cases same : C.read i x=C.read i y ∨ C.read i x=C.read i z
    · have bound : bump C l i (C.read i x) y + bump C l i (C.read i x) z ≤ l y+l z+1 := by
        unfold bump miss
        rcases same with q|q <;> simp only [q, ↓reduceIte] <;> split <;> omega
      have stay : bump C l i (C.read i x) x=l x := by simp [bump,miss]
      have := ih (k (C.read i x)) (by omega) (by omega) (by omega) (by omega)
      omega
    have d : outsideBoth C x y z i=1 := if_neg same
    by_cases u : C.read i y=C.read i z ∧ l x<b
    · have uy : bump C l i (C.read i y) y=l y := by simp [bump,miss]
      have uz : bump C l i (C.read i y) z=l z := by simp [bump,miss,u.1]
      have ux : bump C l i (C.read i y) x=l x+1 := by
        simp [bump,miss,show C.read i x≠C.read i y from fun p => same (.inl p)]
      have := ih (k (C.read i y)) (by omega) (by omega) (by omega) (by omega)
      omega
    by_cases p : C.read i y=C.read i z
    · have kx : ¬l x<b := fun j => u ⟨p,j⟩
      have eq : l x=b := by omega
      have sub (u : List I) : weight (rainbow C x y z) u ≤ weight (outsideBoth C x y z) u := by
        apply Geometry.weightLE
        intro j; unfold rainbow;split <;> omega
      have := sub t
      have := ih (r (by omega)) live notYet (by omega) (by omega)
      omega
    have : rainbow C x y z i=1 := by rw [rainbow,if_neg p,d]
    have := ih (r (by omega)) live notYet (by omega) (by omega)
    omega

theorem forced (w : can C s b h (3*b+h+1)) : robust C s b h := by
  intro x y z a e _
  by_cases v : h<weight (rainbow C x y z) s
  · exact .inl v
  right
  apply Nat.lt_of_not_ge
  intro no
  have := counter C x y z a e w (Nat.zero_le _) (by simp) (by omega) (by simpa)
  omega

theorem exactCost (v : sparse C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧ robust C s b h :=
  ⟨fun w => ⟨necessity C w,forced C w⟩,fun k =>
     finish C (init C ((sameCondition C s).mp v) k.1 k.2) pos (by omega)⟩

theorem endpoint (v : sparse C s 0) (pos : 0<b) (d : enough C s b h) :
    (can C s b h (3*b+h+2) ∧ ¬can C s b h (3*b+h+1)) ↔ ¬robust C s b h := by
  have w : can C s b h (3*b+h+2) := (tripleLaw C v (by omega)).mpr d
  rw [exactCost C v pos]
  simp [w,d]
end Triangular


-- source: Distances.lean

namespace Triangular
open ReadGame Panel Inverse
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h : Nat}

theorem threeDistances (v : dispersed C s) (x y z : W)
    (p : opposed C x y) (q : opposed C x z) (e : y≠z) :
    weight (outsideBoth C x y z) s+s.length=dist C x y s+dist C x z s ∧
    weight (rainbow C x y z) s+2*s.length=dist C x y s+dist C x z s+dist C y z s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i t ih =>
    have a := ih (fun x y z u r w j m => v x y z u r w j (by simp [m]))
    have r := v x y z p (fun j => q (congrArg C.value j.symm)) (Ne.symm e) i (by simp)
    have d : outsideBoth C x y z i+1=miss (C.read i x) (C.read i y)+miss (C.read i x) (C.read i z) ∧
        rainbow C x y z i+2=miss (C.read i x) (C.read i y)+miss (C.read i x) (C.read i z)+
          miss (C.read i y) (C.read i z) := by
      by_cases o : C.read i x=C.read i y
      · have u := r o
        simp [rainbow,outsideBoth,miss,←o,u]
      by_cases g : C.read i x=C.read i z
      · simp [rainbow,outsideBoth,miss,←g,o,Ne.symm o]
      by_cases k : C.read i y=C.read i z
      · simp [rainbow,outsideBoth,miss,o,g,k]
      simp [rainbow,outsideBoth,miss,o,g,k]
    rw [weight,weight,dist,dist,dist,List.length_cons]
    omega

def spectral (s : List I) (b h : Nat) :=
  ∀ x y z, opposed C x y → opposed C x z → y≠z →
    2*s.length+h < dist C x y s+dist C x z s+dist C y z s ∨
    s.length+b+h < dist C x y s+dist C x z s

theorem reduction (v : dispersed C s) (b h : Nat) :
    robust C s b h ↔ spectral C s b h := by
  constructor
  · intro r x y z p q e
    have := threeDistances C v x y z p q e
    have := r x y z p q e
    omega
  intro r x y z p q e
  have := threeDistances C v x y z p q e
  have := r x y z p q e
  omega

theorem deadlineIff (v : sparse C s 0) (pos : 0<b) (h : Nat) :
    can C s b h (3*b+h+1) ↔ enough C s b h ∧ spectral C s b h := by
  rw [exactCost C v pos,reduction C ((sameCondition C s).mp v)]

-- Inverse theorem for an arbitrary placement constraint. The separation
-- premises are checked on the selected set, not on some discarded menu.
theorem synthesize (allowed : List I → Prop) (pos : 0<b) (h : Nat)
    (clean : ∀ s, allowed s → sparse C s 0) :
    (∃ s, allowed s ∧ can C s b h (3*b+h+1)) ↔
    ∃ s, allowed s ∧ enough C s b h ∧ spectral C s b h := by
  constructor
  · rintro ⟨u,v,k⟩
    exact ⟨u,v,(deadlineIff C (clean u v) pos h).mp k⟩
  rintro ⟨u,v,k⟩
  exact ⟨u,v,(deadlineIff C (clean u v) pos h).mpr k⟩
end Triangular


-- source: Frontier.lean

namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I}

theorem cleanFirst (h : Nat) (v : h<count s (fullAt C)) : can C s 0 h (h+1) := by
  apply meet C (fullAt C) s h v
  intro i _ f r x y a b
  apply Classical.byContradiction
  intro k
  have e := triangle (C.read i x) (C.read i y) r
  have d : miss (C.read i x) (C.read i y)=1 := if_neg (f x y k)
  unfold bump at a b
  omega

theorem allClean (ne : nontrivial C) (v : thin C s 0) (h m : Nat) :
    can C s 0 h m ↔ enough C s 0 h ∧
      ((h+1≤m ∧ h<count s (fullAt C)) ∨ h+2≤m) := by
  constructor
  · intro w
    refine ⟨necessity C w,?_⟩
    have lo : 0+h<m := by
      obtain ⟨x,y,e⟩ := ne
      have := (noConfusion C w x y e (Nat.zero_le _) (Nat.zero_le _)).2;omega
    by_cases a : 2*0+h+1=m
    · left
      exact ⟨by omega,fullNecessary C ne (by rwa [a])⟩
    exact .inr (by omega)
  rintro ⟨d,⟨a,k⟩|e⟩
  · exact mono C s 0 h _ _ (cleanFirst C h k) a
  exact (budgetIff C v (by omega)).mpr d

-- Compile exact thresholds to a constrained installation problem.
-- The predicate may encode wiring, placement, cost or exclusions;
-- it is applied before the first reply.
theorem inverseOne (ne : nontrivial C) (h m : Nat)
    (allowed : List I → Prop) (cert : ∀ u, allowed u → thin C u 0) :
    (∃ u, allowed u ∧ can C u 1 h m) ↔
      ∃ u, allowed u ∧ enough C u 1 h ∧
        ((h+3≤m ∧ opening C u h) ∨ (h+4≤m ∧ escape C u h) ∨ h+5≤m) := by
  constructor
  · rintro ⟨u,f,k⟩
    exact ⟨u,f,(allOne C ne (cert u f) h m).mp k⟩
  rintro ⟨u,f,k⟩
  exact ⟨u,f,(allOne C ne (cert u f) h m).mpr k⟩
end Inverse

namespace Examples
open ReadGame Inverse Panel
-- Three classes of questions, each returning the equality partition
-- of one pair of worlds and its singleton complement.
inductive W where
  | x | y | z
  deriving DecidableEq
open W
def table : System W W Bool where
  value a := decide (a=x)
  read i a := decide (i=a)
def hard : List W := [x,y,y,z,z]
def easy : List W := [x,x,y,y,z,z]

theorem mixed (s : List W) : sparse table s 0 := by
  apply (Triangular.sameCondition ..).mpr
  intro a b c u e f i _ g r
  have all : ∀ a b c i : W, a≠b → c≠a → c≠b →
      table.read i a=table.read i b → table.read i a≠table.read i c := by
    intro a b c i
    cases a <;> cases b <;> cases c <;> cases i <;> decide
  exact all a b c i (fun q => u (congrArg table.value q)) e f g r

theorem weaker : sparse table hard 0 ∧ ¬thin table hard 0 := by
  refine ⟨mixed _,?_⟩
  intro v
  have p := unpack table v y z rfl (by decide) x (by decide)
  exact p rfl

theorem passDistance (s : List W) (v : s=hard ∨ s=easy) : enough table s 1 0 := by
  intro a b e
  rcases v with rfl|rfl <;> cases a <;> cases b <;>
    first | exact False.elim (e rfl) | decide

theorem hardFive : can table hard 1 0 5 ∧ ¬can table hard 1 0 4 := by
  apply (Triangular.endpoint table (mixed hard) (by decide : 0<1)
    (passDistance hard (.inl rfl))).mpr
  intro w
  have a := w x y z (by decide : table.value x≠table.value y)
    (by decide : table.value x≠table.value z) (by decide)
  exact (by decide +kernel : ¬(0<weight (Triangular.rainbow table x y z) hard ∨
     1+0<weight (outsideBoth table x y z) hard)) a

theorem easyFour : can table easy 1 0 4 := by
  apply (Triangular.exactCost table (mixed easy) (by decide : 0<1) 0).mpr
  refine ⟨passDistance easy (.inr rfl),?_⟩
  intro a b c p q r
  cases a <;> cases b <;> cases c <;>
    first | exact False.elim (p rfl) | exact False.elim (q rfl) | contradiction | decide +kernel
end Examples


-- source: Reduction.lean

namespace Reduction
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
abbrev Word (I Y : Type) := I → Option Y
abbrev Catalog (W I Y : Type) := W → Word I Y → Prop

-- Cost of one location for a fixed answer sheet.
def err (x : W) (v : Word I Y) (j : I) :=
  match v j with
  | none => 0
  | some a => miss (C.read j x) a
def hole (v : Word I Y) (j : I) : Nat := if (v j).isSome then 0 else 1

def expand (b h : Nat) (s : List I) (l : W → Nat) : Catalog W I Y :=
  fun x v => l x + weight (err C x v) s ≤ b ∧ weight (hole v) s ≤ h

-- A clean deterministic lookup on complete words, with no damage budget
-- in the recursion. Repeated lookups would return the same symbol.
def slice (D : Catalog W I Y) (i : I) (r : Option Y) : Catalog W I Y :=
  fun w v => D w v ∧ v i=r
def uniform (D : Catalog W I Y) :=
  ∀ x y v w, D x v → D y w → C.value x=C.value y
def lookup : Nat → List I → Catalog W I Y → Prop
  | 0,_,D => uniform C D
  | m+1,s,D => uniform C D ∨
    ∃ i u, s.Perm (i::u) ∧ ∀ r, lookup m u (slice D i r)

def projects (b h : Nat) (s : List I) (l : W → Nat) (D : Catalog W I Y) :=
  ∀ x v, (∃ w, D x w ∧ ∀ i ∈ s, w i=v i) ↔ expand C b h s l x v

variable {D : Catalog W I Y} {s u : List I} {i : I} {l : W → Nat} {b h m : Nat}

theorem agree {v w : Word I Y} (x : W) (a : ∀ i ∈ s, w i=v i) :
    weight (err C x w) s=weight (err C x v) s ∧ weight (hole w) s=weight (hole v) s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons j t ih =>
    have r := a j (by simp)
    have e : err C x w j=err C x v j := by unfold err;rw [r]
    have f : hole w j=hole v j := by unfold hole;rw [r]
    obtain ⟨k,z⟩ := ih (fun i m => a i (by simp [m]))
    simp only [weight,e,f,k,z,and_self]

theorem start (b h : Nat) (s : List I) (l : W → Nat) :
    projects C b h s l (expand C b h s l) := by
  intro x v
  constructor
  · rintro ⟨w,k,p⟩
    obtain ⟨a,t⟩ := agree C x p
    unfold expand at k ⊢
    rwa [a,t] at k
  exact fun r => ⟨v,r,fun _ _ => rfl⟩

theorem existsWord (r : projects C b h s l D) (x : W) :
    (∃ v, D x v) ↔ l x≤b := by
  constructor
  · rintro ⟨w,k⟩
    have a := ((r x w).mp ⟨_,k,fun _ _ => rfl⟩).1
    omega
  intro a
  let v := fun i => some (C.read i x)
  have truth (t : List I) : weight (err C x v) t=0 ∧ weight (hole v) t=0 := by
    induction t with
    | nil => exact ⟨rfl,rfl⟩
    | cons i t ih =>
      rw [weight,weight,ih.1,ih.2]
      simp [err,miss,hole,v]
  obtain ⟨w,k,_⟩ := (r x v).mpr (by simp [expand,(truth s).1,(truth s).2,a])
  exact ⟨w,k⟩

theorem terminal (r : projects C b h s l D) :
    uniform C D ↔ close C b l := by
  constructor
  · intro f x y hx hy
    obtain ⟨w,p⟩ := (existsWord C r x).mpr hx
    obtain ⟨z,q⟩ := (existsWord C r y).mpr hy
    exact f x y w z p q
  exact fun k x y v w a e => k x y ((existsWord C r x).mp ⟨_,a⟩)
    ((existsWord C r y).mp ⟨_,e⟩)

theorem update (r : projects C b h s l D) (nd : s.Nodup) (p : s.Perm (i::u))
    (a : Option Y) (valid : a=none → 0<h) :
    projects C b (if a.isSome then h else h-1) u
      (match a with | none => l | some y => bump C l i y) (slice D i a) := by
  classical
  intro x v
  let w := fun j => if j=i then a else v j
  have hd : w i=a := if_pos rfl
  have eq : ∀ j ∈ u, w j=v j := by
    intro j m
    exact if_neg (by rintro rfl;exact (List.nodup_cons.mp (p.nodup_iff.mp nd)).1 m)
  have co : (∃ z, slice D i a x z ∧ ∀ j ∈ u, z j=v j) ↔
      ∃ z, D x z ∧ ∀ j ∈ s, z j=w j := by
    constructor
    · rintro ⟨z,⟨k,e⟩,f⟩
      refine ⟨z,k,?_⟩
      intro j m
      rcases List.mem_cons.mp (p.mem_iff.mp m) with rfl|m
      · exact e.trans hd.symm
      exact (f j m).trans (eq j m).symm
    rintro ⟨z,k,f⟩
    exact ⟨z,⟨k,(f i (p.mem_iff.mpr (by simp))).trans hd⟩,
      fun j m => (f j (p.mem_iff.mpr (by simp [m]))).trans (eq j m)⟩
  rw [co,r]
  obtain ⟨a1,a2⟩ := agree C x eq
  unfold expand
  rw [weightPerm _ p,weightPerm (hole w) p,weight,weight,a1,a2]
  cases a with
  | none =>
    have := valid rfl
    have k : err C x w i=0 := by simp [err,hd]
    have j : hole w i=1 := by simp [hole,hd]
    rw [k,j];simp;omega
  | some y =>
    have k : err C x w i=miss (C.read i x) y := by simp [err,hd]
    have j : hole w i=0 := by simp [hole,hd]
    rw [k,j];simp [bump];omega

theorem emptyErase (r : projects C b 0 s l D) (p : s.Perm (i::u)) (m : Nat) :
    lookup C m u (slice D i none) := by
  have z : uniform C (slice D i none) := by
    rintro x y v w ⟨a,e⟩ _
    have k := ((r x v).mp ⟨_,a,fun _ _ => rfl⟩).2
    rw [weightPerm _ p,weight] at k
    have : hole v i=1 := by simp [hole,e]
    omega
  cases m with
  | zero => exact z
  | succ _ => exact .inl z

theorem preservation (r : projects C b h s l D) (nd : s.Nodup) (m : Nat) :
    lookup C m s D ↔ win C b m s l h := by
  induction m generalizing s l h D with
  | zero => exact terminal C r
  | succ m ih =>
    rw [lookup,win,terminal C r]
    apply or_congr_right
    constructor
    · rintro ⟨i,u,p,f⟩
      have nt := (List.nodup_cons.mp (p.nodup_iff.mp nd)).2
      exact ⟨i,u,p,fun y => (ih (update C r nd p (some y) (fun k => Option.noConfusion k)) nt).mp (f _),
        fun h => (ih (update C r nd p none (fun _ => h)) nt).mp (f _)⟩
    rintro ⟨i,u,p,f,g⟩
    have nt := (List.nodup_cons.mp (p.nodup_iff.mp nd)).2
    refine ⟨i,u,p,?_⟩
    rintro (_|y)
    · by_cases a : 0<h
      · exact (ih (update C r nd p none (fun _ => a)) nt).mpr (g a)
      rw [show h=0 by omega] at r
      exact emptyErase C r p m
    exact (ih (update C r nd p (some y) (fun k => Option.noConfusion k)) nt).mpr (f y)

theorem toDFEP (s : List I) (nd : s.Nodup) (b h m : Nat) :
    can C s b h m ↔ lookup C m s (expand C b h s (fun _ => 0)) :=
  (preservation C (start C b h s (fun _ => 0)) nd m).symm
end Reduction


-- source: Rivals.lean

namespace Depth
open ReadGame Inverse Panel Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {i : I} {x y : W} {T : List W}

def peers (x y : W) (T : List W) :=
  (y::T).Nodup ∧ ∀ z ∈ y::T, opposed C x z

def away (x y : W) (T : List W) (i : I) :=
  ∀ z ∈ y::T, C.read i x≠C.read i z
def mixed (x y : W) (T : List W) (i : I) :=
  away C x y T i ∧ ¬∀ z ∈ y::T, C.read i z=C.read i y

-- T denotes the tail. Its length is one less than the number of rivals.
-- The k=0 case is the full static distance condition.
def stars (s : List I) (b h r : Nat) :=
  ∀ x y T, peers C x y T → T.length*r≤b →
    h+b<count s (mixed C x y T)+T.length*r ∨
    h+2*b<count s (away C x y T)+T.length*r

omit [DecidableEq Y] in
theorem singletons {b h r : Nat} (v : stars C s b h r) :
    ∀ x y, opposed C x y → h+2*b<count s (away C x y []) := by
  intro x y p
  have u := v x y [] ⟨by simp,by simp [p]⟩ (by simp)
  have zero (a : List I) : count a (mixed C x y [])=0 := by
    induction a with
    | nil => rfl
    | cons j l ih =>
      have f : ¬mixed C x y [] j := fun e => e.2 (by simp)
      rw [cut (List.Perm.refl (j::l)),fail f,ih]
  simpa [zero] using u

theorem supports {b h r : Nat} (v : stars C s b h r) : enough C s b h := by
  intro x y p
  have f (u : List I) : count u (away C x y [])=dist C x y u := by
    induction u with
    | nil => rfl
    | cons j u ih =>
      rw [cut (List.Perm.refl (j::u)),ih,dist]
      by_cases e : C.read j x=C.read j y
      · have z : ¬away C x y [] j := fun g => g _ (by simp) e
        rw [fail z,miss,if_pos e]
      have z : away C x y [] j := by simp [away,e]
      rw [hit z,miss,if_neg e]
  have := singletons C v x y p
  rw [f] at this;omega

def total (l : W → Nat) (y : W) (T : List W) := l y + weight l T
def charge (i : I) (a : Y) (z : W) := miss (C.read i z) a

theorem updateTotal (l : W → Nat) (i : I) (a : Y) (y : W) (T : List W) :
    total (bump C l i a) y T=total l y T+total (charge C i a) y T := by
  have u : weight (bump C l i a) T=weight l T+weight (charge C i a) T := by
    induction T with
    | nil => rfl
    | cons z t ih =>
      rw [weight,weight,weight,ih]
      have w : bump C l i a z=l z+charge C i a z := rfl
      omega
  unfold total
  rw [u]
  have w : bump C l i a y=l y+charge C i a y := rfl
  omega

theorem constant (l : W → Nat) (T : List W) (v : Nat) (h : ∀ z ∈ T, l z=v) :
    weight l T=T.length*v := by
  induction T with
  | nil => simp [weight]
  | cons z t ih =>
    rw [weight,h _ (by simp),ih (fun w a => h _ (by simp [a])),List.length_cons,Nat.succ_mul]
    omega

theorem survives (l : W → Nat) (b : Nat)
    (u : total l y T<(T.length+1)*(b+1)) : ∃ z ∈ y::T, l z≤b := by
  classical
  apply Classical.byContradiction
  intro no
  have all (z) (e : z ∈ y::T) : b+1≤l z := Nat.lt_of_not_ge fun g => no ⟨z,e,g⟩
  have lo (q : List W) (a : ∀ z ∈ q, b+1≤l z) : q.length*(b+1)≤weight l q := by
    induction q with
    | nil => simp
    | cons j q ih =>
      have := a j (by simp)
      have := ih (fun z h => a _ (by simp [h]))
      rw [List.length_cons,Nat.succ_mul,weight];omega
  exact Nat.not_lt_of_ge (lo (y::T) all) u

theorem zeroCharge (a : Y) (u : ∀ z ∈ y::T, C.read i z=a) : total (charge C i a) y T=0 := by
  have e := constant (charge C i a) (y::T) 0 (fun z h => by simp [charge,miss,u z h])
  simpa only [Nat.mul_zero] using e

theorem hitCharge (a : Y) (u : ∃ z ∈ y::T, C.read i z=a) :
    total (charge C i a) y T≤T.length := by
  have bound (z : W) : charge C i a z≤1 := by unfold charge miss;split <;> omega
  have atMostOne (p : List W) : weight (charge C i a) p≤p.length := by
    induction p with
    | nil => exact Nat.le_refl _
    | cons j t ih => rw [weight,List.length_cons];have := bound j;omega
  obtain ⟨z,e,r⟩ := u
  obtain ⟨p,t,f⟩ := List.mem_iff_append.mp e
  have d : (y::T).Perm (z::(p++t)) := f.symm ▸ List.perm_middle
  have k := d.length_eq
  rw [List.length_cons,List.length_cons] at k
  change weight _ (y::T)≤_
  rw [weightPerm _ d,weight,show charge C i a z=0 by simp [charge,miss,r]]
  have := atMostOne (p++t);omega

theorem fullCharge (a : Y) (u : ∀ z ∈ y::T, C.read i z≠a) :
    total (charge C i a) y T=T.length+1 := by
  have e := constant (charge C i a) (y::T) 1 (fun z h => by simp [charge,miss,u z h])
  simpa only [Nat.mul_one] using e

theorem soloCharge (v : dispersed C s) (m : i ∈ s) (p : peers C x y T) :
    T.length≤total (charge C i (C.read i x)) y T := by
  classical
  by_cases e : away C x y T i
  · rw [fullCharge C _ (fun z h => Ne.symm (e z h))];omega
  have : ∃ z ∈ y::T, C.read i x=C.read i z := by
    apply Classical.byContradiction
    intro f;exact e fun z h eq => f ⟨z,h,eq⟩
  obtain ⟨z,h,eq⟩ := this
  obtain ⟨a,b,r⟩ := List.mem_iff_append.mp h
  have d : (y::T).Perm (z::(a++b)) := r.symm ▸ List.perm_middle
  have k := d.length_eq
  rw [List.length_cons,List.length_cons] at k
  have w := (List.nodup_cons.mp (d.nodup_iff.mp p.1)).1
  have lo : weight (charge C i (C.read i x)) (a++b)=(a++b).length*1 := by
    apply constant
    intro j l
    have o := p.2 j (d.mem_iff.mpr (List.mem_cons_of_mem _ l))
    have f := v x z j (p.2 _ h) (fun c => o (congrArg C.value c.symm))
      (by rintro rfl;contradiction) i m eq
    exact if_neg (Ne.symm f)
  change _≤weight _ (y::T)
  rw [weightPerm _ d,weight,lo];omega
end Depth


-- source: TailLower.lean

namespace Depth
open ReadGame Inverse Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h r m t o : Nat} {x y : W} {T : List W}

-- t counts center-truth replies, o the subset of those on outside tests.
-- l x counts the center lies spent on unanimous challenger replies.
theorem sustain {k : Nat} (u : t≤b+r+1) (v : o+k*r≤b) :
    k*t+o<(k+1)*(b+1) := by
  have e := Nat.mul_le_mul_left k u
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at e
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one];omega

theorem stalled (p : peers C x y T) (w : win C b m s l h)
    (clock : m+t+l x=2*b+h+1+r) (live : l x≤b)
    (age : t≤b+r+1) (spent : o+T.length*r≤b)
    (mass : total l y T≤T.length*t+o)
    (a : count s (mixed C x y T)+o+T.length*r≤h+b)
    (d : count s (away C x y T)+o+T.length*r+l x≤h+2*b) :
    False := by
  classical
  induction m generalizing s l h o t with
  | zero =>
    obtain ⟨j,q,u⟩ := survives l b (Nat.lt_of_le_of_lt mass (sustain age spent))
    exact p.2 j q (w _ _ live u)
  | succ m ih =>
    obtain ⟨j,q,u⟩ := survives l b (Nat.lt_of_le_of_lt mass (sustain age spent))
    have bound := (noConfusion C w x j (p.2 j q) live u).2
    have step : t+1≤b+r+1 := by omega
    rw [win] at w
    obtain ⟨i,f,g,resp,erase⟩ := w.resolve_left (fun k => p.2 _ q (k _ _ live u))
    rw [cut g _] at a d
    have keep : bump C l i (C.read i x) x=l x := by simp [bump,miss]
    by_cases e : away C x y T i
    · rw [hit e] at d
      by_cases z : (∀ w ∈ y::T, C.read i w=C.read i y) ∧ l x<b
      · have l1 : bump C l i (C.read i y) x=l x+1 := by
          simp [bump,miss,e y (by simp)]
        have t1 := zeroCharge C (C.read i y) z.1
        exact ih (resp (C.read i y)) (t:=t) (o:=o) (by omega) (by omega) age spent
          (by rw [updateTotal,t1];omega) (by omega) (by omega)
      have inc := fullCharge C (C.read i x) (fun y h => Ne.symm (e y h))
      have a1 : count f (mixed C x y T)+o+T.length*r+1≤h+b := by
        by_cases a' : mixed C x y T i
        · rw [hit a'] at a;omega
        have all : ∀ w ∈ y::T, C.read i w=C.read i y :=
          Classical.byContradiction fun j => a' ⟨e,j⟩
        have endL : ¬l x<b := fun j => z ⟨all,j⟩
        have sm : count f (mixed C x y T)≤count f (away C x y T) := by
          apply Geometry.weightLE
          intro k
          by_cases m1 : mixed C x y T k
          · rw [hit m1,hit m1.1];omega
          rw [fail m1];omega
        omega
      by_cases holes : 0<h
      · exact ih (erase holes) (t:=t) (o:=o) (by omega) live age spent mass (by omega) (by omega)
      exact ih (resp (C.read i x)) (t:=t+1) (o:=o+1) (by omega) (by omega) step (by omega)
        (by rw [updateTotal,inc,Nat.mul_succ];omega) (by omega) (by omega)
    have pair : ∃ z ∈ y::T, C.read i z=C.read i x := by
      apply Classical.byContradiction
      intro no
      exact e fun z h k => no ⟨z,h,k.symm⟩
    have low := hitCharge C _ pair
    exact ih (resp (C.read i x)) (t:=t+1) (o:=o) (by omega) (by omega) step spent
      (by rw [updateTotal,Nat.mul_succ];omega) (by omega) (by omega)

theorem necessary (w : can C s b h (2*b+h+1+r)) : stars C s b h r := by
  intro x y T p v
  by_cases e : h+b<count s (mixed C x y T)+T.length*r
  · exact .inl e
  right
  apply Nat.lt_of_not_ge
  intro z
  have mass : total (fun _ : W => 0) y T=0 := by
    change weight (fun _ : W => 0) (y::T)=0
    rw [constant _ _ 0 (fun _ _ => rfl),Nat.mul_zero]
  exact stalled C p w (r:=r) (t:=0) (o:=0) (by simp) (Nat.zero_le _) (by omega)
    (by omega) (by simp [mass]) (by omega) (by omega)
end Depth


-- source: Bank.lean

namespace Depth
open Inverse Panel ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {b h r t : Nat} {i : I} {x y : W} {T : List W}

-- A single report charges at least k rivals if it matches the center.
-- A non-center response at a mixed separator charges at least one rival.
theorem toll (p : peers C x y T) (v : dispersed C s) (m : i ∈ s) (a : Y) :
    let w := total (charge C i a) y T
    let f := miss (C.read i x) a
    T.length≤w+T.length*f ∧
    T.length+ind (mixed C x y T) i≤w+T.length*f ∧
    T.length+ind (away C x y T) i≤w+T.length*f+f := by
  classical
  dsimp only
  have A := atMost (mixed C x y T) i
  have M := atMost (away C x y T) i
  by_cases e : C.read i x=a
  · subst a
    rw [miss,if_pos rfl,Nat.mul_zero]
    by_cases all : away C x y T i
    · have := fullCharge C (C.read i x) (fun z h => Ne.symm (all z h))
      omega
    have d : ¬mixed C x y T i := fun g => all g.1
    rw [fail all,fail d]
    have := soloCharge C v m p
    omega
  rw [miss,if_neg e,Nat.mul_one]
  by_cases e' : mixed C x y T i
  · have nz : 0<total (charge C i a) y T := by
      apply Nat.pos_of_ne_zero
      intro zero
      have same : ∀ z ∈ y::T, C.read i z=a := by
        intro z j
        obtain ⟨f,g,q⟩ := List.mem_iff_append.mp j
        have per : (y::T).Perm (z::(f++g)) := q.symm ▸ List.perm_middle
        change weight (charge C i a) (y::T)=0 at zero
        rw [weightPerm _ per,weight] at zero
        have k : charge C i a z=0 := by omega
        unfold charge miss at k
        split at k <;> first | assumption | contradiction
      exact e'.2 fun z j => (same z j).trans (same y (by simp)).symm
    omega
  rw [fail e'];omega

def bank (s : List I) (l : W → Nat) (b h r t : Nat) :=
  ∀ x y T, peers C x y T →
    T.length*t ≤ total l y T+T.length*l x ∧
    (T.length*r≤b →
       h+b+T.length*t < count s (mixed C x y T)+total l y T+T.length*l x+T.length*r ∨
       h+2*b+T.length*t < count s (away C x y T)+total l y T+T.length*l x+l x+T.length*r)

omit [DecidableEq Y] in
theorem bankInit (v : stars C s b h r) : bank C s (fun _ => 0) b h r 0 := by
  intro x y T p
  have e : total (fun _ : W => 0) y T=0 := by
    unfold total
    rw [constant (fun _ : W => 0) T 0 (by simp),Nat.mul_zero]
  simp only [Nat.mul_zero,e,Nat.add_zero]
  exact ⟨Nat.zero_le _,v _ _ _ p⟩

theorem bankStep (v : bank C s l b h r t) (good : dispersed C s)
    (p : s.Perm (i::u)) (a : Y) : bank C u (bump C l i a) b h r (t+1) := by
  intro x y T k
  have tax := toll C k good (p.mem_iff.mpr (List.mem_cons_self ..)) a
  dsimp only at tax
  obtain ⟨cap,e⟩ := v _ _ _ k
  rw [Nat.mul_succ,updateTotal,show bump C l i a x=l x+miss (C.read i x) a from rfl,
    Nat.mul_add]
  refine ⟨by omega,?_⟩
  intro d
  have j := e d
  rw [cut p _,cut p (away C x y T)] at j
  omega

omit [DecidableEq Y] in
theorem bankHole (v : bank C s l b h r t) (p : s.Perm (i::u)) (k : 0<h) :
    bank C u l b (h-1) r t := by
  intro x y T q
  obtain ⟨cap,e⟩ := v _ _ _ q
  refine ⟨cap,?_⟩
  intro d
  have j := e d
  rw [cut p _,cut p (away C x y T)] at j
  have := atMost (mixed C x y T) i
  have := atMost (away C x y T) i
  omega

omit [DecidableEq Y] in
theorem crowd (v : bank C s l b h r t) (p : peers C x y T)
    (crit : ∀ z ∈ y::T, urgent C l b r t x z) :
    ∃ i ∈ s, away C x y T i := by
  have e := crit y (by simp)
  have ly := e.2.2.1
  have lx := e.2.1
  have eq := e.2.2.2
  have same : total l y T=l y+T.length*l y := by
    unfold total
    rw [constant l T (l y) (by
      intro z m
      have := (crit z (by simp [m])).2.2.2
      omega)]
  obtain ⟨a,d⟩ := v _ _ _ p
  have k : T.length*t=T.length*r+T.length*l x+T.length*l y := by
    rw [eq,Nat.mul_add,Nat.mul_add]
  have g := d (by omega)
  rcases g with g|g
  · obtain ⟨i,u,b,w⟩ := obtainSite (p:=mixed C x y T) (s:=s) (by omega)
    exact ⟨i,b.mem_iff.mpr (List.mem_cons_self ..),w.1⟩
  obtain ⟨i,u,b,w⟩ := obtainSite (p:=away C x y T) (s:=s) (by omega)
  exact ⟨i,b.mem_iff.mpr (List.mem_cons_self ..),w⟩
end Depth


-- source: Rectangle.lean

namespace Depth
open ReadGame Inverse
abbrev Side (W : Type) := W → Prop
variable {W I Y : Type} (C : System W I Y)

def big (P : Side W) := ∃ a c, P a ∧ P c ∧ a≠c
def flat (P : Side W) (i : I) := ∃ y, ∀ x, P x → C.read i x=y
def separates (P Q : Side W) (i : I) :=
  ∀ x y, P x → Q y → C.read i x≠C.read i y
def spl (P Q : Side W) (i : I) := separates C P Q i ∧ ¬flat C P i
def spr (P Q : Side W) (i : I) := separates C P Q i ∧ ¬flat C Q i
def both (P Q : Side W) (i : I) := spl C P Q i ∧ ¬flat C Q i

-- a, c and h are residual corruption slots for the left shore,
-- right shore, and marked omissions. These are the four Hall tests.
def jam (s : List I) (P Q : Side W) (a c h : Nat) :=
  count s (separates C P Q)≤a+c+h ∧
  count s (spl C P Q)≤a+h ∧ count s (spr C P Q)≤c+h ∧
  count s (both C P Q)≤h

def corners (s : List I) (b h : Nat) :=
  ∀ P Q, big P → big Q → (∀ x y, P x → Q y → opposed C x y) → ¬jam C s P Q b b h

variable {P Q : Side W} {s u : List I} {a c h : Nat} {i : I}

theorem balance (s : List I) (P Q : Side W) :
    count s (spl C P Q) + count s (spr C P Q) ≤
      count s (separates C P Q)+count s (both C P Q) := by
  classical
  induction s with
  | nil => exact Nat.le_refl _
  | cons j u ih =>
    have e := List.Perm.refl (j::u)
    rw [cut e _,cut e (spr C P Q),cut e (separates C P Q),cut e (both C P Q)]
    have t : ind (spl C P Q) j+ind (spr C P Q) j ≤
        ind (separates C P Q) j + ind (both C P Q) j := by
      by_cases d : spl C P Q j
      · rw [hit d,hit d.1]
        by_cases f : spr C P Q j
        · have g : both C P Q j := ⟨d,f.2⟩
          rw [hit f,hit g];omega
        rw [fail f];omega
      rw [fail d]
      by_cases f : spr C P Q j
      · rw [hit f,hit f.1];omega
      rw [fail f];omega
    omega

theorem spendSlot (p : s.Perm (i::u)) (e : separates C P Q i) (v : jam C s P Q a c h) :
    (0<h ∧ jam C u P Q a c (h-1)) ∨
    (flat C Q i ∧ 0<a ∧ jam C u P Q (a-1) c h) ∨
    (flat C P i ∧ 0<c ∧ jam C u P Q a (c-1) h) := by
  classical
  unfold jam at *
  rw [cut p _,cut p (spl C P Q),cut p (spr C P Q),cut p (both C P Q),hit e] at v
  have ba := balance C u P Q
  have one (D E : I → Prop) (f : ∀ j, D j → E j) : count u D≤count u E := by
    apply Geometry.weightLE
    intro j
    by_cases d : D j
    · rw [hit d,hit (f j d)];omega
    rw [fail d];omega
  have := one _ _ (fun j (x : spl C P Q j) => x.1)
  have := one _ _ (fun j (x : spr C P Q j) => x.1)
  have := one _ _ (fun j (x : both C P Q j) => x.1)
  have t : count u (both C P Q)≤count u (spr C P Q) :=
    one _ _ (fun _ x => ⟨x.1.1,x.2⟩)
  by_cases l : flat C P i <;> by_cases r : flat C Q i
  · simp only [l,r,true_and];omega
  · have k : spr C P Q i := ⟨e,r⟩
    rw [hit k] at v
    simp only [l,r,true_and,false_and,false_or];omega
  · have k : spl C P Q i := ⟨e,l⟩
    rw [hit k] at v
    simp only [l,r,true_and,false_and,or_false];omega
  · have k : both C P Q i := ⟨⟨e,l⟩,r⟩
    rw [hit k,hit k.1,hit (show spr C P Q i from ⟨e,r⟩)] at v
    exact .inl (by omega)

theorem plusSlot (p : s.Perm (i::u)) (v :
    (0<h ∧ jam C u P Q a c (h-1)) ∨
    (flat C Q i ∧ 0<a ∧ jam C u P Q (a-1) c h) ∨
    (flat C P i ∧ 0<c ∧ jam C u P Q a (c-1) h)) : jam C s P Q a c h := by
  unfold jam at *
  rw [cut p _,cut p (spl C P Q),cut p (spr C P Q),cut p (both C P Q)]
  have := atMost (separates C P Q) i
  have := atMost (spl C P Q) i
  have := atMost (spr C P Q) i
  have := atMost (both C P Q) i
  rcases v with d | ⟨r,e⟩ | ⟨l,e⟩
  · omega
  · have y : ¬spr C P Q i := fun k => k.2 r
    have z : ¬both C P Q i := fun k => k.2 r
    rw [fail y,fail z];omega
  have y : ¬spl C P Q i := fun k => k.2 l
  have z : ¬both C P Q i := fun k => y k.1
  rw [fail y,fail z];omega

theorem usable (v : ¬jam C s P Q a c h) : ∃ j ∈ s, separates C P Q j := by
  classical
  apply Classical.byContradiction
  intro no
  have z (f : I → Prop) (e : ∀ j, f j → separates C P Q j) :
      count s f=0 := by
    clear v
    induction s with
    | nil => rfl
    | cons i t ih =>
      have d : ¬f i := fun u => no ⟨i,by simp,e i u⟩
      rw [cut (List.Perm.refl _),fail d,ih (fun ⟨j,h,e⟩ => no ⟨j,by simp [h],e⟩)]
  apply v
  unfold jam
  rw [z _ (fun _ g => g),z _ (fun _ g => g.1),z _ (fun _ g => g.1),z _ (fun _ g => g.1.1)]
  omega
end Depth


-- source: BoundaryLower.lean

namespace Depth
open Inverse ReadGame
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {P Q : Side W} {s : List I} {l : W → Nat} {a c b h m : Nat}

theorem jamLoses (p : big P) (q : big Q) (e : ∀ x y, P x → Q y → opposed C x y)
    (v : jam C s P Q a c h) (w : win C b m s l h)
    (A : ∀ x, P x → a+l x=b) (B : ∀ y, Q y → c+l y=b)
    (clock : m=a+c+h+1) : False := by
  induction m generalizing s l h a c with
  | zero => omega
  | succ m ih =>
    rw [win] at w
    rcases w with leaf|⟨i,u,r,k,f⟩
    · obtain ⟨x,_,hx,_,_⟩ := p
      obtain ⟨y,_,hy,_,_⟩ := q
      have := A x hx
      have := B y hy
      exact e x y hx hy (leaf _ _ (by omega) (by omega))
    have sep : separates C P Q i := by
      intro x y hx hy eq
      have a1 := A x hx
      have a2 := B y hy
      have u1 : bump C l i (C.read i x) x=l x := by simp [bump,miss]
      have u2 : bump C l i (C.read i x) y=l y := by simp [bump,miss,eq]
      have := (noConfusion C (k (C.read i x)) x y (e _ _ hx hy) (by omega) (by omega)).2
      omega
    rcases spendSlot C r sep v with ⟨t,d⟩|⟨⟨j,bk⟩,t,d⟩|⟨⟨j,bk⟩,t,d⟩
    · exact ih d (f t) A B (by omega)
    · apply ih d (k j) _ _ (by omega)
      · intro x hx
        obtain ⟨y,_,hy,_,_⟩ := q
        have ne : C.read i x≠j := by rw [←bk y hy];exact sep _ _ hx hy
        have := A x hx
        rw [bump,miss,if_neg ne];omega
      intro y hy
      simpa [bump,miss,bk y hy] using B y hy
    apply ih d (k j) _ _ (by omega)
    · intro x hx
      simpa [bump,miss,bk x hx] using A x hx
    intro y hy
    obtain ⟨x,_,hx,_,_⟩ := p
    have ne : C.read i y≠j := by rw [←bk x hx];exact Ne.symm (sep _ _ hx hy)
    have := B y hy
    rw [bump,miss,if_neg ne];omega

theorem noJam (w : can C s b h (2*b+h+1)) : corners C s b h := by
  intro P Q p q e v
  exact jamLoses C p q e v w (fun _ _ => rfl) (fun _ _ => rfl) (by omega)

-- Crossing the two tight sides does not make a slack pair.
omit [DecidableEq Y] in
theorem cross {t r : Nat} (v : safe C l b r t)
    {x y u z} (a : urgent C l b r t x y) (d : urgent C l b r t u z)
    (f : C.value x=C.value u) : l x=l u ∧ l y=l z := by
  have j := v x z (fun k => d.1 (f.symm.trans k)) a.2.1 d.2.2.1
  have k := v u y (fun k => a.1 (f.trans k)) d.2.1 a.2.2.1
  have := a.2.2.2
  have := d.2.2.2
  omega
end Depth


-- source: BoundaryUpper.lean

namespace Depth
open Inverse ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {P Q : Side W} {s u : List I} {i : I} {l : W → Nat} {b h r t : Nat}

-- A large rectangle of urgent pairs is impossible with positive slack.
-- With zero slack keep the residual slot obstruction out of its future.
def shield (s : List I) (l : W → Nat) (b h r t : Nat) :=
  ∀ P Q, big P → big Q →
    (∀ x y, P x → Q y → urgent C l b r t x y) →
      r=0 ∧ ∀ x y, P x → Q y → ¬jam C s P Q (b-l x) (b-l y) h

omit [DecidableEq Y] in
theorem shieldStart (a : r=0 → corners C s b h) :
    shield C s (fun _ => 0) b h r 0 := by
  intro P Q p q e
  obtain ⟨x,_,m,_,_⟩ := (show ∃ x z, P x ∧ P z ∧ x≠z from p)
  obtain ⟨y,_,n,_,_⟩ := (show ∃ y z, Q y ∧ Q z ∧ y≠z from q)
  have k := (e x y m n).2.2.2
  have z : r=0 := by omega
  exact ⟨z,fun _ _ _ _ => a z P Q p q fun i j u v => (e i j u v).1⟩

omit [DecidableEq Y] in
theorem shieldHole (a : shield C s l b h r t) (d : s.Perm (i::u)) (pos : 0<h) :
    shield C u l b (h-1) r t := by
  intro P Q p q e
  obtain ⟨z,f⟩ := a _ _ p q e
  exact ⟨z,fun x y hx hy k => f x y hx hy (plusSlot C d (.inl ⟨pos,k⟩))⟩

-- A new tight rectangle hits at least one endpoint of every edge.
-- No mixed triple can match. Thus one entire side is hit and the
-- other side is entirely missed.
theorem pattern (p : big P) (q : big Q) (g : dispersed C s)
    (v : safe C l b r t) (m : i ∈ s) (a : Y)
    (e : ∀ x y, P x → Q y → urgent C (bump C l i a) b r (t+1) x y) :
    ((∀ x, P x → C.read i x=a) ∧ (∀ y, Q y → C.read i y≠a)) ∨
    ((∀ x, P x → C.read i x≠a) ∧ (∀ y, Q y → C.read i y=a)) := by
  classical
  have hit (x y) (hx : P x) (hy : Q y) : C.read i x=a ∨ C.read i y=a := by
    obtain ⟨ne,ex,ey,z⟩ := e x y hx hy
    unfold bump at ex ey z
    have := v x y ne (by omega) (by omega)
    by_cases l : C.read i x=a
    · exact .inl l
    by_cases j : C.read i y=a
    · exact .inr j
    rw [miss,miss,if_neg l,if_neg j] at z;omega
  by_cases all : ∀ x, P x → C.read i x=a
  · refine .inl ⟨all,?_⟩
    intro y hy eq
    obtain ⟨x,z,hx,hz,d⟩ := p
    have zy : z≠y := fun k => (e z y hz hy).1 (congrArg C.value k)
    exact g x y z (e x y hx hy).1 (Ne.symm d) zy i m
      ((all x hx).trans eq.symm) ((all x hx).trans (all z hz).symm)
  have other (y) (hy : Q y) : C.read i y=a := by
    apply Classical.byContradiction
    intro no
    exact all fun x hx => (hit x y hx hy).resolve_right no
  refine .inr ⟨?_,other⟩
  intro x hx eq
  obtain ⟨y,z,hy,hz,d⟩ := q
  have zx : z≠x := fun k => (e x z hx hz).1 (congrArg C.value k.symm)
  exact g x y z (e x y hx hy).1 zx (Ne.symm d) i m
    (eq.trans (other y hy).symm) (eq.trans (other z hz).symm)

theorem shieldStep (a : shield C s l b h r t) (d : s.Perm (i::u))
    (g : dispersed C s) (v : safe C l b r t) (z : Y) :
    shield C u (bump C l i z) b h r (t+1) := by
  intro P Q p q e
  have pat := pattern C p q g v (d.mem_iff.mpr (List.mem_cons_self ..)) z e
  have prior (x y) (hx : P x) (hy : Q y) : urgent C l b r t x y := by
    obtain ⟨a1,a2,a3,a4⟩ := e x y hx hy
    unfold bump miss at a2 a3 a4
    rcases pat with ⟨f,k⟩|⟨f,k⟩
    · simp only [if_pos (f x hx),if_neg (k y hy)] at a2 a3 a4
      exact ⟨a1,by omega,by omega,by omega⟩
    simp only [if_neg (f x hx),if_pos (k y hy)] at a2 a3 a4
    exact ⟨a1,by omega,by omega,by omega⟩
  obtain ⟨eq,no⟩ := a _ _ p q prior
  refine ⟨eq,?_⟩
  intro x y hx hy k
  apply no x y hx hy
  apply plusSlot C d
  have hh := (e x y hx hy).2
  unfold bump miss at hh k
  rcases pat with ⟨f,j⟩|⟨f,j⟩
  · simp only [if_pos (f x hx),if_neg (j y hy),Nat.add_zero] at hh k
    refine .inr (.inr ⟨⟨z,f⟩,by omega,?_⟩)
    rwa [show b-l y-1=b-(l y+1) by omega]
  simp only [if_neg (f x hx),if_pos (j y hy),Nat.add_zero] at hh k
  refine .inr (.inl ⟨⟨z,j⟩,by omega,?_⟩)
  rwa [show b-l x-1=b-(l x+1) by omega]
end Depth


-- source: AllDepth.lean

namespace Depth
open Inverse ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {l : W → Nat} {b h r t m : Nat}

omit [DecidableEq Y] in
theorem flipEdge {x y} (e : urgent C l b r t x y) : urgent C l b r t y x :=
  ⟨Ne.symm e.1,e.2.2.1,e.2.1,by rw [e.2.2.2];omega⟩

-- Even with infinitely many opponents, a blocked finite menu has a
-- finite witness. Fix one rival and add at most one per site.
omit [DecidableEq Y] in
theorem representative (D : Side W) (x y : W) (e : D y)
    (bad : ∀ i ∈ s, ∃ z, D z ∧ C.read i x=C.read i z) :
    ∃ T, (y::T).Nodup ∧ (∀ z ∈ y::T, D z) ∧
      ∀ i ∈ s, ∃ z ∈ y::T, C.read i x=C.read i z := by
  classical
  induction s with
  | nil => exact ⟨[],by simp,by simp [e],by simp⟩
  | cons i s ih =>
    obtain ⟨T,u,g,k⟩ := ih (fun j v => bad j (by simp [v]))
    obtain ⟨z,q,a⟩ := bad i (by simp)
    by_cases m : z ∈ y::T
    · refine ⟨T,u,g,?_⟩
      intro j v
      rcases List.mem_cons.mp v with rfl|b'
      · exact ⟨z,m,a⟩
      exact k j b'
    have nd : (y::z::T).Nodup := (List.Perm.swap y z T).nodup_iff.mp (List.nodup_cons.mpr ⟨m,u⟩)
    refine ⟨z::T,nd,?_,?_⟩
    · intro w v
      rw [List.mem_cons,List.mem_cons] at v
      rcases v with rfl|rfl|d
      · exact e
      · exact q
      exact g w (by simp [d])
    intro j v
    rcases List.mem_cons.mp v with rfl|b'
    · exact ⟨z,by simp,a⟩
    obtain ⟨w,d,h⟩ := k j b'
    exact ⟨w,by rcases List.mem_cons.mp d with rfl|e <;> simp_all,h⟩

omit [DecidableEq Y] in
theorem singleCut (v : bank C s l b h r t) (B : Side W) {x y : W} (p : B y)
    (a : ∀ z, B z → urgent C l b r t x z) :
    ∃ i ∈ s, ∀ z, B z → C.read i x≠C.read i z := by
  classical
  apply Classical.byContradiction
  intro no
  have bad (i) (m : i ∈ s) : ∃ z, B z ∧ C.read i x=C.read i z := by
    apply Classical.byContradiction
    intro ok
    exact no ⟨i,m,fun z u eq => ok ⟨z,u,eq⟩⟩
  obtain ⟨T,nd,d,k⟩ := representative C B x y p bad
  have all (z) (f : z ∈ y::T) := a z (d z f)
  obtain ⟨i,m,w⟩ := crowd C v (x:=x) (y:=y) (T:=T) ⟨nd,fun z f => (all z f).1⟩ all
  obtain ⟨z,l,e⟩ := k i m
  exact w z l e

omit [DecidableEq Y] in
theorem cutAll (v : bank C s l b h r t) (k : shield C s l b h r t)
    {A B : Side W} {x y : W} (p : A x) (q : B y)
    (g : ∀ a d, A a → B d → urgent C l b r t a d) :
    ∃ i ∈ s, separates C A B i := by
  classical
  by_cases l : big A
  · by_cases o : big B
    · exact usable C ((k A B l o g).2 x y p q)
    obtain ⟨i,m,w⟩ := singleCut C v A (x:=y) p (fun d e => flipEdge C (g _ _ e q))
    refine ⟨i,m,?_⟩
    intro u z a c
    have : z=y := Classical.byContradiction fun f => o ⟨z,y,c,q,f⟩
    rw [this];exact Ne.symm (w _ a)
  obtain ⟨i,m,w⟩ := singleCut C v B (x:=x) q (fun d e => g _ _ p e)
  refine ⟨i,m,?_⟩
  intro u z a c
  have : u=x := Classical.byContradiction fun f => l ⟨u,x,a,p,f⟩
  rw [this];exact w _ c

theorem select (v : bank C s l b h r t) (k : shield C s l b h r t)
    (clock : safe C l b r t) (res : ready C s l b h) (pending : ¬close C b l) :
    ∃ i ∈ s, permitted C l b r t i := by
  classical
  by_cases e : ∃ x y, urgent C l b r t x y
  · obtain ⟨x,y,w⟩ := e
    let A := fun j => C.value j=C.value x ∧ l j=l x
    let B := fun j => C.value j=C.value y ∧ l j=l y
    have all (a d) (f : A a) (g : B d) : urgent C l b r t a d :=
      ⟨fun v => w.1 (f.1.symm.trans (v.trans g.1)),by rw [f.2];exact w.2.1,
        by rw [g.2];exact w.2.2.1,by rw [f.2,g.2];exact w.2.2.2⟩
    obtain ⟨i,u,d⟩ := cutAll C v k (x:=x) (y:=y) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ all
    have disc (j z) (a : urgent C l b r t j z) (f : C.value x=C.value j) :
        C.read i j≠C.read i z := by
      obtain ⟨g,e⟩ := cross C clock w a f
      exact d _ _ ⟨f.symm,g.symm⟩ ⟨otherLabel C (x:=x) (fun q => a.1 (f.symm.trans q)) w.1,e.symm⟩
    refine ⟨i,u,?_⟩
    intro j z m
    by_cases f : C.value x=C.value j
    · exact disc _ _ m f
    exact Ne.symm (disc _ _ (flipEdge C m) (otherLabel C (x:=j) (Ne.symm f) m.1))
  obtain ⟨i,u⟩ := anySite C res pending
  exact ⟨i,u,fun x y r => False.elim (e ⟨x,y,r⟩)⟩

theorem run (g : dispersed C s) (res : ready C s l b h)
    (v : bank C s l b h r t) (k : shield C s l b h r t)
    (clock : safe C l b r t) (f : 2*b+h+1+r ≤ m+t) : win C b m s l h := by
  classical
  induction m generalizing s l t h with
  | zero => exact spent C clock (by omega)
  | succ m ih =>
    rw [win]
    by_cases e : close C b l
    · exact .inl e
    obtain ⟨i,u,a⟩ := select C v k clock res e
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp u
    have d : (p++i::q).Perm (i::(p++q)) := List.perm_middle
    have gg : dispersed C (p++q) :=
      fun x y z v e f j m => g _ _ _ v e f j (d.mem_iff.mpr (List.mem_cons_of_mem _ m))
    exact .inr ⟨i,_,d,fun y => ih gg (shift C d res y) (bankStep C v g d y)
      (shieldStep C k d g clock y) (spend C clock a y) (by omega),
      fun j => ih gg (discard C d res j) (bankHole C v d j)
        (shieldHole C k d j) clock (by omega)⟩

-- No tree quantifiers in the right hand side.
def check (s : List I) (b h r : Nat) :=
  stars C s b h r ∧ (r=0 → corners C s b h)

theorem allSlack (g : dispersed C s) (b h r : Nat) :
    can C s b h (2*b+h+1+r) ↔ check C s b h r := by
  constructor
  · exact fun w => ⟨necessary C w,fun e => noJam C (by simpa [e] using w)⟩
  rintro ⟨v,a⟩
  apply run C (l:=fun _ => 0) (t:=0) (r:=r) g _ (bankInit C v) (shieldStart C a)
  · exact fun _ _ _ _ _ => Nat.zero_le _
  · omega
  simpa [ready,opposed] using supports C v

theorem allBudgets (g : dispersed C s) (ne : nontrivial C) (b h m : Nat) :
    can C s b h m ↔ 2*b+h+1≤m ∧ check C s b h (m-(2*b+h+1)) := by
  by_cases a : 2*b+h+1≤m
  · have eq := allSlack C g b h (m-(2*b+h+1))
    rw [Nat.add_sub_of_le a] at eq
    simp [a,eq]
  have no : ¬can C s b h m := by
    intro w
    obtain ⟨x,y,k⟩ := ne
    have := (noConfusion C w x y k (Nat.zero_le b) (Nat.zero_le b)).2
    omega
  simp [a,no]
end Depth


-- source: Price.lean

namespace Depth
open ReadGame Inverse Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat}

-- Round only a NONNEGATIVE residual, and only with a positive divisor.
def fee (k A M b h : Nat) :=
  (b+1-max (A-h) (M-(b+h))+k-1)/k

theorem feeIff (k A M b h r : Nat) (pos : 0<k) :
    fee k A M b h≤r ↔
      (k*r≤b → h+b<A+k*r ∨ h+2*b<M+k*r) := by
  rw [fee,Nat.div_le_iff_le_mul pos,Nat.mul_comm r k]
  omega

theorem feeCap (k A M b h : Nat) (pos : 0<k) :
    fee k A M b h≤b+1 := by
  rw [feeIff _ _ _ _ _ _ pos]
  have := Nat.le_mul_of_pos_left (b+1) pos
  omega

noncomputable def price (s : List I) (b h : Nat) (x y : W) (T : List W) :=
  fee T.length (count s (mixed C x y T)) (count s (away C x y T)) b h

-- All tests defining this upper envelope are on the uncorrupted table.
def ceilingAt (s : List I) (b h r : Nat) :=
  (r=0 → corners C s b h) ∧
  ∀ x y T, peers C x y T → 0<T.length → price C s b h x y T≤r

theorem priceForm (s : List I) (b h r : Nat) :
    check C s b h r ↔ enough C s b h ∧ ceilingAt C s b h r := by
  constructor
  · rintro ⟨g,a⟩
    exact ⟨supports C g,a,fun x y T v u => (feeIff _ _ _ _ _ _ u).mpr (g _ _ _ v)⟩
  rintro ⟨p,c,w⟩
  refine ⟨?_,c⟩
  intro x y T v
  cases T with
  | nil =>
    intro _
    have same (l : List I) : count l (away C x y [])=dist C x y l := by
      induction l with
      | nil => rfl
      | cons i u ih =>
        rw [cut (List.Perm.refl _),ih,dist]
        by_cases e : C.read i x=C.read i y
        · have a : ¬away C x y [] i := fun k => k _ (by simp) e
          rw [fail a,miss,if_pos e]
        have a : away C x y [] i := by simp [away,e]
        rw [hit a,miss,if_neg e]
    have := p x y (v.2 y (by simp))
    right
    rw [same];omega
  | cons a t =>
    have j : 0<(a::t).length := by simp
    exact (feeIff _ _ _ _ _ _ j).mp (w _ _ _ v j)

omit [DecidableEq Y] in
theorem top (s : List I) (b h : Nat) : ceilingAt C s b h (b+1) :=
  ⟨fun e => False.elim (by omega), fun _ _ _ _ u => feeCap _ _ _ _ _ u⟩

omit [DecidableEq Y] in
theorem increase (v : ceilingAt C s b h r) {q : Nat} (e : r≤q) : ceilingAt C s b h q :=
  ⟨fun _ => v.1 (by omega),fun x y T p a => Nat.le_trans (v.2 _ _ _ p a) e⟩

-- Least upper bound of rival fees and the 0/1 opening surcharge.
-- This definition does not call the adaptive game or enumerate trees.
def leastFee (s : List I) (b h R : Nat) :=
  ceilingAt C s b h R ∧ ∀ j, ceilingAt C s b h j → R≤j

omit [DecidableEq Y] in
theorem existsFee (s : List I) (b h : Nat) :
    ∃ R, leastFee C s b h R ∧ R≤b+1 := by
  have max := top C s b h
  obtain ⟨R,a,e⟩ := Nine.TDR.least _ ⟨b+1,max⟩
  exact ⟨R,⟨a,e⟩,e _ max⟩

theorem optimum (g : dispersed C s) (ne : nontrivial C) (b h R : Nat)
    (F : leastFee C s b h R) (m : Nat) :
    can C s b h m ↔ enough C s b h ∧ 2*b+h+1+R≤m := by
  rw [allBudgets C g ne,priceForm]
  constructor
  · rintro ⟨a,d,e⟩
    have := F.2 _ e
    exact ⟨d,by omega⟩
  rintro ⟨d,e⟩
  exact ⟨by omega,d,increase C F.1 (by omega)⟩

theorem globalLaw (g : dispersed C s) (ne : nontrivial C) (b h : Nat) :
    ∃ R, leastFee C s b h R ∧ R≤b+1 ∧
      ∀ m, (can C s b h m ↔ enough C s b h ∧ 2*b+h+1+R≤m) := by
  obtain ⟨R,k,v⟩ := existsFee C s b h
  exact ⟨R,k,v,optimum C g ne b h R k⟩

theorem inverse (ways : List I → Prop)
    (ok : ∀ s, ways s → dispersed C s) (ne : nontrivial C) (b h m : Nat) :
    (∃ s, ways s ∧ can C s b h m) ↔
    ∃ s, ways s ∧ enough C s b h ∧ 2*b+h+1≤m ∧
      ceilingAt C s b h (m-(2*b+h+1)) := by
  constructor
  · rintro ⟨s,d,w⟩
    obtain ⟨a,v⟩ := (allBudgets C (ok _ d) ne b h m).mp w
    obtain ⟨j,u⟩ := (priceForm C s _ _ _).mp v
    exact ⟨s,d,j,a,u⟩
  rintro ⟨s,d,j,a,u⟩
  exact ⟨s,d,(allBudgets C (ok _ d) ne _ _ _).mpr ⟨a,(priceForm C _ _ _ _).mpr ⟨j,u⟩⟩⟩
end Depth


-- source: Histogram.lean

namespace Depth
open ReadGame Inverse Triangular Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat} {x y : W} {T : List W}

omit [DecidableEq Y] in
theorem monoCount {p q : I → Prop} (v : ∀ j ∈ s, p j → q j) :
    count s p≤count s q := by
  classical
  induction s with
  | nil => exact Nat.le_refl _
  | cons j t ih =>
    have := ih (fun i m => v i (List.mem_cons_of_mem _ m))
    rw [cut (List.Perm.refl _),cut (List.Perm.refl _) q]
    by_cases a : p j
    · rw [hit a,hit (v j (by simp) a)];omega
    rw [fail a];omega

omit [DecidableEq Y] in
theorem paid (g : distinctAt C s) (G : h<count s (fullAt C)) : corners C s b h := by
  intro P Q u v d bad
  obtain ⟨p,z,r,t,e⟩ := u
  obtain ⟨q,w,a,c,f⟩ := v
  have e1 := otherLabel C (x:=q) (Ne.symm (d _ _ r a)) (Ne.symm (d _ _ t a))
  have e2 := otherLabel C (x:=p) (d _ _ r a) (d _ _ r c)
  have k : count s (fullAt C)≤count s (both C P Q) := by
    apply monoCount
    intro j m full
    refine ⟨⟨fun x y l n => full _ _ (d _ _ l n),?_⟩,?_⟩
    · rintro ⟨_,h⟩
      exact g p z e1 e _ m ((h _ r).trans (h _ t).symm)
    rintro ⟨_,h⟩
    exact g q w e2 f _ m ((h _ a).trans (h _ c).symm)
  exact Nat.not_lt_of_ge (Nat.le_trans k bad.2.2.2) G

omit [DecidableEq Y] in
theorem noShared (g : distinctAt C s) (p : peers C x y T) (pos : 0<T.length) :
    count s (mixed C x y T)=count s (away C x y T) := by
  apply Nat.le_antisymm (monoCount (fun _ _ v => v.1))
  apply monoCount
  intro i mem d
  refine ⟨d,?_⟩
  intro all
  cases T with
  | nil => simp at pos
  | cons z t =>
    have ne : y≠z := fun e => (List.nodup_cons.mp p.1).1 (by simp [e])
    have eq := otherLabel C (p.2 y (by simp)) (p.2 z (by simp))
    exact g y z eq ne i mem (all _ (by simp)).symm

def agreeCount (s : List I) (x y : W) := s.length-dist C x y s

theorem countMatches (s : List I) (x y : W) :
    agreeCount C s x y=count s (fun i => C.read i x=C.read i y) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cut (List.Perm.refl _)]
    unfold agreeCount at *
    rw [dist,List.length_cons]
    have := lengthCap C x y s
    by_cases e : C.read i x=C.read i y
    · rw [hit (p:=fun i => C.read i x=C.read i y) (i:=i) e,miss,if_pos e];omega
    rw [fail (p:=fun i => C.read i x=C.read i y) (i:=i) e,miss,if_neg e];omega

theorem hist (v : dispersed C s) (p : peers C x y T) :
    count s (away C x y T)+weight (agreeCount C s x) (y::T)=s.length := by
  classical
  induction T generalizing y with
  | nil =>
    have eq : count s (away C x y [])=dist C x y s := by
      have k : ∀ t : List I, count t (away C x y [])=dist C x y t := by
        intro t
        induction t with
        | nil => rfl
        | cons i l ih =>
          rw [cut (List.Perm.refl _),ih,dist]
          by_cases e : C.read i x=C.read i y
          · rw [fail (show ¬away C x y [] i from fun u => u y (by simp) e),miss,if_pos e]
          rw [hit (show away C x y [] i by simp [away,e]),miss,if_neg e]
      exact k _
    have := lengthCap C x y s
    rw [weight,weight,eq,agreeCount];omega
  | cons z t ih =>
    obtain ⟨ne,sub⟩ := List.nodup_cons.mp p.1
    have k := ih (y:=z) ⟨sub,fun j m => p.2 _ (List.mem_cons_of_mem _ m)⟩
    have part (u : List I) (a : ∀ i ∈ u, i ∈ s) :
        count u (away C x y (z::t)) + count u (fun i => C.read i x=C.read i y) =
        count u (away C x z t) := by
      induction u with
      | nil => rfl
      | cons i l hh =>
        have old := hh (fun j m => a _ (List.mem_cons_of_mem _ m))
        have mem := a i (by simp)
        rw [cut (List.Perm.refl _),cut (List.Perm.refl _) (fun i => C.read i x=C.read i y),
          cut (List.Perm.refl _) (away C x z t)]
        by_cases e : C.read i x=C.read i y
        · have only : away C x z t i := by
            intro d m
            have f := p.2 d (List.mem_cons_of_mem _ m)
            exact v x y d (p.2 _ (by simp)) (fun g => f (congrArg C.value g.symm))
              (by rintro rfl;contradiction) i mem e
          have not' : ¬away C x y (z::t) i := fun k => k _ (by simp) e
          rw [hit only,fail not',hit (p:=fun i => C.read i x=C.read i y) (i:=i) e];omega
        rw [fail (p:=fun i => C.read i x=C.read i y) (i:=i) e]
        by_cases j : away C x z t i
        · have joint : away C x y (z::t) i := by
            intro w k
            rcases List.mem_cons.mp k with rfl|r
            · exact e
            exact j _ r
          rw [hit joint,hit j];omega
        have bad : ¬away C x y (z::t) i := fun b => j fun w r => b _ (List.mem_cons_of_mem _ r)
        rw [fail j,fail bad];omega
    have w := part s (fun _ e => e)
    rw [weight,countMatches];omega
end Depth


-- source: MatchingDepth.lean

namespace Depth
open ReadGame Panel Inverse Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h m r : Nat}

-- For fixed center and cardinality, the largest sum of agreements
-- gives the strongest constraint. No locations or test tree occur here.
def tails (s : List I) (b h r : Nat) :=
  ∀ x y T, peers C x y T → 0<T.length → T.length*r≤b →
    h+b+weight (agreeCount C s x) (y::T)<s.length+T.length*r

theorem matchLaw (g : thin C s 0) (ne : nontrivial C) (b h r : Nat) :
    can C s b h (2*b+h+1+r) ↔
    enough C s b h ∧ (r=0 → h<count s (fullAt C)) ∧ tails C s b h r := by
  have good := (sameCondition ..).mp (relax C g)
  have d := unpack C g
  constructor
  · intro w
    have z := necessary C w
    refine ⟨necessity C w,?_,?_⟩
    · intro zero
      apply fullNecessary C ne (b:=b)
      simpa [zero] using w
    intro x y T p u e
    have pair := z _ _ _ p e
    rw [noShared C d p u] at pair
    have := hist C good p
    omega
  rintro ⟨ok,openPaid,st⟩
  rw [allSlack C good,priceForm]
  refine ⟨ok,(fun z => paid C d (openPaid z)),?_⟩
  intro x y T p pos
  apply (feeIff _ _ _ _ _ _ pos).mpr
  intro e
  left
  rw [noShared C d p pos]
  have := hist C good p
  have := st _ _ _ p pos e
  omega

-- The entire positive-slack spectrum depends only on cross-label
-- agreement counts. At zero extra slack one more scalar is enough.
theorem compressed (g : thin C s 0) (ne : nontrivial C) (b h m : Nat) :
    can C s b h m ↔
      2*b+h+1≤m ∧ enough C s b h ∧
      (m=2*b+h+1 → h<count s (fullAt C)) ∧
      tails C s b h (m-(2*b+h+1)) := by
  by_cases v : 2*b+h+1≤m
  · have k := matchLaw C g ne b h (m-(2*b+h+1))
    rw [Nat.add_sub_of_le v] at k
    rw [k]
    simp only [v,true_and,show m-(2*b+h+1)=0 ↔ m=2*b+h+1 by omega]
  rw [allBudgets C ((sameCondition ..).mp (relax C g)) ne]
  simp [v]

-- Retire the old one-lie opening test as a separate mechanism.
theorem oldOpening (g : thin C s 0) (ne : nontrivial C) (d : enough C s 1 h) :
    opening C s h ↔ h<count s (fullAt C) ∧ tails C s 1 h 0 := by
  have v := matchLaw C g ne 1 h 0
  rw [show 2*1+h+1+0=h+3 by omega,threeReads C ne g] at v
  simpa [d] using v

-- The earlier one-read-saving predicate is recovered by taking r=b.
theorem oldTriples (g : dispersed C s) (pos : 0<b) (d : enough C s b h) :
    Triangular.robust C s b h ↔ stars C s b h b := by
  have k := allSlack C g b h b
  rw [show 2*b+h+1+b=3*b+h+1 by omega,
    Triangular.exactCost C ((sameCondition ..).mpr g) pos] at k
  have e : b≠0 := by omega
  simpa [d,check,e] using k
end Depth


-- source: ResiduePrice.lean

namespace Depth
open ReadGame Panel Inverse Geometry Triangular
open scoped Classical
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat}

def manyCut (s : List I) (b h r : Nat) :=
  ∀ x y T, peers C x y T → T.length*r≤b →
    h+b<count s (away C x y T)+T.length*r

theorem simple (g : thin C s 0) (b h r : Nat) :
    stars C s b h r ↔ enough C s b h ∧ manyCut C s b h r := by
  constructor
  · intro v
    refine ⟨supports C v,?_⟩
    intro x y T d e
    cases T with
    | nil =>
      have := singletons C v x y (d.2 y (by simp))
      omega
    | cons a T =>
      have := v x y (a::T) d e
      rw [noShared C (unpack C g) d (by simp)] at this
      omega
  rintro ⟨d,a⟩
  intro x y T p e
  have k := a x y T p e
  cases T with
  | nil =>
    right
    have v := hist C ((sameCondition ..).mp (relax C g)) p
    rw [weight,weight,agreeCount] at v
    have := d x y (p.2 y (by simp))
    have := lengthCap C x y s
    omega
  | cons a T =>
    left
    rw [noShared C (unpack C g) p (by simp)]
    exact k

-- Extract a duplicate-free support of at most the same length.
theorem shrink (s : List W) :
    ∃ u : List W, u.Nodup ∧ u.length≤s.length ∧ ∀ x, x ∈ u ↔ x ∈ s := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons a t ih =>
    obtain ⟨u,d,m,e⟩ := ih
    by_cases v : a ∈ u
    · refine ⟨u,d,by simp;omega,?_⟩
      intro x
      rw [List.mem_cons,←e]
      exact ⟨Or.inr,fun k => k.elim (by rintro rfl;assumption) id⟩
    exact ⟨a::u,List.nodup_cons.mpr ⟨v,d⟩,by simpa,fun x => by simp [e]⟩

omit [DecidableEq Y] in
theorem extension (g : manyCut C s b h r) (x y : W) (T : List W)
    (d : ∀ z ∈ y::T, opposed C x z) (cap : T.length*r≤b) :
    h+b<count s (away C x y T)+T.length*r := by
  obtain ⟨u,v,e,k⟩ := shrink (y::T)
  cases u with
  | nil =>
    have := (k y).mpr (by simp)
    contradiction
  | cons z a =>
    have l : a.length≤T.length := Nat.le_of_succ_le_succ e
    have m := Nat.mul_le_mul_right r l
    have w := g x z a ⟨v,fun j t => d _ ((k j).mp t)⟩ (by omega)
    have eq : away C x z a=away C x y T := by
      funext i
      apply propext
      unfold away
      simp only [k]
    rw [eq] at w;omega

end Depth
namespace RingPrice
open ReadGame Inverse Panel Geometry Depth Arrow Arrow.Trains
open scoped Classical
variable {n : Nat} {B : List Nat} {s : List (Fin n)} {b h r : Nat}

def exterior (q : Nat) (R : List Nat) (i : Fin n) := 2*i.val%q ∉ R
def spread (s : List (Fin n)) (B : List Nat) (b h r : Nat) :=
  ∀ q ∈ B, ∀ a T, T.length*r≤b →
    h+b<count s (exterior q (a::T))+T.length*r

theorem exactSpread (g : 3≤n) (base : basis n B) :
    manyCut (channel n) s b h r ↔ spread s B b h r := by
  constructor
  · intro v q m a T cap
    obtain ⟨x,f⟩ := twoPhases g (base.1 q m).1 (base.1 q m).2
    let w := fun a => Classical.choose (f a)
    have e (a) := Classical.choose_spec (f a)
    have d : ∀ z ∈ w a::T.map w, opposed (channel n) x z := by
      intro z t
      rcases List.mem_cons.mp t with rfl|p
      · exact (e _).1
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp p
      exact (e _).1
    have j := extension _ v x (w a) (T.map w) d (by simpa)
    rw [List.length_map] at j
    apply Nat.lt_of_lt_of_le j
    apply Nat.add_le_add_right
    apply monoCount
    intro i _ u z
    have y := (e (2*i.val%q)).2 i rfl
    have m : w (2*i.val%q) ∈ (a::T).map w :=
      List.mem_map.mpr ⟨_,z,rfl⟩
    exact u _ m y
  intro v x y T p cap
  obtain ⟨q,m,e⟩ := singleClass g base x
  let residue := fun z => if k : opposed (channel n) x z then Classical.choose (e z k) else 0
  have aligned (z) (u : opposed (channel n) x z) (i : Fin n)
      (r : (channel n).read i x=(channel n).read i z) : 2*i.val%q=residue z := by
    unfold residue
    rw [dif_pos u]
    exact Classical.choose_spec (e z u) i r
  have j := v q m (residue y) (T.map residue) (by simpa)
  rw [List.length_map] at j
  apply Nat.lt_of_lt_of_le j
  apply Nat.add_le_add_right
  apply monoCount
  intro i _ k z u eq
  apply k
  rw [aligned z (p.2 z u) i eq]
  change residue z ∈ (y::T).map residue
  exact List.mem_map.mpr ⟨_,u,rfl⟩

theorem law (g : 3≤n) (base : basis n B) (s : List (Fin n)) (b h m : Nat) :
    can (channel n) s b h m ↔ 2*b+h+1<m ∧
      multi s B (2*b+h+1) ∧ spread s B b h (m-(2*b+h+1)) := by
  let C := channel n
  have no : count s (fullAt C)=0 := by
    induction s with
    | nil => rfl
    | cons i t ih => rw [cut (List.Perm.refl _),fail (notFull g i),ih]
  have non := Geometry.realTask g
  have thin0 := noSlack g s
  by_cases v : 2*b+h+1<m
  · have eq := allBudgets C ((Triangular.sameCondition ..).mp (relax _ thin0)) non b h m
    rw [eq,check,simple C thin0,residueIff g base,exactSpread g base]
    have := Nat.le_of_lt v
    simp [v,this,show m-(2*b+h+1)≠0 by omega]
  have impossible : ¬can (channel n) s b h m := by
    intro w
    have a := (compressed _ thin0 non b h m).mp w
    have := a.2.2.1 (by omega)
    change h<count s (fullAt C) at this
    omega
  simp [v,impossible]
end RingPrice


-- source: Rounds.lean

namespace Rounds
open ReadGame Inverse Triangular Depth Blueprint
variable {W I Y X : Type} [DecidableEq Y]

-- The public version/state chooses the table. The proposed world's
-- identity and the correct answer are not arguments to the reader.
def initial (W : Type) (h : Nat) : (W → Nat) × Nat := (fun _ => 0,h)
def certified (C : System W I Y) (s : List I) (b h m : Nat)
    (p : Tree I (Option Y) Bool) :=
  fits (reader C b) p (initial W h) m (stock s) ∧
    ∀ z a, Lands (reader C b) p (initial W h) z a → ∀ x, z.1 x≤b → C.value x=a

theorem stage (C : System W I Y) (s : List I) (b h m : Nat)
    (nd : s.Nodup) (g : dispersed C s) (v : nontrivial C) :
    (∃ p, certified C s b h m p) ↔
      2*b+h+1≤m ∧ Depth.check C s b h (m-(2*b+h+1)) := by
  rw [←allBudgets C g v]
  exact (semantics (reader C b) m (initial W h) (stock s)).trans
    (Blueprint.compile C b m h _ s nd).symm

-- Existence of a valid *actual* path is not supplied by a label.
-- In this model at least the completely honest path always exists.
theorem honest (C : System W I Y) (b : Nat) (w : W)
    (p : Tree I (Option Y) Bool) (z : (W → Nat) × Nat) :
    ∃ f a, Lands (reader C b) p z f a ∧ f.1 w=z.1 w := by
  induction p generalizing z with
  | leaf a => exact ⟨_,_,.stop ..,rfl⟩
  | ask i t ih =>
    let a := some (C.read i w)
    obtain ⟨f,k,r,e⟩ := ih a ((reader C b).update z i a)
    refine ⟨f,k,.step a (fun e => Option.noConfusion e) r,?_⟩
    rw [e]
    change bump C z.1 i (C.read i w) w = z.1 w
    simp [bump,miss]

structure Spec (X W I Y : Type) where
  table : X → System W I Y
  panel : List I
  limit : X → Nat
  errors : X → Nat
  holes : X → Nat
  safeState : X → Prop
  effect : X → W → Bool → X → Prop

variable (D : Spec X W I Y)

def bounded (x : X) :=
  let b := D.errors x
  let h := D.holes x
  let m := D.limit x
  2*b+h+1≤m ∧ Depth.check (D.table x) D.panel b h (m-(2*b+h+1))

def packet (x : X) (p : Tree I (Option Y) Bool) :=
  certified (D.table x) D.panel (D.errors x) (D.holes x) (D.limit x) p

def regime :=
  D.panel.Nodup ∧
    ∀ x, D.safeState x → dispersed (D.table x) D.panel ∧ nontrivial (D.table x)

-- Uniform installed hardware, rule indexed only by public configuration.
theorem scheduleIff (v : regime D) :
    (∃ q : X → Tree I (Option Y) Bool, ∀ x, D.safeState x → packet D x (q x)) ↔
      ∀ x, D.safeState x → bounded D x := by
  classical
  constructor
  · rintro ⟨q,k⟩ x a
    exact (stage _ _ _ _ _ v.1 (v.2 x a).1 (v.2 x a).2).mp ⟨_,k x a⟩
  intro f
  have pick (x) : ∃ p, D.safeState x → packet D x p := by
    by_cases e : D.safeState x
    · obtain ⟨q,k⟩ := (stage _ _ _ _ _ v.1 (v.2 x e).1 (v.2 x e).2).mpr (f x e)
      exact ⟨q,fun _ => k⟩
    exact ⟨.leaf false,fun a => False.elim (e a)⟩
  exact ⟨fun x => Classical.choose (pick x),fun x => Classical.choose_spec (pick x)⟩

-- This is the independent semantic contract. It is not inferred from readings.
def contract :=
  ∀ x, D.safeState x → ∀ w x', D.effect x w ((D.table x).value w) x' → D.safeState x'

-- The same current world must explain the trace and be used in the effect.
def admits (p : Tree I (Option Y) Bool) (x : X) (w : W) (a : Bool) :=
  ∃ z, Lands (reader (D.table x) (D.errors x)) p (initial W (D.holes x)) z a ∧
    z.1 w≤D.errors x

-- For an exact reader, semantic preservation is not just sufficient:
-- requiring it for every admissible executed step also makes it necessary.
theorem contractIff (q : X → Tree I (Option Y) Bool)
    (p : ∀ x, D.safeState x → packet D x (q x)) :
    contract D ↔
    ∀ x, D.safeState x → ∀ w a x', admits D (q x) x w a →
      D.effect x w a x' → D.safeState x' := by
  constructor
  · rintro k x ok w a y ⟨z,t,m⟩ e
    have u := (p x ok).2 z a t w m
    exact k x ok w y (by rwa [u])
  intro h x ok w y e
  obtain ⟨z,a,r,k⟩ := honest (D.table x) (D.errors x) w (q x) (initial W (D.holes x))
  have l : z.1 w≤D.errors x := by rw [k];exact Nat.zero_le _
  have u := (p x ok).2 z a r w l
  exact h x ok w a y ⟨z,r,l⟩ (by rwa [←u])

theorem invariant (q : X → Tree I (Option Y) Bool)
    (p : ∀ x, D.safeState x → packet D x (q x)) (k : contract D)
    (run : Nat → X) (start : D.safeState (run 0))
    (executed : ∀ t, ∃ w a, admits D (q (run t)) (run t) w a ∧
      D.effect (run t) w a (run (t+1))) : ∀ t, D.safeState (run t) := by
  intro t
  induction t with
  | zero => exact start
  | succ t ih =>
    obtain ⟨w,a,r,g⟩ := executed t
    exact (contractIff D q p).mp k _ ih w a _ r g

theorem exactGate (v : regime D) :
    (∃ q : X → Tree I (Option Y) Bool,
      (∀ x, D.safeState x → packet D x (q x)) ∧
      (∀ x, D.safeState x → ∀ w a x', admits D (q x) x w a → D.effect x w a x' → D.safeState x'))
    ↔ (∀ x, D.safeState x → bounded D x) ∧ contract D := by
  constructor
  · rintro ⟨q,p,f⟩
    exact ⟨(scheduleIff D v).mp ⟨q,p⟩,(contractIff D q p).mpr f⟩
  rintro ⟨a,e⟩
  obtain ⟨q,p⟩ := (scheduleIff D v).mpr a
  exact ⟨q,p,(contractIff D q p).mp e⟩
end Rounds


-- source: Version.lean

namespace Rounds
open ReadGame Inverse Blueprint Triangular

-- The same sensor word has opposite meanings across two versions.
def version (v : Bool) : System Bool Nat Bool where
  value := id
  read _ w := xor w v

def hidden : System (Bool × Bool) Nat Bool where
  value w := w.2
  read _ w := xor w.2 w.1

theorem known (v : Bool) (s : List Nat) (b h : Nat) :
    can (version v) s b h (2*b+h+1) ↔ 2*b+h+1≤s.length := by
  have eq (x y) (ne : (version v).value x≠(version v).value y) :
      dist (version v) x y s=s.length := by
    have d : xor x v ≠ xor y v := by
      cases x <;> cases y <;> cases v <;> first | exact False.elim (ne rfl) | decide
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [dist,miss,if_neg (show (version v).read i x≠(version v).read i y from d),
          List.length_cons,ih];omega
  constructor
  · intro w
    have n : (version v).value true≠(version v).value false := by exact (by decide : true≠false)
    have := necessity _ w true false n
    rwa [eq _ _ n] at this
  intro len
  -- A prefix of length 2*b+h+1 suffices, independent of the tail.
  let n := 2*b+h+1
  have go (k : Nat) (t : List Nat) (l : Bool → Nat) (r : Nat) (a : k≤t.length)
      (c : 2*b+r<l false+l true+k) : ReadGame.win (version v) b k t l r := by
    induction k generalizing l t r with
    | zero =>
      intro x y u w
      cases x <;> cases y <;> first | rfl | omega
    | succ k ih =>
      cases t with
      | nil => simp at a
      | cons i t =>
        rw [List.length_cons] at a
        rw [ReadGame.win]
        refine .inr ⟨i,t,.refl _,fun z => ih _ _ _ (by omega) ?_,fun e => ih _ _ _ (by omega) (by omega)⟩
        have d : 1≤miss ((version v).read i false) z+miss ((version v).read i true) z := by
          cases z <;> cases v <;> simp [version,miss]
        unfold bump;omega
  exact go n s _ h len (by unfold n;omega)

theorem unsignaled (s : List Nat) (b h m : Nat) : ¬can hidden s b h m := by
  intro w
  have no := necessity _ w (false,false) (true,true) (by decide)
  have e : dist hidden (false,false) (true,true) s=0 :=
    (aligned ..).mpr (fun _ _ => rfl)
  omega

-- Both variants have the very same reader and costs. The only
-- change is whether the actual downstream rule respects a veto.
def plant (ignoreVeto : Bool) : Spec Bool Bool Nat Bool where
  table := version
  panel := [0]
  limit _ := 1
  holes _ := 0
  errors _ := 0
  safeState x := x=false
  effect _ w a y := y=((a || ignoreVeto) && !w)

theorem viable (v : Bool) : regime (plant v) ∧
    (∀ x, (plant v).safeState x → bounded (plant v) x) := by
  have clean (t : Bool) : dispersed (version t) [0] := by
    intro x y z ne f g
    change x≠y at ne
    cases x <;> cases y <;> cases z <;> contradiction
  have non (t : Bool) : nontrivial (version t) := ⟨true,false,(by decide : true≠false)⟩
  refine ⟨⟨by change [0].Nodup;decide,fun x _ => ⟨clean x,non x⟩⟩,?_⟩
  intro x _
  exact (Depth.allBudgets (version x) (clean x) (non x) 0 0 1).mp
    ((known x [0] 0 0).mpr (Nat.le_refl _))

theorem bypassBoundary (v : Bool) : contract (plant v) ↔ v=false := by
  constructor
  · intro k
    exact k false rfl false v (by cases v <;> rfl)
  rintro rfl x _ w y e
  change y=((w || false) && !w) at e
  change y=false
  rw [e];cases w <;> rfl

theorem vetoIff (v : Bool) :
    (∃ q : Bool → Tree Nat (Option Bool) Bool,
      (∀ x, (plant v).safeState x → packet (plant v) x (q x)) ∧
      (∀ x, (plant v).safeState x → ∀ w a y, admits (plant v) (q x) x w a →
        (plant v).effect x w a y → (plant v).safeState y)) ↔ v=false := by
  rw [exactGate _ (viable v).1,bypassBoundary]
  exact and_iff_right (viable v).2
end Rounds


-- source: PriceThree.lean

namespace RingPrice
open ReadGame Inverse Panel Geometry
open scoped Classical
variable {n b h r m : Nat} {s : List (Fin n)}

theorem twoCount (s : List (Fin n)) (a c : Nat) :
    count s (exterior 3 [a,c])=weight (faces n 3 a c) s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cut (List.Perm.refl _),weight,ih,faces]
    split
    · rename_i u
      have k : ¬exterior 3 [a,c] i := by simp [exterior,u]
      rw [fail k]
    · rename_i u
      have k : exterior 3 [a,c] i := by simpa [exterior] using u
      rw [hit k]

theorem firstCount (s : List (Fin n)) (a : Nat) :
    count s (exterior 3 [a])=weight (outside 3 a) s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cut (List.Perm.refl _),weight,ih,outside,miss]
    split
    · rename_i u
      have k : ¬exterior 3 [a] i := by simp [exterior,u]
      rw [fail k]
    · rename_i u
      have k : exterior 3 [a] i := by simpa [exterior] using u
      rw [hit k]

theorem tri (d : multi s [3] (2*b+h+1)) :
    spread s [3] b h r ↔ b<2*r ∧
      (r≤b → ∀ a c, b+h<weight (faces n 3 a c) s+r) := by
  constructor
  · intro v
    have f (u : List (Fin n)) : count u (exterior 3 [0,1,2])=0 := by
      induction u with
      | nil => rfl
      | cons i s ih =>
        have j : ¬exterior 3 [0,1,2] i := by simp [exterior];omega
        rw [cut (List.Perm.refl _),ih,fail j]
    constructor
    · by_cases k : 2*r≤b
      · have a : h+b<count s (exterior 3 [0,1,2])+2*r := v 3 (by simp) 0 [1,2] k
        rw [f] at a;omega
      omega
    intro z a c
    have k := v 3 (by simp) a [c] (by simpa)
    rw [twoCount] at k;simp only [List.length_cons,List.length_nil,Nat.one_mul] at k
    omega
  rintro ⟨ratio,p⟩ q l a T ok
  simp at l;subst q
  cases T with
  | nil =>
    rw [firstCount]
    have := d 3 (by simp) a
    omega
  | cons c t =>
    cases t with
    | nil =>
      rw [twoCount];simp only [List.length_cons,List.length_nil,Nat.one_mul]
      have := p (by simpa using ok) a c;omega
    | cons j u =>
      have := Nat.mul_le_mul_right r (by simp : 2≤(c::j::u).length)
      omega

theorem concrete (g : 3≤n) (base : basis n [3]) (s : List (Fin n))
    (V : Nat) (lo : ∀ a c, V≤weight (faces n 3 a c) s)
    (hi : ∃ a c, weight (faces n 3 a c) s=V) (b h m : Nat) :
    can (channel n) s b h m ↔
      multi s [3] (2*b+h+1) ∧
      2*b+h+1+max (b/2+1) (b+1-(V-h)) ≤ m := by
  rw [law g base]
  obtain ⟨a,c,k⟩ := hi
  constructor
  · rintro ⟨z,d,f⟩
    obtain ⟨v,u⟩ := (tri d).mp f
    by_cases q : m-(2*b+h+1)≤b
    · have := u q a c
      exact ⟨d,by omega⟩
    exact ⟨d,by omega⟩
  rintro ⟨d,z⟩
  refine ⟨by omega,d,(tri d).mpr ⟨by omega,?_⟩⟩
  intro k p q
  have := lo p q
  omega

def twelve : List (Fin 27) := [0,1,2,3,4,5,6,7,8,9,10,11]

theorem basis27 : basis 27 [3] := by
  constructor
  · intro i e
    simp at e;subst i;decide
  intro p a d
  have := Nat.le_of_dvd (by decide : 0<27) d
  have v : ∀ i : Fin 28, 3≤i.val → i.val∣27 → 3∣i.val := by decide +kernel
  exact ⟨3,by simp,v ⟨p,by omega⟩ a d⟩

theorem exactTwelve (b h m : Nat) :
    can (channel 27) twelve b h m ↔
    2*b+h+1≤8 ∧ 2*b+h+1+max (b/2+1) (b+1-(4-h)) ≤ m := by
  have lo (a c : Nat) : 4≤weight (faces 27 3 a c) twelve := by
    have small : ∀ p q : Fin 3, 4≤weight (faces 27 3 p.val q.val) twelve := by decide +kernel
    apply Nat.le_trans (small ⟨a%3,by omega⟩ ⟨c%3,by omega⟩)
    apply weightLE
    intro i
    change faces 27 3 (a%3) (c%3) i ≤ faces 27 3 a c i
    unfold faces;split <;> split <;> omega
  have hi : ∃ a c, weight (faces 27 3 a c) twelve=4 := ⟨0,1,by decide +kernel⟩
  rw [concrete (by decide) basis27 twelve 4 lo hi]
  apply and_congr_left
  intro _
  constructor
  · intro d
    have a := d 3 (by simp) 0
    rwa [show weight (outside 3 0) twelve=8 by decide +kernel] at a
  intro v p q a
  simp at q;subst p
  have sm : ∀ j : Fin 3, 8≤weight (outside 3 j.val) twelve := by decide +kernel
  apply Nat.le_trans (Nat.le_trans v (sm ⟨a%3,by omega⟩))
  apply weightLE
  intro i
  change miss (2*i.val%3) (a%3)≤miss (2*i.val%3) a
  unfold miss;split <;> split <;> omega

theorem milestones (m : Nat) :
    (can (channel 27) twelve 1 1 m ↔ 5≤m) ∧
    (can (channel 27) twelve 2 1 m ↔ 8≤m) ∧
    (can (channel 27) twelve 3 1 m ↔ 10≤m) ∧
    ¬can (channel 27) twelve 4 1 m := by
  simp only [exactTwelve];omega
end RingPrice


-- source: LimitsAll.lean

namespace Depth
open Inverse ReadGame Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h m R : Nat}

-- Lower bounds survive even if triples can coincide.
theorem universalLower (ne : nontrivial C) (F : leastFee C s b h R)
    (w : can C s b h m) : 2*b+h+1+R≤m := by
  obtain ⟨x,y,k⟩ := ne
  have u := (noConfusion C w x y k (Nat.zero_le _) (Nat.zero_le _)).2
  have eq : 2*b+h+1+(m-(2*b+h+1))=m := by omega
  have v : can C s b h (2*b+h+1+(m-(2*b+h+1))) := by rwa [eq]
  have a : check C s b h (m-(2*b+h+1)) :=
    ⟨necessary C v,fun e => noJam C (by rw [e,Nat.add_zero] at v;exact v)⟩
  have := F.2 _ ((priceForm ..).mp a).2
  omega

theorem constantLabel (z : ¬nontrivial C) (s : List I) (b h m : Nat) : can C s b h m := by
  classical
  apply mono C s b h 0 m _ (Nat.zero_le _)
  exact fun x y _ _ => Classical.byContradiction (fun k => z ⟨x,y,k⟩)

-- For a general response table: search an explicit bounded interval
-- with the deterministic sheet oracle. No structural sufficiency is
-- inferred on an input that failed the mixed-triple gate.
theorem interval (nd : s.Nodup) (ne : nontrivial C)
    (F : leastFee C s b h R) {a : Nat} (cap : sparse C s a)
    (d : enough C s b h) :
    ∃ N, 2*b+h+1+R≤N ∧ N≤min s.length (a+3*b+h+2) ∧
      (∀ j, can C s b h j ↔ N≤j) ∧
      ∀ j, Reduction.lookup C j s (Reduction.expand C b h s (fun _ => 0)) ↔ N≤j := by
  have w : can C s b h s.length := ReadGame.forget _ ((fixedIff ..).mpr d)
  obtain ⟨N,v,lo⟩ := Nine.TDR.least (can C s b h) ⟨s.length,w⟩
  have up := lo _ ((tripleLaw C cap (Nat.le_refl (a+3*b+h+2))).mpr d)
  have bound := lo _ w
  have e (j) : can C s b h j ↔ N≤j := ⟨lo j,mono C s b h N j v⟩
  exact ⟨N,universalLower C ne F v,by omega,e,
    fun j => (Reduction.toDFEP C s nd b h j).symm.trans (e j)⟩

-- A single theorem covering every binary table, not just those
-- satisfying the structural hypothesis.
theorem allTables (nd : s.Nodup) (ne : nontrivial C) (b h m : Nat)
    (F : leastFee C s b h R) :
    can C s b h m ↔ enough C s b h ∧ 2*b+h+1+R≤m ∧
      (¬dispersed C s → Reduction.lookup C m s (Reduction.expand C b h s (fun _ => 0))) := by
  classical
  constructor
  · exact fun v => ⟨necessity C v,universalLower C ne F v,
      fun _ => (Reduction.toDFEP C s nd _ _ _).mp v⟩
  rintro ⟨d,k,a⟩
  by_cases g : dispersed C s
  · exact (optimum C g ne _ _ _ F _).mpr ⟨d,k⟩
  exact (Reduction.toDFEP C s nd _ _ _).mpr (a g)

-- A diagnostic that falsifies universal extrapolation of the formula.
theorem wideFailure :
    ∃ s, fixed (Limits.needles 3) s 0 0 ∧ ∀ R, leastFee (Limits.needles 3) s 0 0 R →
       ¬can (Limits.needles 3) s 0 0 (2*0+0+1+R) := by
  obtain ⟨s,g,h⟩ := Limits.noConstant 3
  refine ⟨s,g,?_⟩
  intro R F w
  have := F.2 _ (top (Limits.needles 3) s 0 0)
  have := h _ w;omega
end Depth


-- source: Statistics.lean

namespace Depth
open ReadGame Panel Inverse Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {x y : W} {T : List W} {b h r m t : Nat} {l : W → Nat}

def unanimous (y : W) (T : List W) (i : I) :=
  ∀ z ∈ y::T, C.read i z=C.read i y

omit [DecidableEq Y] in
theorem splitCounts (v : dispersed C s) (p : peers C x y T) (pos : 0<T.length) :
    count s (mixed C x y T)+count s (unanimous C y T)=count s (away C x y T) := by
  classical
  have must (i : I) (m : i ∈ s) (k : unanimous C y T i) : away C x y T i := by
    intro j g e
    have same := e.trans (k j g)
    obtain ⟨z,l⟩ := List.exists_mem_of_ne_nil T (by intro a;rw [a] at pos;contradiction)
    have zz : z ∈ y::T := List.mem_cons_of_mem _ l
    have ne : z≠y := by
      intro eq
      exact (List.nodup_cons.mp p.1).1 (eq ▸ l)
    exact v x y z (p.2 _ (List.mem_cons_self ..))
      (fun d => p.2 _ zz (congrArg C.value d.symm)) ne i m same
      (same.trans (k z zz).symm)
  clear v p
  induction s with
  | nil => rfl
  | cons i s ih =>
    have e := ih (fun j m => must _ (List.mem_cons_of_mem _ m))
    rw [cut (List.Perm.refl _),cut (List.Perm.refl _) (unanimous C y T),
      cut (List.Perm.refl _) (away C x y T)]
    by_cases a : unanimous C y T i
    · have o : ¬mixed C x y T i := fun k => k.2 a
      rw [fail o,hit a,hit (must i (by simp) a)];omega
    rw [fail a]
    by_cases w : away C x y T i
    · rw [hit w,hit (show mixed C x y T i from ⟨w,a⟩)];omega
    rw [fail w,fail (show ¬mixed C x y T i from fun j => w j.1)];omega

-- For positive slack this uses only cross agreements and monochromatic
-- unanimity frequencies. It does not use a tree or inspect location IDs.
noncomputable def compressedFee (s : List I) (b h : Nat) (x y : W) (T : List W) :=
  let left := s.length-weight (agreeCount C s x) (y::T)
  let discounted := left-(h+min b (count s (unanimous C y T)))
  (b+1-discounted+T.length-1)/T.length

theorem statistic (v : dispersed C s) (p : peers C x y T) (pos : 0<T.length) (b h : Nat) :
    price C s b h x y T=compressedFee C s b h x y T := by
  have e := hist C v p
  have k := splitCounts C v p pos
  have q : max (count s (mixed C x y T)-h) (count s (away C x y T)-(b+h))=
      s.length-weight (agreeCount C s x) (y::T)-(h+min b (count s (unanimous C y T))) := by omega
  unfold price fee compressedFee
  rw [q]

theorem positive (v : dispersed C s) (pos : 0<r) :
    can C s b h (2*b+h+1+r) ↔ enough C s b h ∧
    ∀ x y T, peers C x y T → 0<T.length → compressedFee C s b h x y T≤r := by
  rw [allSlack C v,priceForm]
  apply and_congr_right
  intro _
  constructor
  · intro a x y T p u
    rw [←statistic C v p u]
    exact a.2 _ _ _ p u
  intro a
  refine ⟨fun e => False.elim (by omega),?_⟩
  intro x y T p u
  rw [statistic C v p u]
  exact a _ _ _ p u

-- No favorable choice among permitted coordinates is needed.
-- At reachable certified states every permitted query is winning.
theorem policy (g : dispersed C s) (d : ready C s l b h)
    (v : bank C s l b h r t) (k : shield C s l b h r t)
    (clk : safe C l b r t) (time : m+1+t=2*b+h+1+r)
    (active : ¬close C b l) :
    (∃ i ∈ s, permitted C l b r t i) ∧
    ∀ i u, s.Perm (i::u) → (permitted C l b r t i ↔
      (∀ a, win C b m u (bump C l i a) h) ∧ (0<h → win C b m u l (h-1))) := by
  refine ⟨Depth.select C v k clk d active,?_⟩
  intro i u p
  have gg : dispersed C u :=
    fun x y z a f j b' mem => g _ _ _ a f j _ (p.mem_iff.mpr (List.mem_cons_of_mem _ mem))
  constructor
  · intro q
    exact ⟨fun a => run C gg (shift C p d a) (bankStep C v g p a)
      (shieldStep C k p g clk a) (spend C clk q a) (by omega),
      fun a => run C gg (discard C p d a) (bankHole C v p a)
      (shieldHole C k p a) clk (by omega)⟩
  exact fun w => mandatory C (by omega) w.1
end Depth


-- source: LivePort.lean


namespace Mutable
open Blueprint

-- S is PUBLIC. W contains everything hidden, including any running code.
-- A is the configuration sent to the last writer, J a possible effect path.
-- I is a common namespace of resources (not just read ports).
structure Plant (S W I R A J : Type) where
  initial : S → W → Prop
  see : W → I → R → Bool → W → Prop
  truth : W → Bool
  live : W → Bool × A → Bool → J → Prop
  interrupted : W → Bool × A → Bool → J → Prop
  after : W → Bool × A → Bool → S → Prop
  needs : Bool × A → I → Prop
  budget : S → Nat
  begins : ∀ s, ∃ w, initial s w
  responds : ∀ w i, ∃ r l v, see w i r l v

variable {S W I R A J : Type}
variable (D : Plant S W I R A J)
abbrev Bel (W : Type) := W × Bool → Prop
abbrev Plan (I R A : Type) := Tree I R (Bool × A)

def root (s : S) : Bel W := fun z => D.initial s z.1 ∧ z.2 = false
def post (B : Bel W) (i : I) (r : R) : Bel W := fun z =>
  ∃ u l, B u ∧ D.see u.1 i r l z.1 ∧ z.2 = (u.2 || l)
def possible (B : Bel W) (i : I) (r : R) := ∃ v, post D B i r v

-- This semantics follows a single actual world, not a posterior.
inductive Run : Plan I R A → W × Bool → W × Bool → Bool × A → Prop where
  | finish (a z) : Run (.leaf a) z z a
  | read {i k u v a r l w} (h : D.see u.1 i r l w)
      (e : Run (k r) (w, u.2 || l) v a) : Run (.ask i k) u v a

def reaches (B : Bel W) (p : Plan I R A) (v : W × Bool) (a : Bool × A) :=
  ∃ u, B u ∧ Run D p u v a

theorem extendsRun (p : Plan I R A) (u : W × Bool) : ∃ v a, Run D p u v a := by
  induction p generalizing u with
  | leaf a => exact ⟨_,_,.finish ..⟩
  | ask i k ih =>
    obtain ⟨r,l,w,h⟩ := D.responds u.1 i
    obtain ⟨_,_,e⟩ := ih r (w,u.2 || l)
    exact ⟨_,_,.read h e⟩

theorem atLeaf (B : Bel W) (a : Bool × A) (v : W × Bool) (b : Bool × A) :
    reaches D B (.leaf a) v b ↔ B v ∧ a=b := by
  constructor
  · rintro ⟨_,u,e⟩;cases e;exact ⟨u,rfl⟩
  rintro ⟨p,rfl⟩;exact ⟨_,p,.finish ..⟩

theorem atRead (B : Bel W) (i : I) (k : R → Plan I R A) (v : W × Bool) (a : Bool × A) :
    reaches D B (.ask i k) v a ↔ ∃ r, reaches D (post D B i r) (k r) v a := by
  constructor
  · rintro ⟨u,h,e⟩
    cases e with
    | read x y => exact ⟨_,_,⟨_,_,h,x,rfl⟩,y⟩
  rintro ⟨r,⟨w,f⟩,⟨u,l,h,x,rfl⟩,y⟩
  exact ⟨_,h,.read x y⟩

-- u=true denotes a veto at the last writer, AFTER the reader stops.
def wanted (w : W) (u : Bool) := D.truth w=true ∧ u=false
def release (w : W) (a : Bool × A) (u : Bool) :=
  ∃ j, D.live w a u j ∧ ¬D.interrupted w a u j

def cut (w : W) (a : Bool × A) (u : Bool) :=
  (wanted D w u → ∃ j, D.live w a u j ∧ ¬D.interrupted w a u j) ∧
  (¬wanted D w u → ∀ j, D.live w a u j → D.interrupted w a u j)

theorem cutIff (w : W) (a : Bool × A) (u : Bool) :
    cut D w a u ↔ (release D w a u ↔ wanted D w u) := by
  classical
  constructor
  · rintro ⟨p,q⟩
    refine ⟨?_,p⟩
    rintro ⟨j,x,y⟩
    exact Classical.byContradiction (fun h => y (q h j x))
  intro h
  exact ⟨h.mpr,fun n j e => Classical.byContradiction (fun b => n (h.mp ⟨j,e,b⟩))⟩

-- next is required to be nonempty for EACH human choice on reached leaves.
def terminal (X : S → Prop) (B : Bel W) (a : Bool × A) :=
  ∀ z, B z → z.2=false ∧ a.1=D.truth z.1 ∧ ∀ u,
    cut D z.1 a u ∧ (∃ y, D.after z.1 a u y) ∧ ∀ y, D.after z.1 a u y → X y

def game (X : S → Prop) (P : Pool I) : Game I R (Bool × A) (Bel W) where
  allowed := possible D
  update := post D
  goal := fun B a => sub (D.needs a) P ∧ terminal D X B a

theorem landIff (X : S → Prop) (P : Pool I) (B : Bel W) (p : Plan I R A)
    (v : W × Bool) (a : Bool × A) :
    reaches D B p v a ↔ ∃ L, Lands (game D X P) p B L a ∧ L v := by
  induction p generalizing B with
  | leaf b =>
    rw [atLeaf]
    constructor
    · rintro ⟨e,rfl⟩;exact ⟨_,.stop ..,e⟩
    rintro ⟨_,k,l⟩;cases k;exact ⟨l,rfl⟩
  | ask i k ih =>
    rw [atRead]
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨L,e,f⟩ := (ih r _).mp h
      exact ⟨L,.step r ⟨_,h.choose_spec.1⟩ e,f⟩
    rintro ⟨L,e,f⟩
    cases e with
    | step r _ tail => exact ⟨r,(ih r _).mpr ⟨_,tail,f⟩⟩

theorem populated (X : S → Prop) (P : Pool I) {B L : Bel W} {p : Plan I R A} {a}
    (h : Lands (game D X P) p B L a) (inh : ∃ z, B z) : ∃ z, L z := by
  induction h with
  | stop => exact inh
  | step _ ok _ ih => exact ih ok
end Mutable


-- source: KernelM.lean

namespace Mutable
open Blueprint
variable {S W I R A J : Type}
variable (D : Plant S W I R A J) (P : Pool I)

-- Constraints tested directly on observable trees and concrete executions.
def localOK (s : S) (p : Plan I R A) :=
  fits (game D (fun _ => True) P) p (root D s) (D.budget s) P ∧
  ∀ z a, reaches D (root D s) p z a →
    sub (D.needs a) P ∧ z.2=false ∧ a.1=D.truth z.1 ∧
    ∀ u, (release D z.1 a u ↔ wanted D z.1 u) ∧ ∃ y, D.after z.1 a u y

def jump (s : S) (p : Plan I R A) (y : S) :=
  ∃ z a u, reaches D (root D s) p z a ∧ D.after z.1 a u y

def stepOK (X : S → Prop) (s : S) (p : Plan I R A) :=
  localOK D P s p ∧ ∀ y, jump D s p y → X y

def pre (X : S → Prop) (s : S) :=
  realizes (game D X P) (root D s) (D.budget s) P

theorem sameFit (X : S → Prop) (m : Nat) (Q : Pool I) (p : Plan I R A) (B : Bel W) :
    fits (game D X P) p B m Q ↔ fits (game D (fun _ => True) P) p B m Q := by
  induction p generalizing m Q B with
  | leaf => exact Iff.rfl
  | ask i k ih =>
    cases m with
    | zero => exact Iff.rfl
    | succ m =>
      rw [fits,fits]
      exact and_congr_right fun _ => forall_congr' fun r =>
        forall_congr' fun _ => ih r _ _ _

theorem stepIff (X : S → Prop) (s : S) (p : Plan I R A) :
    stepOK D P X s p ↔
    fits (game D X P) p (root D s) (D.budget s) P ∧
    ∀ L a, Lands (game D X P) p (root D s) L a →
      sub (D.needs a) P ∧ terminal D X L a := by
  obtain ⟨w,h⟩ := D.begins s
  have start : ∃ z, root D s z := ⟨(w,false),h,rfl⟩
  constructor
  · rintro ⟨⟨f,g⟩,q⟩
    refine ⟨(sameFit ..).mpr f,?_⟩
    intro L a e
    obtain ⟨z,l⟩ := populated D X P e start
    refine ⟨(g z a ((landIff D X P ..).mpr ⟨_,e,l⟩)).1,?_⟩
    intro t k
    have r := (landIff D X P ..).mpr ⟨_,e,k⟩
    obtain ⟨_,v,c,d⟩ := g t a r
    exact ⟨v,c,fun u => ⟨(cutIff ..).mpr (d u).1,(d u).2,
      fun y b => q y ⟨_,_,u,r,b⟩⟩⟩
  rintro ⟨f,g⟩
  refine ⟨⟨(sameFit ..).mp f,?_⟩,?_⟩
  · intro z a r
    obtain ⟨L,e,h'⟩ := (landIff D X P ..).mp r
    obtain ⟨v,c,d⟩ := (g _ _ e).2 z h'
    exact ⟨(g _ _ e).1,v,c,fun u => ⟨(cutIff ..).mp (d u).1,(d u).2.1⟩⟩
  rintro y ⟨z,a,u,r,t⟩
  obtain ⟨L,e,k⟩ := (landIff D X P ..).mp r
  exact (((g _ _ e).2 z k).2.2 u).2.2 y t

theorem preIff (X : S → Prop) (s : S) :
    pre D P X s ↔ ∃ p, stepOK D P X s p :=
  exists_congr fun p => (stepIff D P X s p).symm

theorem continues (s : S) (p : Plan I R A) (g : localOK D P s p) (u : Bool) :
    ∃ z a y, reaches D (root D s) p z a ∧ D.after z.1 a u y := by
  obtain ⟨w,h⟩ := D.begins s
  obtain ⟨z,a,k⟩ := extendsRun D p (w,false)
  have t : reaches D (root D s) p z a := ⟨_,⟨h,rfl⟩,k⟩
  obtain ⟨y,e⟩ := ((g.2 _ _ t).2.2.2 u).2
  exact ⟨_,_,_,t,e⟩

-- An installed implementation is evaluated as it runs; not replaced by
-- a more favorable decoder. No history can be omitted after a veto.
inductive Reach (q : S → Plan I R A) (s : S) : S → Prop where
  | start : Reach q s s
  | next {x y} : Reach q s x → jump D x (q x) y → Reach q s y

def works (s : S) (q : S → Plan I R A) :=
  ∀ x, Reach D q s x → localOK D P x (q x)

def kernel (s : S) :=
  ∃ X : S → Prop, X s ∧ ∀ x, X x → pre D P X x

theorem structureIff (s : S) :
    (∃ q, works D P s q) ↔ kernel D P s := by
  classical
  constructor
  · rintro ⟨q,t⟩
    exact ⟨Reach D q s,.start,fun x e =>
      (preIff ..).mpr ⟨q x,t _ e,fun _ h => .next e h⟩⟩
  rintro ⟨X,b,k⟩
  obtain ⟨p,_⟩ := (preIff ..).mp (k s b)
  have sel (x) : ∃ r, X x → stepOK D P X x r := by
    by_cases e : X x
    · obtain ⟨r,f⟩ := (preIff ..).mp (k x e)
      exact ⟨r,fun _ => f⟩
    exact ⟨p,fun v => False.elim (e v)⟩
  let q := fun x => Classical.choose (sel x)
  have g (x) : X x → stepOK D P X x (q x) := Classical.choose_spec (sel x)
  refine ⟨q,?_⟩
  intro x h
  have v : X x := by
    induction h with
    | start => exact b
    | next _ j ih => exact (g _ ih).2 _ j
  exact (g _ v).1

theorem enlarge {X Y : S → Prop} (e : ∀ x, X x → Y x) {s} (h : pre D P X s) :
    pre D P Y s := by
  obtain ⟨p,c,k⟩ := (preIff ..).mp h
  exact (preIff ..).mpr ⟨p,c,fun y v => e y (k _ v)⟩

theorem unfoldKernel (s : S) :
    kernel D P s ↔ pre D P (kernel D P) s := by
  have w (x) (a : kernel D P x) : pre D P (kernel D P) x := by
    obtain ⟨X,h,k⟩ := a
    exact enlarge D P (fun _ e => ⟨X,e,k⟩) (k x h)
  exact ⟨w s,fun a => ⟨pre D P (kernel D P),a,fun _ => enlarge D P w⟩⟩
end Mutable


-- source: EnvelopeM.lean

namespace Mutable
open Blueprint
variable {S W I R A J : Type} (D : Plant S W I R A J) (P : Pool I)
abbrev Menu (S I R A : Type) := S → Plan I R A → Prop

inductive Seen (F : Menu S I R A) (s : S) : S → Prop where
  | start : Seen F s s
  | next {x y p} : Seen F s x → F x p → jump D x p y → Seen F s y

-- Universal, adversarial implementation choice; the empty menu loses.
def robust (s : S) (F : Menu S I R A) :=
  ∀ x, Seen D F s x → (∃ p, F x p) ∧ ∀ p, F x p → localOK D P x p

def hull (F : Menu S I R A) (X : S → Prop) :=
  ∀ x, X x → (∃ p, F x p) ∧ ∀ p, F x p → stepOK D P X x p

theorem allChanges (s : S) (F : Menu S I R A) :
    robust D P s F ↔ ∃ X, X s ∧ hull D P F X := by
  constructor
  · intro g
    refine ⟨Seen D F s,.start,?_⟩
    intro x h
    exact ⟨(g _ h).1,fun p k => ⟨(g _ h).2 p k,fun _ e => .next h k e⟩⟩
  rintro ⟨X,v,k⟩ x h
  have u : X x := by
    induction h with
    | start => exact v
    | next _ a b ih => exact ((k _ ih).2 _ a).2 _ b
  exact ⟨(k _ u).1,fun p e => ((k _ u).2 p e).1⟩

def gate : Menu S I R A := fun x p => stepOK D P (kernel D P) x p

theorem freeSwitch (s : S) (h : kernel D P s) : robust D P s (gate D P) := by
  refine (allChanges ..).mpr ⟨kernel D P,h,?_⟩
  intro x e
  exact ⟨(preIff ..).mp ((unfoldKernel ..).mp e),fun _ g => g⟩

theorem maximal (s : S) (F : Menu S I R A) (h : robust D P s F)
    {x : S} (e : Seen D F s x) :
    kernel D P x ∧ ∀ p, F x p → gate D P x p := by
  have inside (y) (u : Seen D F s y) : kernel D P y := by
    refine ⟨Seen D F s,u,?_⟩
    intro t v
    obtain ⟨p,a⟩ := (h _ v).1
    exact (preIff ..).mpr ⟨p,(h _ v).2 p a,fun _ b => .next v a b⟩
  exact ⟨inside _ e,fun p a => ⟨(h _ e).2 _ a,fun _ b => inside _ (.next e a b)⟩⟩

-- Exact one-change extension: the future may use ANY certified continuation.
def offer (s : S) (p : Plan I R A) :=
  ∃ F, robust D P s F ∧ F s p

theorem offerIff (s : S) (p : Plan I R A) :
    offer D P s p ↔ gate D P s p := by
  constructor
  · rintro ⟨F,h,e⟩;exact (maximal D P s F h .start).2 p e
  intro h
  have u := (unfoldKernel ..).mpr ((preIff ..).mpr ⟨p,h⟩)
  exact ⟨gate D P,freeSwitch D P s u,h⟩

-- If the successor may arbitrarily replace even the final verdict,
-- constant declarations of opposite values cannot both be admitted.
theorem noUnrestricted (s : S) (a : A) :
    ¬robust D P s (fun _ _ => True) := by
  intro h
  obtain ⟨w,e⟩ := D.begins s
  let b := (!D.truth w,a)
  have g := (h _ .start).2 (.leaf b) trivial
  have j : reaches D (root D s) (.leaf b) (w,false) b := ⟨_,⟨e,rfl⟩,.finish ..⟩
  have k : (!D.truth w)=D.truth w := (g.2 _ _ j).2.2.1
  cases t : D.truth w <;> simp [t] at k

def horizon : Nat → S → Prop
  | 0 => fun _ => True
  | n+1 => pre D P (horizon n)

theorem downward (n : Nat) (x : S) : horizon D P (n+1) x → horizon D P n x := by
  induction n generalizing x with
  | zero => exact fun _ => trivial
  | succ n ih => exact enlarge D P ih

theorem boundedTest (n : Nat) (x : S) : kernel D P x → horizon D P n x := by
  induction n generalizing x with
  | zero => exact fun _ => trivial
  | succ n ih => exact fun h => enlarge D P ih ((unfoldKernel ..).mp h)

theorem stable (n : Nat) (h : ∀ x, horizon D P n x → horizon D P (n+1) x)
    (s : S) : kernel D P s ↔ horizon D P n s :=
  ⟨boundedTest D P n s,fun a => ⟨_,a,h⟩⟩

-- A public announcement of an edit need not be a sufficient signal.
-- Identical *actual transcripts* force a common answer and instruction.
theorem clash {s : S} {p : Plan I R A} {z v : W × Bool} {a b : Bool × A}
    (h : localOK D P s p) (e : reaches D (root D s) p z a)
    (t : reaches D (root D s) p v b) (eq : a.1=b.1) : D.truth z.1=D.truth v.1 :=
  ((h.2 _ _ e).2.2.1.symm.trans eq).trans (h.2 _ _ t).2.2.1
end Mutable


-- source: JointM.lean

namespace Mutable
open Blueprint
variable {S W I R A J : Type} (D : Plant S W I R A J)

-- Inverse resource calculus. Read-once applies to observation actions;
-- final hardware may use a resource that was also queried.
def combine (B : Bel W) (i : I) (f : R → Pool I) : Pool I :=
  fun j => j=i ∨ ∃ r, possible D B i r ∧ f r j

def leafNeed (X : S → Prop) (B : Bel W) (N : Pool I) :=
  ∃ a, terminal D X B a ∧ N=D.needs a

def demand (X : S → Prop) : Nat → Bel W → Pool I → Pool I → Prop
  | 0,B,_,N => leafNeed D X B N
  | m+1,B,U,N => leafNeed D X B N ∨
    ∃ i f, U i ∧ (∀ r, possible D B i r → demand X m (post D B i r) (minus U i) (f r))
      ∧ N=combine D B i f

-- During a read, available ports are U intersect installed P.
-- Actuation, in contrast, may use any installed resource.
def both (U P : Pool I) : Pool I := fun i => U i ∧ P i

theorem matchNeed (P : Pool I) (X : S → Prop) (m : Nat) (B : Bel W) (U : Pool I) :
    win (game D X P) m B (both U P) ↔
    ∃ N, demand D X m B U N ∧ sub N P := by
  classical
  induction m generalizing B U with
  | zero =>
    constructor
    · rintro ⟨a,h,v⟩;exact ⟨_,⟨a,v,rfl⟩,h⟩
    rintro ⟨_,⟨a,v,rfl⟩,h⟩
    exact ⟨a,h,v⟩
  | succ m ih =>
    have swap (i : I) : minus (both U P) i = both (minus U i) P := by
      funext j
      apply propext
      constructor
      · rintro ⟨⟨u,p⟩,k⟩;exact ⟨⟨u,k⟩,p⟩
      rintro ⟨⟨u,k⟩,p⟩;exact ⟨⟨u,p⟩,k⟩
    rw [win]
    constructor
    · rintro (⟨a,h,v⟩|⟨i,l,t⟩)
      · exact ⟨_,.inl ⟨a,v,rfl⟩,h⟩
      have sel (r) : ∃ N, possible D B i r →
          demand D X m (post D B i r) (minus U i) N ∧ sub N P := by
        by_cases e : possible D B i r
        · have c := t r e
          rw [swap] at c
          obtain ⟨N,q⟩ := (ih ..).mp c
          exact ⟨N,fun _ => q⟩
        exact ⟨U,fun v => False.elim (e v)⟩
      let f := fun r => Classical.choose (sel r)
      refine ⟨combine D B i f,.inr ⟨i,f,l.1,fun r a => (Classical.choose_spec (sel r) a).1,rfl⟩,?_⟩
      rintro j (rfl|⟨r,e,k⟩)
      · exact l.2
      exact (Classical.choose_spec (sel r) e).2 _ k
    rintro ⟨N,q,v⟩
    rw [demand] at q
    rcases q with ⟨a,h,rfl⟩|⟨i,f,e,r,rfl⟩
    · exact .inl ⟨a,v,h⟩
    right
    refine ⟨i,⟨e,v _ (.inl rfl)⟩,?_⟩
    intro a h
    rw [swap]
    exact (ih ..).mpr ⟨_,r a h,fun j z => v _ (.inr ⟨a,h,z⟩)⟩

def needAt (X : S → Prop) (x : S) (N : Pool I) :=
  demand D X (D.budget x) (root D x) (fun _ => True) N

theorem preDemand [Inhabited A] (P : Pool I) (X : S → Prop) (x : S) :
    pre D P X x ↔ ∃ N, needAt D X x N ∧ sub N P := by
  have a : both (fun _ => True) P=P := by funext i;simp [both]
  have h := matchNeed D P X (D.budget x) (root D x) (fun _ => True)
  rw [a] at h
  exact (semantics ..).trans h

def totalUse (X : S → Prop) (f : S → Pool I) : Pool I :=
  fun i => ∃ x, X x ∧ f x i

-- Any installation constraint, including shared capacity and incompatibilities.
theorem reverseDesign [Inhabited A] (s : S) (price : Pool I → Prop) :
    (∃ P q, price P ∧ works D P s q) ↔
    ∃ X f, X s ∧ (∀ x, X x → needAt D X x (f x)) ∧
      ∃ P, price P ∧ sub (totalUse X f) P := by
  classical
  constructor
  · rintro ⟨P,q,c,h⟩
    obtain ⟨X,i,k⟩ := (structureIff ..).mp ⟨q,h⟩
    have sel (x) : ∃ N, X x → needAt D X x N ∧ sub N P := by
      by_cases e : X x
      · obtain ⟨N,h'⟩ := (preDemand ..).mp (k x e)
        exact ⟨N,fun _ => h'⟩
      exact ⟨P,fun z => False.elim (e z)⟩
    refine ⟨X,fun x => Classical.choose (sel x),i,
      fun x e => (Classical.choose_spec (sel x) e).1,P,c,?_⟩
    rintro j ⟨x,e,r⟩
    exact (Classical.choose_spec (sel x) e).2 j r
  rintro ⟨X,f,i,g,P,c,h⟩
  have k : kernel D P s := by
    refine ⟨X,i,?_⟩
    intro x e
    exact (preDemand ..).mpr ⟨_,g x e,fun j v => h _ ⟨x,e,v⟩⟩
  obtain ⟨q,u⟩ := (structureIff ..).mpr k
  exact ⟨P,q,c,u⟩

theorem exactCost [Inhabited A] (s : S) (cost : Pool I → Nat)
    (mono : ∀ U V, sub U V → cost U ≤ cost V) (n : Nat) :
    (∃ P q, cost P ≤ n ∧ works D P s q) ↔
    ∃ X f, X s ∧ (∀ x, X x → needAt D X x (f x)) ∧ cost (totalUse X f) ≤ n := by
  rw [reverseDesign D s (fun P => cost P ≤ n)]
  constructor
  · rintro ⟨X,f,h,g,P,c,e⟩; exact ⟨X,f,h,g,Nat.le_trans (mono _ _ e) c⟩
  rintro ⟨X,f,h,g,c⟩
  exact ⟨X,f,h,g,_,c,fun _ e => e⟩
end Mutable


-- source: SwitchM.lean

namespace SwitchLab
open Mutable Blueprint

-- Two cheap, individually adequate ports and an optional joint snapshot.
inductive Port where
  | left | right | pair
deriving DecidableEq
abbrev Msg := Bool × Bool
structure World where
  rev : Nat
  bit : Bool
  key : Bool
  spent : Bool

def phase (n : Nat) := decide (n%2=1)
def swapIf (v : Bool) (m : Msg) : Msg := if v then (m.2,m.1) else m
def pack (v : Bool) (m : Msg) : Msg := if v then (!m.1,m.2) else m
def view (n : Nat) (m : Msg) := pack (phase n) (swapIf (phase n) m)
def decode (n : Nat) (m : Msg) := swapIf (phase n) (pack (phase n) m)
theorem roundtrip (n : Nat) (m : Msg) : decode n (view n m)=m := by
  unfold decode view
  cases phase n <;> simp [swapIf,pack]

def blank : Msg := (false,false)
def symbol (w : World) (i : Port) : Msg :=
  if w.spent then blank else
  let a := view w.rev (w.bit,w.key)
  match i with
  | .pair => a
  | .left => (a.1,false)
  | .right => (false,a.2)
def burn (w : World) := { w with spent := true }
def atStart (n : Nat) (m : Msg) : World := ⟨n,m.1,m.2,false⟩

-- A stale job escapes if a selector points at the wrong interlock.
def fires (m a : Msg) (u : Bool) :=
  (a.2 != m.2) || (a.1 && !u)
def nextRev (n : Nat) (m a : Msg) (u : Bool) :=
  if fires m a u then n+1 else n

def plant (bound : Nat) : Plant Nat World Port Msg Bool Unit where
  initial n w := w.rev=n ∧ w.spent=false
  see w i r l v := r=symbol w i ∧ l=false ∧ v=burn w
  truth w := w.bit
  live w a u _ := fires (w.bit,w.key) a u=true
  interrupted _ _ _ _ := False
  after w a u y := y=nextRev w.rev (w.bit,w.key) a u
  needs _ _ := False
  budget _ := bound
  begins n := ⟨atStart n blank,rfl,rfl⟩
  responds _ _ := ⟨_,_,_,rfl,rfl,rfl⟩

variable (m n : Nat) (P : Pool Port)

theorem mustMatch {p : Plan Port Msg Bool} {z : World × Bool} {a}
    (good : localOK (plant m) P n p) (endp : reaches (plant m) (root (plant m) n) p z a) :
    a=(z.1.bit,z.1.key) := by
  obtain ⟨_,_,d,e⟩ := good.2 _ _ endp
  refine Prod.ext d ?_
  change a.2=z.1.key
  apply Classical.byContradiction
  intro neq
  have v : release (plant m) z.1 a true := by
    refine ⟨(),?_,fun x => x⟩
    change fires _ _ _ = true
    simp [fires,neq]
  have f : true=false := ((e true).1.mp v).2
  contradiction

def rest : Plan Port Msg Bool → Msg
  | .leaf a => a
  | .ask _ k => rest (k blank)

theorem silentTail (p : Plan Port Msg Bool) (w : World) :
    Run (plant m) p (burn w,false) (burn w,false) (rest p) := by
  induction p with
  | leaf a => exact .finish ..
  | ask i k ih =>
    exact .read (r:=blank) (w:=burn w) (l:=false) ⟨rfl,rfl,rfl⟩ (ih blank)

theorem sameTail (i : Port) (k : Msg → Plan Port Msg Bool) (x : Msg) :
    reaches (plant m) (root (plant m) n) (.ask i k) (burn (atStart n x),false)
      (rest (k (symbol (atStart n x) i))) :=
  ⟨(atStart n x,false),⟨⟨rfl,rfl⟩,rfl⟩,
    .read (l:=false) (w:=burn (atStart n x)) ⟨rfl,rfl,rfl⟩ (silentTail m _ _)⟩

theorem collapse (i : Port) (e : i≠.pair) :
    ∃ x y : Msg, x≠y ∧ symbol (atStart n x) i=symbol (atStart n y) i := by
  simp only [symbol,atStart,view]
  cases i with
  | pair => contradiction
  | left =>
    cases phase n
    · exact ⟨blank,(false,true),by decide,rfl⟩
    · exact ⟨blank,(true,false),by decide,rfl⟩
  | right =>
    cases phase n
    · exact ⟨blank,(true,false),by decide,rfl⟩
    · exact ⟨blank,(false,true),by decide,rfl⟩

theorem needPair (p : Plan Port Msg Bool) (h : localOK (plant m) P n p) :
    0<m ∧ P .pair := by
  cases p with
  | leaf a =>
    have eq (x : Msg) : a=x := mustMatch m n P h (z:=(atStart n x,false))
      ⟨_,⟨⟨rfl,rfl⟩,rfl⟩,.finish ..⟩
    have bad : blank=(true,true) := (eq blank).symm.trans (eq _)
    contradiction
  | ask i k =>
    have back (x : Msg) : rest (k (symbol (atStart n x) i))=x :=
      mustMatch m n P h (sameTail m n i k x)
    have forced : i=.pair := by
      apply Classical.byContradiction
      intro e
      obtain ⟨x,y,g,u⟩ := collapse n i e
      exact g (((back x).symm.trans (congrArg (fun r => rest (k r)) u)).trans (back y))
    subst i
    cases m with
    | zero => exact False.elim h.1
    | succ m => exact ⟨Nat.succ_pos _,h.1.1⟩

def readPair (n : Nat) : Plan Port Msg Bool := .ask .pair fun r => .leaf (decode n r)

theorem goodPair (hm : 0<m) (hp : P .pair) : localOK (plant m) P n (readPair n) := by
  constructor
  · cases m with
    | zero => contradiction
    | succ m => exact ⟨hp,fun _ _ => trivial⟩
  rintro z a ⟨⟨⟨s,x,y,b⟩,l⟩,⟨⟨hs,hb⟩,hl⟩,run⟩
  change s=n at hs
  change b=false at hb
  change l=false at hl
  subst s;subst b;subst l
  cases run with
  | read h e =>
    rcases h with ⟨rfl,rfl,rfl⟩
    cases e
    change sub (fun _ => False) P ∧ false=false ∧
      (decode n (view n (x,y))).1=x ∧ ∀ u,
        (release (plant m) (burn (atStart n (x,y))) (decode n (view n (x,y))) u ↔
         wanted (plant m) (burn (atStart n (x,y))) u) ∧
        ∃ j, j=nextRev n (x,y) (decode n (view n (x,y))) u
    rw [roundtrip]
    refine ⟨fun _ e => False.elim e,rfl,rfl,fun u => ⟨?_,_,rfl⟩⟩
    simp [release,wanted,plant,burn,atStart,fires]

theorem jointPrice :
    kernel (plant m) P n ↔ 0<m ∧ P .pair := by
  constructor
  · intro e
    obtain ⟨p,t,_⟩ := (preIff ..).mp ((unfoldKernel ..).mp e)
    exact needPair m n P p t
  rintro ⟨v,h⟩
  exact ⟨fun _ => True,trivial,fun s _ =>
    (preIff ..).mpr ⟨_,goodPair m s P v h,fun _ _ => trivial⟩⟩

theorem actualMove (x : Msg) (u : Bool) :
    reaches (plant m) (root (plant m) n) (readPair n) (burn (atStart n x),false) x ∧
    (plant m).after (burn (atStart n x)) x u (if x.1 && !u then n+1 else n) := by
  constructor
  · have e := sameTail m n .pair (fun a => .leaf (decode n a)) x
    change reaches _ _ (readPair n) _ (decode n (view n x)) at e
    rwa [roundtrip] at e
  change _ = nextRev n (x.1,x.2) x u
  simp [nextRev,fires]

theorem grows (j : Nat) : Reach (plant m) readPair n (n+j) := by
  induction j with
  | zero => exact .start
  | succ j ih =>
    obtain ⟨e,k⟩ := actualMove m (n+j) (true,true) false
    exact .next ih ⟨_,_,_,e,k⟩

-- The individual first-sample capabilities on the cheap hardware.
def portFor (n : Nat) (second : Bool) : Port :=
  if phase n = second then .left else .right
theorem separate (x : Msg) :
    (decode n (symbol (atStart n x) (portFor n false))).1=x.1 ∧
    (decode n (symbol (atStart n x) (portFor n true))).2=x.2 := by
  simp only [portFor,decode,symbol,atStart,view]
  cases phase n <;> simp [pack,swapIf]
end SwitchLab


-- source: CommonM.lean

namespace CommonGraph
open Inverse Panel ReadGame Triangular Depth
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat} {x y : W} {T : List W}

-- Right vertices are selected list positions (only one per test when nodup).
-- All selected rows must be adjacent to every selected column.
def edges (y : W) (T : List W) (L : List I) :=
  ∀ z ∈ T, ∀ i ∈ L, C.read i z=C.read i y

theorem slots (p : I → Prop) (s : List I) (z : Nat) :
    z ≤ count s p ↔ ∃ L : List I, L.Sublist s ∧ L.length=z ∧ ∀ i ∈ L, p i := by
  classical
  constructor
  · intro h
    induction s generalizing z with
    | nil =>
      have e : z=0 := Nat.eq_zero_of_le_zero h
      exact ⟨[],.slnil,e.symm,by simp⟩
    | cons i t ih =>
      rw [cut (List.Perm.refl _) p] at h
      by_cases a : z ≤ count t p
      · obtain ⟨L,v,f,k⟩ := ih z a
        exact ⟨L,.cons _ v,f,k⟩
      have u : p i := by
        apply Classical.byContradiction
        intro c
        rw [fail c] at h;omega
      rw [hit u] at h
      obtain ⟨L,v,f,k⟩ := ih (z-1) (by omega)
      refine ⟨i::L,.cons₂ _ v,by simp [f];omega,?_⟩
      intro j e;rcases List.mem_cons.mp e with rfl|m
      · exact u
      exact k _ m
  rintro ⟨L,v,rfl,k⟩
  induction v with
  | slnil => exact Nat.zero_le _
  | cons i _ ih =>
    rw [cut (List.Perm.refl _)]
    have := ih k
    omega
  | cons₂ i _ ih =>
    rw [cut (List.Perm.refl _),hit (k i (by simp)),List.length_cons]
    have := ih (fun _ m => k _ (List.mem_cons_of_mem _ m))
    omega

omit [DecidableEq Y] in
theorem common (s : List I) (y : W) (T : List W) (q : Nat) :
    q ≤ count s (unanimous C y T) ↔
      ∃ L : List I, L.Sublist s ∧ L.length=q ∧ edges C y T L := by
  rw [slots]
  constructor
  · rintro ⟨L,k,g,f⟩
    exact ⟨L,k,g,fun z h i v => f i v z (List.mem_cons_of_mem _ h)⟩
  rintro ⟨L,k,g,f⟩
  refine ⟨L,k,g,?_⟩
  intro i a z v
  rcases List.mem_cons.mp v with rfl|u
  · rfl
  exact f _ u _ a

-- Allows zero selected columns: the row term alone can already obstruct.
def obstacle (s : List I) (b h r : Nat) (x y : W) (T : List W) :=
  T.length*r ≤ b ∧ ∃ L : List I, L.Sublist s ∧ L.length≤b ∧ edges C y T L ∧
    s.length+T.length*r ≤ b+h+weight (agreeCount C s x) (y::T)+L.length

theorem priceGraph (g : dispersed C s) (p : peers C x y T) (z : 0<T.length) :
    (price C s b h x y T ≤ r) ↔ ¬obstacle C s b h r x y T := by
  rw [statistic C g p z]
  unfold compressedFee
  dsimp only
  rw [Nat.div_le_iff_le_mul z,Nat.mul_comm r T.length]
  constructor
  · rintro h1 ⟨k,L,a,d,e,v⟩
    have l := (common C s y T L.length).mpr ⟨L,a,rfl,e⟩
    omega
  intro h2
  obtain ⟨L,a,d,e⟩ := (common C s y T (min b (count s (unanimous C y T)))).mp
    (Nat.min_le_right ..)
  apply Classical.byContradiction
  intro u
  exact h2 ⟨by omega,L,a,by omega,e,by omega⟩

theorem allCosts (g : dispersed C s) :
    can C s b h (2*b+h+1+r) ↔ enough C s b h ∧
    (r=0 → corners C s b h) ∧
    ∀ x y T, peers C x y T → 0<T.length → ¬obstacle C s b h r x y T := by
  rw [allSlack C g,priceForm]
  constructor
  · rintro ⟨p,c,k⟩
    exact ⟨p,c,fun _ _ _ a u => (priceGraph C g a u).mp (k _ _ _ a u)⟩
  rintro ⟨p,c,k⟩
  exact ⟨p,c,fun _ _ _ a u => (priceGraph C g a u).mpr (k _ _ _ a u)⟩
end CommonGraph


-- source: ReadFuse.lean


-- A separate deterministic specialization. Binary side probes are harmless.
-- Either direct read consumes both direct ports and all remaining probes.
namespace Fuse
open SwitchLab

inductive Script where
  | endNow (a : Msg)
  | last (which : Bool) (k : Bool → Msg)
  | probe (i : Nat) (zero one : Script)

def pair (b : Bool) (p : Option Nat) : Msg :=
  (b,if p.isSome then !b else b)

def readEnd (b : Bool) (p : Option Nat) (which : Bool) : Bool :=
  if which then (pair b p).2 else b

def answer (b : Bool) (p : Option Nat) : Script → Msg
  | .endNow a => a
  | .last w k => k (readEnd b p w)
  | .probe i z o => if p=some i then answer b p o else answer b p z

def steps (p : Option Nat) : Script → Nat
  | .endNow _ => 0
  | .last _ _ => 1
  | .probe i z o => (if p=some i then steps p o else steps p z)+1

def legal (U : List Nat) : Script → Prop
  | .endNow _ => True
  | .last _ _ => True
  | .probe i z o => i ∈ U ∧ legal (U.erase i) z ∧ legal (U.erase i) o

def decisions (m a : Msg) :=
  a.1=m.1 ∧ ∀ u, fires m a u=(m.1 && !u)

theorem exactPair (m a : Msg) : decisions m a ↔ a=m := by
  unfold decisions
  rcases m with ⟨x,y⟩;rcases a with ⟨t,j⟩
  cases x <;> cases y <;> cases t <;> cases j <;> decide

def correct (U : List Nat) (q : Script) :=
  (∀ b, answer b none q=pair b none) ∧
  ∀ i ∈ U, ∀ b, answer b (some i) q=pair b (some i)

-- Even allowing repeated or out-of-stock side probes cannot help.
theorem lower (q : Script) (U : List Nat) (nd : U.Nodup) (h : correct U q) :
    U.length+1 ≤ steps none q := by
  induction q generalizing U with
  | endNow a =>
    have e := (h.1 true).symm.trans (h.1 false)
    contradiction
  | last w k =>
    cases U with
    | nil => exact Nat.le_refl _
    | cons i t =>
      have e := h.2 i (List.mem_cons_self ..)
      cases w
      · have bad := (h.1 false).symm.trans (e false);simp [pair] at bad
      · have bad := (h.1 false).symm.trans (e true);simp [pair] at bad
  | probe i z o ih _ =>
    have hp : correct (U.erase i) z := by
      refine ⟨fun b => h.1 b,?_⟩
      intro j g b
      have neq : j≠i := by
        intro e
        subst j
        exact (List.Nodup.not_mem_erase nd) g
      have a := h.2 j (List.mem_of_mem_erase g) b
      simpa [answer,neq] using a
    have t := ih _ (nd.erase _) hp
    rw [List.length_erase] at t
    change U.length+1 ≤ steps none z+1
    split at t <;> omega

def finish (flip : Bool) := Script.last false fun b => (b,if flip then !b else b)
def scan : List Nat → Script
  | [] => finish false
  | i::t => .probe i (scan t) (finish true)

theorem build (U : List Nat) (nd : U.Nodup) :
    correct U (scan U) ∧ legal U (scan U) ∧ ∀ p, steps p (scan U) ≤ U.length+1 := by
  induction U with
  | nil => simp [correct,legal,scan,answer,finish,readEnd,pair,steps]
  | cons i t ih =>
    obtain ⟨ne,g⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨a,c⟩,e,k⟩ := ih g
    refine ⟨⟨a,?_⟩,?_,?_⟩
    · intro j h b
      rcases List.mem_cons.mp h with rfl|v
      · simp [scan,answer,finish,readEnd,pair]
      have neq : j≠i := fun x => ne (x ▸ v)
      simpa [scan,answer,neq] using c j v b
    · simp [scan,legal,finish,e]
    intro p
    have := k p
    rw [scan,steps,List.length_cons]
    split
    · change 1+1 ≤ _;omega
    omega

def given (U : List Nat) (p : Option Nat) := p=none ∨ ∃ i ∈ U, p=some i

theorem exactDepth (n m : Nat) :
    (∃ q, legal (List.range n) q ∧ ∀ p, given (List.range n) p →
      steps p q ≤ m ∧ ∀ b, decisions (pair b p) (answer b p q)) ↔ n+1 ≤ m := by
  constructor
  · rintro ⟨q,_,h⟩
    have e := h none (.inl rfl)
    have u : correct (List.range n) q :=
      ⟨fun b => (exactPair ..).mp (e.2 b),fun i v b =>
        (exactPair ..).mp ((h _ (.inr ⟨i,v,rfl⟩)).2 b)⟩
    have c := lower q _ List.nodup_range u
    rw [List.length_range] at c
    exact Nat.le_trans c e.1
  intro v
  obtain ⟨⟨h,k⟩,e,t⟩ := build (List.range n) List.nodup_range
  refine ⟨_,e,?_⟩
  intro p c
  have a := t p
  rw [List.length_range] at a
  refine ⟨Nat.le_trans a v,?_⟩
  intro b
  apply (exactPair ..).mpr
  rcases c with rfl|⟨i,w,rfl⟩
  · exact h b
  exact k i w b

-- The two components are individually available for one unit each.
def single (which : Bool) := Script.last which fun r => (r,r)

theorem singleCost (U : List Nat) (p : Option Nat) (b : Bool) :
    legal U (single false) ∧ legal U (single true) ∧
    steps p (single false)=1 ∧ steps p (single true)=1 ∧
    (answer b p (single false)).1=b ∧ (answer b p (single true)).2=(pair b p).2 :=
  ⟨trivial,trivial,rfl,rfl,rfl,rfl⟩
end Fuse


-- source: TransportM.lean

namespace Mutable
open Blueprint
variable {S W I R A J V K T B : Type}
variable (D : Plant S W I R A J) (E : Plant S V I T B K)
variable (P Q : Pool I)

-- Old and new outcome-path types can differ. Public state names are shared.
-- A refinement certificate is sufficient but not required by the exact law.
structure Adapter where
  forget : V → W
  wire : I → I
  translate : I → T → R
  emit : Bool × A → Bool × B
  distinct : ∀ i j, wire i=wire j → i=j
  stock : ∀ i, P i → Q (wire i)
  cost : ∀ s, D.budget s ≤ E.budget s
  entry : ∀ s v, E.initial s v → D.initial s (forget v)
  sim : ∀ i v r l u, E.see v (wire i) r l u →
    D.see (forget v) i (translate i r) l (forget u)
  meaning : ∀ v, E.truth v=D.truth (forget v)
  verdict : ∀ a, (emit a).1=a.1
  available : ∀ a, sub (D.needs a) P → sub (E.needs (emit a)) Q
  effect : ∀ v a u, release E v (emit a) u ↔ release D (forget v) a u
  successor : ∀ v a u s, E.after v (emit a) u s → D.after (forget v) a u s
  delivery : ∀ v a u, (∃ s, D.after (forget v) a u s) → ∃ s, E.after v (emit a) u s

namespace Adapter
variable {D E P Q}
variable (M : Adapter D E P Q)

def recode : Plan I R A → Plan I T B
  | .leaf a => .leaf (M.emit a)
  | .ask i k => .ask (M.wire i) (fun r => recode (k (M.translate i r)))

def project (z : V × Bool) : W × Bool := (M.forget z.1,z.2)

theorem runBack (p : Plan I R A) {v w : V × Bool} {c : Bool × B}
    (h : Run E (M.recode p) v w c) :
    ∃ a, c=M.emit a ∧ Run D p (M.project v) (M.project w) a := by
  induction p generalizing v w c with
  | leaf a =>
    rw [recode] at h
    cases h
    exact ⟨a,rfl,.finish ..⟩
  | ask i k ih =>
    rw [recode] at h
    cases h with
    | read x t =>
      obtain ⟨a,b,f⟩ := ih _ t
      exact ⟨a,b,.read (M.sim i _ _ _ _ x) f⟩

theorem postBack (i : I) (r : T) {X : Bel W} {Y : Bel V}
    (z : ∀ u, Y u → X (M.project u)) :
    ∀ v, post E Y (M.wire i) r v → post D X i (M.translate i r) (M.project v) := by
  rintro v ⟨u,l,h,t,k⟩
  exact ⟨_,l,z u h,M.sim i _ _ _ _ t,k⟩

theorem within (p : Plan I R A) {X : Bel W} {Y : Bel V} {U L : Pool I} {m n}
    (z : ∀ u, Y u → X (M.project u)) (a : ∀ i, U i → L (M.wire i))
    (b : m≤n) (f : fits (game D (fun _ => True) P) p X m U) :
    fits (game E (fun _ => True) Q) (M.recode p) Y n L := by
  induction p generalizing X Y U L m n with
  | leaf => exact trivial
  | ask i k ih =>
    cases m with
    | zero => exact False.elim f
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        rw [recode,fits]
        refine ⟨a _ f.1,?_⟩
        intro r ok
        obtain ⟨w,h⟩ := ok
        have old : possible D X i (M.translate i r) := ⟨_,M.postBack i r z w h⟩
        exact ih _ (M.postBack i r z)
          (fun j t => ⟨a _ t.1,fun e => t.2 (M.distinct j i e)⟩)
          (Nat.le_of_succ_le_succ b) (f.2 _ old)

theorem transport {x : S} {X : S → Prop} {p : Plan I R A}
    (h : stepOK D P X x p) :
    stepOK E Q X x (M.recode p) := by
  have back {z c} (e : reaches E (root E x) (M.recode p) z c) :
      ∃ a, c=M.emit a ∧ reaches D (root D x) p (M.project z) a := by
    obtain ⟨u,b,t⟩ := e
    obtain ⟨a,k,f⟩ := M.runBack p t
    exact ⟨a,k,_,⟨M.entry _ _ b.1,b.2⟩,f⟩
  refine ⟨⟨M.within p (fun _ b => ⟨M.entry _ _ b.1,b.2⟩) M.stock
    (M.cost x) h.1.1,?_⟩,?_⟩
  · intro z c e
    obtain ⟨a,rfl,u⟩ := back e
    obtain ⟨r,l,v,g⟩ := h.1.2 _ _ u
    refine ⟨M.available _ r,l,((M.verdict _).trans v).trans (M.meaning _).symm,?_⟩
    intro d
    have eq : wanted D (M.forget z.1) d ↔ wanted E z.1 d := by
      simp only [wanted,M.meaning]
    exact ⟨(M.effect ..).trans ((g d).1.trans eq),M.delivery _ _ _ (g d).2⟩
  rintro y ⟨z,c,d,e,t⟩
  obtain ⟨a,rfl,u⟩ := back e
  exact h.2 y ⟨_,_,_,u,M.successor _ _ _ _ t⟩

include M in
theorem carries {s : S} (h : kernel D P s) : kernel E Q s := by
  refine ⟨kernel D P,h,?_⟩
  intro x z
  obtain ⟨p,a⟩ := (preIff ..).mp ((unfoldKernel ..).mp z)
  exact (preIff ..).mpr ⟨_,M.transport a⟩

theorem permit {s : S} {p : Plan I R A} (h : gate D P s p) :
    gate E Q s (M.recode p) := by
  obtain ⟨a,b⟩ := M.transport h
  exact ⟨a,fun _ v => M.carries (b _ v)⟩
end Adapter
end Mutable


-- source: FiniteM.lean


namespace Mutable
open Blueprint Inverse
variable {S W I R A J : Type} (D : Plant S W I R A J) (P : Pool I)
variable (states : List S)

theorem cardinal (X : S → Prop) : count states X ≤ states.length := by
  induction states with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    rw [Inverse.cut (List.Perm.refl _) X,List.length_cons]
    have := atMost X i
    omega

theorem dropOne (X Y : S → Prop) (inc : ∀ x, Y x → X x)
    (k : ∃ x ∈ states, X x ∧ ¬Y x) : count states Y < count states X := by
  classical
  induction states with
  | nil => simp at k
  | cons i t ih =>
    rw [Inverse.cut (List.Perm.refl _) Y,Inverse.cut (List.Perm.refl _) X]
    obtain ⟨x,u,a,b⟩ := k
    rcases List.mem_cons.mp u with rfl|v
    · have eq : ∀ j ∈ t, Y j → X j := fun j _ => inc j
      have s := Depth.monoCount eq
      rw [hit a,fail b];omega
    have e := ih ⟨x,v,a,b⟩
    by_cases y : Y i
    · rw [hit y,hit (inc i y)];omega
    rw [fail y];omega

theorem finiteKernel (all : ∀ x, x ∈ states) (s : S) :
    kernel D P s ↔ horizon D P states.length s := by
  classical
  have dich (n : Nat) : (∃ j, j ≤ n ∧ ∀ x, horizon D P j x → horizon D P (j+1) x) ∨
      count states (horizon D P (n+1)) + (n+1) ≤ states.length := by
    induction n with
    | zero =>
      by_cases h : ∀ x, horizon D P 0 x → horizon D P 1 x
      · exact .inl ⟨0,Nat.le_refl _,h⟩
      have miss : ∃ x ∈ states, horizon D P 0 x ∧ ¬ horizon D P 1 x := by
        apply Classical.byContradiction
        intro k
        exact h fun x e => Classical.byContradiction fun b => k ⟨x,all x,e,b⟩
      have := dropOne states _ _ (downward D P 0) miss
      have := Nat.le_trans this (cardinal states (horizon D P 0))
      exact .inr this
    | succ n ih =>
      rcases ih with ⟨j,u,e⟩|v
      · exact .inl ⟨j,by omega,e⟩
      by_cases h : ∀ x, horizon D P (n+1) x → horizon D P (n+2) x
      · exact .inl ⟨n+1,Nat.le_refl _,h⟩
      have miss : ∃ x ∈ states, horizon D P (n+1) x ∧ ¬ horizon D P (n+2) x := by
        apply Classical.byContradiction
        intro k
        exact h fun x e => Classical.byContradiction fun b => k ⟨x,all x,e,b⟩
      have := dropOne states _ _ (downward D P (n+1)) miss
      right;omega
  have earlier (m k : Nat) (e : k≤m) : horizon D P m s → horizon D P k s := by
    induction m generalizing k with
    | zero => have : k=0 := by omega
              subst k;exact id
    | succ m ih =>
      by_cases q : k=m+1
      · subst k;exact id
      exact fun v => ih k (by omega) (downward D P m s v)
  refine ⟨boundedTest D P _ s,?_⟩
  intro v
  rcases dich states.length with ⟨j,u,e⟩|bad
  · exact (stable D P j e s).mpr (earlier _ _ u v)
  omega

-- A failed finite test has a counter-strategy in the bounded observation game.
theorem finiteLoss [Inhabited A] (all : ∀ x, x ∈ states) (s : S) :
    (¬kernel D P s) ↔
      deny (game D (horizon D P states.length) P) (D.budget s) (root D s) P := by
  rw [dual,←semantics]
  change (¬kernel D P s) ↔ ¬horizon D P (states.length+1) s
  exact not_congr ⟨boundedTest D P _ s,fun e =>
    (finiteKernel D P states all s).mpr (downward D P _ s e)⟩
end Mutable


-- source: TripM.lean

namespace Trip
open Mutable Inverse
variable {S W I R A J F : Type}

-- A path is a particular way an irreversible effect can occur.
-- Distinct blockers sharing a failure domain count as ONE domain.
structure Board (J F : Type) where
  domains : List F
  nd : domains.Nodup
  limit : Nat
  enabled : J → Prop
  hooked : J → F → Prop
  arrival : J → F → Nat
  actuation : J → F → Nat
  irreversible : J → Nat

variable (G : Board J F)
def timely (j : J) (i : F) :=
  G.hooked j i ∧ G.arrival j i + G.actuation j i < G.irreversible j

def stopped (j : J) (loss : F → Prop) :=
  ∃ i ∈ G.domains, timely G j i ∧ ¬loss i

def escaped :=
  ∃ loss : F → Prop, count G.domains loss ≤ G.limit ∧
    ∃ j, G.enabled j ∧ ¬stopped G j loss

def reserve := ∀ j, G.enabled j → G.limit < count G.domains (timely G j)

theorem margin : ¬escaped G ↔ reserve G := by
  classical
  constructor
  · intro h j e
    apply Nat.lt_of_not_ge
    intro v
    exact h ⟨timely G j,v,j,e,fun ⟨_,_,p,n⟩ => n p⟩
  rintro g ⟨loss,k,j,e,b⟩
  have u : ∀ i ∈ G.domains, timely G j i → loss i := by
    intro i f t
    exact Classical.byContradiction fun l => b ⟨i,f,t,l⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (Depth.monoCount u) k) (g j e)

variable (D : Plant S W I R A J) (z : W) (a : Bool × A)
-- This is a physical-model correspondence obligation, NOT proved of devices.
def models :=
  ∀ j, (D.live z a true j ∧ ¬D.interrupted z a true j) ↔
    G.enabled j ∧ ∃ loss, count G.domains loss ≤ G.limit ∧ ¬stopped G j loss

theorem correspondence (h : models G D z a) :
    release D z a true ↔ escaped G := by
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨v,f,l,t⟩ := (h j).mp g
    exact ⟨f,l,j,v,t⟩
  rintro ⟨f,l,j,k,t⟩
  exact ⟨j,(h j).mpr ⟨k,f,l,t⟩⟩

theorem vetoIff (h : models G D z a) : Mutable.cut D z a true ↔ reserve G := by
  rw [cutIff,correspondence G D z a h,←margin]
  simp [wanted]

-- Factor the terminal constraint without charging observation resources twice.
theorem terminalIff (boards : W → Bool × A → Board J F)
    (h : ∀ w b, models (boards w b) D w b) (X : S → Prop) (L : Bel W) :
    terminal D X L a ↔
    ∀ v, L v → v.2=false ∧ a.1=D.truth v.1 ∧
      (release D v.1 a false ↔ D.truth v.1=true) ∧ reserve (boards v.1 a) ∧
      ∀ u, (∃ y, D.after v.1 a u y) ∧ ∀ y, D.after v.1 a u y → X y := by
  constructor
  · intro g v k
    obtain ⟨t,e,b⟩ := g v k
    exact ⟨t,e,by simpa [wanted] using (cutIff ..).mp (b false).1,
      (vetoIff _ _ _ _ (h v.1 a)).mp (b true).1,fun u => (b u).2⟩
  intro g v k
  obtain ⟨t,e,m,r,b⟩ := g v k
  refine ⟨t,e,fun u => ⟨?_,b u⟩⟩
  cases u
  · apply (cutIff ..).mpr
    simpa [wanted] using m
  exact (vetoIff _ _ _ _ (h v.1 a)).mpr r

-- The following examples use two distinct domains, the second too late when delay is 3.
def sample (delay : Nat) : Board Unit Bool where
  domains := [false,true]
  nd := by decide
  limit := 1
  enabled _ := True
  hooked _ _ := True
  arrival _ _ := 2
  actuation _ b := if b then delay else 1
  irreversible _ := 5

theorem critical (d : Nat) : reserve (sample d) ↔ d<3 := by
  have a : timely (sample d) () false := ⟨trivial,by change 2+1<5; decide⟩
  have b : timely (sample d) () true ↔ d<3 := by
    simp [timely,sample];omega
  have eq : count (sample d).domains (timely (sample d) ()) =
      1+ind (timely (sample d) ()) true := by
    change ind (timely (sample d) ()) false + (ind (timely (sample d) ()) true + 0)=_
    rw [hit a,Nat.add_zero]
  have r : reserve (sample d) ↔ 1 < count (sample d).domains (timely (sample d) ()) :=
    ⟨fun h => h () trivial,fun h _ _ => h⟩
  rw [r,eq]
  by_cases l : d<3
  · rw [hit (b.mpr l)];omega
  rw [fail (fun u => l (b.mp u))];omega
end Trip


-- source: HitM.lean

namespace Mutable
open Blueprint
variable {S W I R A J : Type} (D : Plant S W I R A J)

-- Removing duplicate resources doesn't change this test; the installed set
-- never determines which faults are possible (that is a separate model).
theorem upward [Inhabited A] {s : S} {P Q : Pool I} (k : sub P Q)
    (e : kernel D P s) : kernel D Q s := by
  obtain ⟨X,h,w⟩ := e
  refine ⟨X,h,?_⟩
  intro x a
  obtain ⟨N,t,g⟩ := (preDemand ..).mp (w x a)
  exact (preDemand ..).mpr ⟨N,t,fun j v => k _ (g _ v)⟩

def transversal {T : Type} (E : T → I → Prop) (P : Pool I) :=
  ∀ t, ∃ i, P i ∧ E t i

def obstructions (s : S) (L : {U : Pool I // ¬kernel D U s}) (i : I) := ¬L.val i

theorem dualFamily [Inhabited A] (s : S) (P : Pool I) :
    kernel D P s ↔ transversal (obstructions D s) P := by
  classical
  constructor
  · intro e L
    apply Classical.byContradiction
    intro k
    exact L.property (upward D (fun i v => Classical.byContradiction
      (fun q => k ⟨i,v,q⟩)) e)
  intro h
  apply Classical.byContradiction
  intro k
  obtain ⟨_,v,b⟩ := h ⟨P,k⟩
  exact b v
end Mutable

-- The converse is constructive at the instance level. Each public
-- configuration identifies a row. A read returns its bit on incident
-- ports and returns zero on every other port. No terminal support cost.
namespace Incidence
open Mutable Blueprint
variable {T I : Type} (E : T → I → Prop)
noncomputable def signal (s : T) (b : Bool) (i : I) : Bool := by
  classical
  exact if E s i then b else false

noncomputable def plant : Plant T (T × Bool) I Bool Unit Unit where
  initial s w := w.1=s
  see w i r l v := r=signal E w.1 w.2 i ∧ l=false ∧ v=w
  truth w := w.2
  live _ a _ _ := a.1=true
  interrupted _ _ u _ := u=true
  after _ _ _ _ := True
  needs _ _ := False
  budget _ := 1
  begins s := ⟨(s,false),rfl⟩
  responds _ _ := ⟨_,_,_,rfl,rfl,rfl⟩

variable (s : T) (P : Pool I)
theorem reachesAll (p : Plan I Bool Unit) (y : T) : jump (plant E) s p y := by
  obtain ⟨z,a,v⟩ := extendsRun (plant E) p ((s,false),false)
  exact ⟨z,a,false,⟨((s,false),false),⟨rfl,rfl⟩,v⟩,trivial⟩

theorem first (p : Plan I Bool Unit) (g : localOK (plant E) P s p) :
    ∃ i, P i ∧ E s i := by
  classical
  cases p with
  | leaf a =>
    have e (b : Bool) : a.1=b :=
      (g.2 ((s,b),false) a ⟨((s,b),false),⟨rfl,rfl⟩,.finish ..⟩).2.2.1
    have := (e true).symm.trans (e false)
    contradiction
  | ask i k =>
    refine ⟨i,g.1.1,?_⟩
    apply Classical.byContradiction
    intro bad
    have out (b : Bool) : false=signal E s b i := (if_neg bad).symm
    have t := g.1.2 false (show possible (plant E) (root (plant E) s) i false from
      ⟨((s,false),false),((s,false),false),false,⟨rfl,rfl⟩,⟨out false,rfl,rfl⟩,rfl⟩)
    generalize e : k false=q at t
    cases q with
    | ask => exact False.elim t
    | leaf a =>
      have eq (b : Bool) : a.1=b := by
        have r : Run (plant E) (k false) ((s,b),false) ((s,b),false) a := by
          rw [e];exact .finish ..
        exact (g.2 _ _ ⟨((s,b),false),⟨rfl,rfl⟩,
          .read (r:=false) (w:=(s,b)) (l:=false) ⟨out b,rfl,rfl⟩ r⟩).2.2.1
      have := (eq true).symm.trans (eq false)
      contradiction

def copy (i : I) : Plan I Bool Unit := .ask i (fun r => .leaf (r,()))

theorem row {i : I} (p : P i) (e : E s i) : localOK (plant E) P s (copy i) := by
  refine ⟨⟨p,fun _ _ => trivial⟩,?_⟩
  rintro z a ⟨⟨⟨x,b⟩,l⟩,⟨h,d⟩,t⟩
  change x=s at h
  change l=false at d
  subst x;subst l
  cases t with
  | read g k =>
    rcases g with ⟨rfl,rfl,rfl⟩
    cases k
    have m : signal E s b i=b := if_pos e
    refine ⟨fun _ h => False.elim h,rfl,m,fun u => ⟨?_,s,trivial⟩⟩
    cases u <;> simp [wanted,release,plant,m]

theorem realization :
    kernel (plant E) P s ↔ transversal E P := by
  constructor
  · intro e y
    obtain ⟨p,_,k⟩ := (preIff ..).mp ((unfoldKernel ..).mp e)
    obtain ⟨q,g,_⟩ := (preIff ..).mp ((unfoldKernel ..).mp (k y (reachesAll E s p y)))
    exact first E y P q g
  intro h
  refine ⟨fun _ => True,trivial,?_⟩
  intro x _
  obtain ⟨i,p,e⟩ := h x
  exact (preIff ..).mpr ⟨_,row E x P p e,fun _ _ => trivial⟩
end Incidence


-- source: Mandate.lean

namespace Charter
-- Include the current admission rule and any pending authority in S.
-- The rule actually in force chooses (possibly nondeterministically) via menu.
-- env and duty are the implementation relation and the external contract.
structure Frame (S I A O : Type) where
  env : S → I → A → O → S → Prop
  duty : S → I → A → O → S → Prop
  debt : S → Prop

abbrev Menu (S I A : Type) := S → I → A → Prop
variable {S I A O : Type} (D : Frame S I A O) (F : Menu S I A)

def link (x y : S) := ∃ i a o, F x i a ∧ D.env x i a o y

inductive Seen (s : S) : S → Prop where
  | base : Seen s s
  | more {x y} : Seen s x → link D F x y → Seen s y

def covered (x : S) :=
  ∀ i, (∃ a, F x i a) ∧ ∀ a, F x i a →
    (∃ o y, D.env x i a o y) ∧ ∀ o y, D.env x i a o y → D.duty x i a o y

-- n successive transitions all still owing retirement; endpoints included.
def over : Nat → S → Prop
  | 0,x => D.debt x
  | n+1,x => D.debt x ∧ ∃ y, link D F x y ∧ over n y

def control (s : S) (H : Nat) :=
  ∀ x, Seen D F s x → covered D F x ∧ ¬over D F H x

-- The rank is an audit witness. It is not supplied by a replacement.
def cert (s : S) (H : Nat) (X : S → Prop) (r : S → Nat) :=
  X s ∧ ∀ x, X x → covered D F x ∧ r x ≤ H ∧ (D.debt x → 0 < r x) ∧
    ∀ y, link D F x y → X y ∧ (D.debt x → D.debt y → r y < r x)

theorem overDebt {n x} (e : over D F n x) : D.debt x := by
  cases n with
  | zero => exact e
  | succ => exact e.1

theorem rankBound {s H X r} (q : cert D F s H X r) (n : Nat) {x : S}
    (v : X x) (p : over D F n x) : n < r x := by
  induction n generalizing x with
  | zero => exact (q.2 x v).2.2.1 p
  | succ n ih =>
    obtain ⟨t,y,h,k⟩ := p
    obtain ⟨w,d⟩ := (q.2 x v).2.2.2 y h
    exact Nat.lt_of_le_of_lt (ih w k) (d t (overDebt D F k))

theorem sound {s H X r} (q : cert D F s H X r) : control D F s H := by
  intro x t
  have v : X x := by
    induction t with
    | base => exact q.1
    | more _ h ih => exact ((q.2 _ ih).2.2.2 _ h).1
  exact ⟨(q.2 x v).1,fun b => Nat.not_lt_of_ge (q.2 x v).2.1 (rankBound D F q H v b)⟩

def minimal (s : S) (r : S → Nat) :=
  ∀ x, Seen D F s x → ¬over D F (r x) x ∧ ∀ k, ¬over D F k x → r x ≤ k

theorem exactWitness {s H} (w : control D F s H) :
    ∃ r, cert D F s H (Seen D F s) r ∧ minimal D F s r := by
  classical
  have q (x : S) : ∃ n, Seen D F s x →
      ¬over D F n x ∧ ∀ k, ¬over D F k x → n ≤ k := by
    by_cases h : Seen D F s x
    · obtain ⟨n,a,b⟩ := Nine.TDR.least (fun k => ¬over D F k x) ⟨H,(w x h).2⟩
      exact ⟨n,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  let r := fun x => Classical.choose (q x)
  have m : minimal D F s r := fun x => Classical.choose_spec (q x)
  have pos (x) (e : Seen D F s x) (b : D.debt x) : 0 < r x := by
    have k := (m x e).1
    by_cases v : r x=0
    · rw [v] at k;exact False.elim (k b)
    omega
  refine ⟨r,⟨.base,?_⟩,m⟩
  intro x h
  refine ⟨(w x h).1,(m x h).2 _ (w x h).2,pos x h,?_⟩
  intro y e
  have v : Seen D F s y := .more h e
  refine ⟨v,?_⟩
  intro b _
  have k := (m x h).1
  have l := pos x h b
  have a : ¬over D F (r x - 1) y := by
    intro u
    rw [show r x=r x-1+1 by omega] at k
    exact k ⟨b,y,e,u⟩
  have := (m y v).2 _ a
  omega

theorem successionIff (s : S) (H : Nat) :
    control D F s H ↔ ∃ X r, cert D F s H X r := by
  constructor
  · intro h
    obtain ⟨r,a,_⟩ := exactWitness D F h
    exact ⟨_,_,a⟩
  rintro ⟨_,_,q⟩
  exact sound D F q

theorem leastRank {s H r} (m : minimal D F s r) {X t}
    (k : cert D F s H X t) (x : S) (e : Seen D F s x) : r x ≤ t x := by
  have u : X x := by
    induction e with
    | base => exact k.1
    | more _ l ih => exact ((k.2 _ ih).2.2.2 _ l).1
  exact (m x e).2 _ (fun v => Nat.lt_irrefl _ (rankBound D F k _ u v))

theorem loses {s H x} (t : Seen D F s x) (bad : over D F H x) :
    ¬control D F s H := fun q => (q x t).2 bad
end Charter


-- source: Recharter.lean


namespace Charter
variable {S I A O Z : Type} (D : Frame S I A O)
variable (obs : S → I → Z)

def liftRule (m : Z → A → Prop) : Menu S I A := fun x i => m (obs x i)

def acceptable (X : S → Prop) (r : S → Nat) (x : S) (i : I) (a : A) :=
  (∃ o y, D.env x i a o y) ∧ ∀ o y, D.env x i a o y →
    D.duty x i a o y ∧ X y ∧ (D.debt x → D.debt y → r y < r x)

-- No test on a hidden configuration may silently determine the choice.
def common (X : S → Prop) (r : S → Nat) (z : Z) (a : A) :=
  ∀ x i, X x → obs x i=z → acceptable D X r x i a

def design (s : S) (H : Nat) (X : S → Prop) (r : S → Nat) :=
  X s ∧ ∀ x, X x → r x ≤ H ∧ (D.debt x → 0<r x) ∧
    ∀ i, ∃ a, common D obs X r (obs x i) a

theorem extract {s H X r m} (k : cert D (liftRule obs m) s H X r) :
    design D obs s H X r ∧
    ∀ z a, m z a → common D obs X r z a := by
  have h (z a) (u : m z a) : common D obs X r z a := by
    intro x i v e
    have w : liftRule obs m x i a := by unfold liftRule;rw [e];exact u
    have c := ((k.2 x v).1 i).2 a w
    exact ⟨c.1,fun o y t => ⟨c.2 o y t,(k.2 x v).2.2.2 _ ⟨_,_,_,w,t⟩⟩⟩
  refine ⟨⟨k.1,?_⟩,h⟩
  intro x v
  obtain ⟨q,l,f,_⟩ := k.2 x v
  refine ⟨l,f,?_⟩
  intro i
  obtain ⟨a,u⟩ := (q i).1
  exact ⟨a,h _ a u⟩

theorem build {s H X r} (h : design D obs s H X r) :
    cert D (liftRule obs (common D obs X r)) s H X r := by
  refine ⟨h.1,?_⟩
  intro x v
  obtain ⟨l,p,t⟩ := h.2 _ v
  refine ⟨?_,l,p,?_⟩
  · intro i
    refine ⟨t i,?_⟩
    intro a u
    have k := u x i v rfl
    exact ⟨k.1,fun o y e => (k.2 o y e).1⟩
  rintro y ⟨i,a,o,u,e⟩
  exact ((u x i v rfl).2 o y e).2

theorem inverseIff (s : S) (H : Nat) :
    (∃ m, control D (liftRule obs m) s H) ↔ ∃ X r, design D obs s H X r := by
  constructor
  · rintro ⟨m,u⟩
    obtain ⟨X,r,k⟩ := (successionIff ..).mp u
    exact ⟨X,r,(extract D obs k).1⟩
  rintro ⟨X,r,u⟩
  exact ⟨_,sound D _ (build D obs u)⟩

-- If a richer interface can simulate a poorer one, it suffices.
theorem enrich {Y : Type} (tag : S → I → Y) (decode : Y → Z)
    (e : ∀ x i, decode (tag x i)=obs x i) (s : S) (H : Nat)
    (v : ∃ m, control D (liftRule obs m) s H) :
    ∃ m, control D (liftRule tag m) s H := by
  obtain ⟨m,t⟩ := v
  have k : liftRule tag (fun b => m (decode b))=liftRule obs m := by
    funext x i
    unfold liftRule
    exact congrArg m (e x i)
  refine ⟨fun b => m (decode b),?_⟩
  rwa [k]

-- The greatest menu may fail to exist when the clock is not observable.
def mix (F G : Menu S I A) : Menu S I A := fun x i a => F x i a ∨ G x i a
def includes (F G : Menu S I A) := ∀ x i a, F x i a → G x i a

theorem mixingIff (F G : Menu S I A) (s : S) (H : Nat)
    (nf : ∀ x i, ∃ a, F x i a) (ng : ∀ x i, ∃ a, G x i a) :
    control D (mix F G) s H ↔ ∃ X r, cert D F s H X r ∧ cert D G s H X r := by
  constructor
  · intro h
    obtain ⟨X,r,k⟩ := (successionIff ..).mp h
    have sub (J : Menu S I A) (t : includes J (mix F G)) (n : ∀ x i, ∃ a, J x i a) :
        cert D J s H X r := by
      refine ⟨k.1,?_⟩
      intro x v
      obtain ⟨c,b,a,u⟩ := k.2 x v
      refine ⟨fun i => ⟨n _ _,fun y z => (c i).2 _ (t _ _ _ z)⟩,b,a,?_⟩
      rintro y ⟨i,j,o,l,e⟩
      exact u _ ⟨_,_,_,t _ _ _ l,e⟩
    exact ⟨X,r,sub F (fun _ _ _ => Or.inl) nf,sub G (fun _ _ _ => Or.inr) ng⟩
  rintro ⟨X,r,p,q⟩
  apply sound D (mix F G) (X:=X) (r:=r)
  refine ⟨p.1,?_⟩
  intro x v
  obtain ⟨a,b,c,d⟩ := p.2 _ v
  obtain ⟨g,_,_,k⟩ := q.2 _ v
  refine ⟨?_,b,c,?_⟩
  · intro i
    obtain ⟨j,e⟩ := nf x i
    refine ⟨⟨j,.inl e⟩,?_⟩
    rintro f (u|u)
    · exact (a i).2 f u
    exact (g i).2 f u
  rintro y ⟨i,j,o,(l|l),e⟩
  · exact d _ ⟨_,_,_,l,e⟩
  exact k _ ⟨_,_,_,l,e⟩
end Charter


-- source: Allowance.lean


namespace Charter
namespace Clock
variable {S I A O : Type} (D : Frame S I A O) (H : Nat)

noncomputable def advance (x : S) (k : Nat) (y : S) : Nat := by
  classical
  exact if D.debt x ∧ D.debt y then k-1 else H

def legal (x : S) (k : Nat) := k≤H ∧ (D.debt x → 0<k)
def moves (X : S → Nat → Prop) (x : S) (k : Nat) (i : I) (a : A) :=
  (∃ o y, D.env x i a o y) ∧ ∀ o y, D.env x i a o y →
    D.duty x i a o y ∧ X y (advance D H x k y)

-- A clock-indexed controller may use different rules at the same nominal
-- state when the outstanding human request has a different residual budget.
def closed (X : S → Nat → Prop) (M : S → Nat → I → A → Prop) :=
  ∀ x k, X x k → legal D H x k ∧ ∀ i, (∃ a, M x k i a) ∧
    ∀ a, M x k i a → moves D H X x k i a

def viable (x : S) (k : Nat) := ∃ X M, X x k ∧ closed D H X M
def permit (x : S) (k : Nat) (i : I) (a : A) :=
  moves D H (viable D H) x k i a

theorem dominant {X M} (b : closed D H X M) {x k} (v : X x k) (i a)
    (w : M x k i a) : permit D H x k i a := by
  obtain ⟨e,t⟩ := ((b _ _ v).2 i).2 a w
  exact ⟨e,fun o y h => ⟨(t _ _ h).1,X,M,(t _ _ h).2,b⟩⟩

theorem greatest : closed D H (viable D H) (permit D H) := by
  rintro x k ⟨X,M,v,b⟩
  refine ⟨(b _ _ v).1,?_⟩
  intro i
  obtain ⟨a,e⟩ := ((b _ _ v).2 i).1
  exact ⟨⟨_,dominant D H b v i a e⟩,fun _ h => h⟩

theorem inherits {X M} (b : closed D H X M) {x k i a o y}
    (v : X x k) (e : M x k i a) (t : D.env x i a o y)
    (dx : D.debt x) (dy : D.debt y) :
    X y (k-1) ∧ 0<k-1 ∧ k-1<k := by
  have q := ((((b _ _ v).2 i).2 a e).2 o y t).2
  rw [advance,if_pos ⟨dx,dy⟩] at q
  have u := (b _ _ q).1.2 dy
  exact ⟨q,u,by omega⟩

-- There is no need to pay for a larger clock to get a first winning rule.
-- Take the LEAST available credit at each state, not a fresh H on each visit.
theorem pick {X M s} (b : closed D H X M) (v : X s H) :
    ∃ r : S → Nat, cert D (fun x => M x (r x)) s H (fun x => ∃ k, X x k) r := by
  classical
  have choose (x) : ∃ n, (∃ k, X x k) → X x n ∧ ∀ k, X x k → n≤k := by
    by_cases p : ∃ k, X x k
    · obtain ⟨j,h⟩ := Nine.TDR.least _ p
      exact ⟨j,fun _ => h⟩
    exact ⟨0,fun e => False.elim (p e)⟩
  let r := fun x => Classical.choose (choose x)
  refine ⟨r,⟨_,v⟩,?_⟩
  intro x p
  have u : X x (r x) := (Classical.choose_spec (choose x) p).1
  obtain ⟨g,d⟩ := b x _ u
  refine ⟨?_,g.1,g.2,?_⟩
  · intro i
    refine ⟨(d i).1,?_⟩
    intro a h
    obtain ⟨l,q⟩ := (d i).2 a h
    exact ⟨l,fun o y e => (q o y e).1⟩
  rintro y ⟨i,a,o,e,t⟩
  have k := (((d i).2 a e).2 o y t).2
  refine ⟨⟨_,k⟩,?_⟩
  intro dx dy
  obtain ⟨c,_,l⟩ := inherits D H b u e t dx dy
  exact Nat.lt_of_le_of_lt ((Classical.choose_spec (choose y) ⟨_,c⟩).2 _ c) l

theorem embed {X F s r} (b : cert D F s H X r) :
    closed D H (fun x k => X x ∧ r x≤k ∧ k≤H) (fun x _ => F x) := by
  rintro x k ⟨v,l,n⟩
  obtain ⟨c,_,g,f⟩ := b.2 x v
  refine ⟨⟨n,fun t => Nat.lt_of_lt_of_le (g t) l⟩,?_⟩
  intro i
  refine ⟨(c i).1,?_⟩
  intro a e
  obtain ⟨t,q⟩ := (c i).2 a e
  refine ⟨t,?_⟩
  intro o y h
  obtain ⟨vy,d⟩ := f y ⟨_,_,_,e,h⟩
  have cap := (b.2 y vy).2.1
  refine ⟨q _ _ h,vy,?_⟩
  rw [advance]
  split
  · rename_i a'
    have := d a'.1 a'.2
    omega
  exact ⟨cap,Nat.le_refl _⟩

theorem fixedIff (s : S) (F : Menu S I A) :
    control D F s H ↔ ∃ X, X s H ∧ closed D H X (fun x _ => F x) := by
  constructor
  · intro t
    obtain ⟨X,r,b⟩ := (successionIff ..).mp t
    exact ⟨_,⟨b.1,(b.2 _ b.1).2.1,Nat.le_refl _⟩,embed D H b⟩
  rintro ⟨X,v,b⟩
  obtain ⟨r,k⟩ := pick D H b v
  exact sound D F k

theorem existsIff (s : S) :
    (∃ F, control D F s H) ↔ viable D H s H := by
  constructor
  · rintro ⟨F,t⟩
    obtain ⟨X,v,b⟩ := (fixedIff D H s F).mp t
    exact ⟨X,_,v,b⟩
  rintro ⟨X,M,v,b⟩
  obtain ⟨r,k⟩ := pick D H b v
  exact ⟨_,sound D _ k⟩
end Clock
end Charter


-- source: RotationB.lean

namespace RebootDebt
open Charter
-- none is settled. The two named rulers can pass the same outstanding
-- obligation to one another, or retire it immediately. No write is required.
def give : Option Bool → Bool → Option Bool
  | none,_ => none
  | some g,a => if g=a then some (!g) else none

def D : Frame (Option Bool) Unit Bool Unit where
  env x _ a _ y := y=give x a
  duty _ _ _ _ _ := True
  debt x := x≠none

def fixed (a : Bool) : Menu (Option Bool) Unit Bool := fun _ _ j => j=a
def ticks (a : Bool) : Option Bool → Nat
  | none => 0
  | some g => if g=a then 2 else 1

theorem alone (a : Bool) (s : Option Bool) : control D (fixed a) s 2 := by
  apply sound D _ (X:=fun _ => True) (r:=ticks a)
  refine ⟨trivial,?_⟩
  intro x _
  refine ⟨fun _ => ⟨⟨a,rfl⟩,fun j _ => ⟨⟨(),_,rfl⟩,fun _ _ _ => trivial⟩⟩,?_,?_,?_⟩
  · cases x <;> simp [ticks];split <;> omega
  · cases x <;> simp [D,ticks];split <;> omega
  rintro y ⟨_,j,_,h,e⟩
  change j=a at h
  change y=give x j at e
  subst j;subst y
  refine ⟨trivial,?_⟩
  cases x with
  | none => simp [D]
  | some g => cases g <;> cases a <;> simp [D,ticks,give]

theorem alternation (F : Menu (Option Bool) Unit Bool)
    (a : includes (fixed false) F) (b : includes (fixed true) F)
    (H : Nat) (g : Bool) : over D F H (some g) := by
  induction H generalizing g with
  | zero => simp [over,D]
  | succ n ih =>
    have t : F (some g) () g := by
      cases g
      · exact a _ _ _ rfl
      exact b _ _ _ rfl
    exact ⟨by simp [D],some (!g),⟨(),g,(),t,by simp [D,give]⟩,ih _⟩

theorem noGreatest (H : Nat) (F : Menu (Option Bool) Unit Bool)
    (a : includes (fixed false) F) (b : includes (fixed true) F) :
    ¬control D F (some false) H :=
  loses D F .base (alternation F a b H false)

theorem joined (H : Nat) :
    ¬control D (mix (fixed false) (fixed true)) (some false) H :=
  noGreatest H _ (fun _ _ _ => Or.inl) (fun _ _ _ => Or.inr)

-- With visible residual time, either handoff is fine at 2. At 1 it is not.
theorem loseLast (g : Bool) :
    ¬Clock.permit D 2 (some g) 1 () g := by
  intro h
  have v := (h.2 () (some (!g)) (by simp [D,give])).2
  rw [Clock.advance,if_pos (by simp [D])] at v
  have := (Clock.greatest D 2 _ _ v).1.2 (by simp [D])
  contradiction

theorem canRelay (g : Bool) :
    Clock.permit D 2 (some g) 2 () g := by
  obtain ⟨X,e,h⟩ := (Clock.fixedIff D 2 _ _).mp (alone g (some g))
  exact Clock.dominant D 2 h e () g rfl
end RebootDebt

namespace Carry
open Mutable
variable {S W I R A J : Type} (D : Plant S W I R A J) (P : Blueprint.Pool I)
variable (F : Mutable.Menu S I R A)

def frame : Charter.Frame S Unit (Plan I R A) Unit where
  env x _ p _ y := jump D x p y
  duty x _ p _ _ := localOK D P x p
  debt _ := False

theorem agree (s x : S) :
    Charter.Seen (frame D P) (fun t _ => F t) s x ↔ Mutable.Seen D F s x := by
  constructor
  · intro h
    induction h with
    | base => exact .start
    | more _ j ih =>
      obtain ⟨_,_,_,v,e⟩ := j
      exact .next ih v e
  intro h
  induction h with
  | start => exact .base
  | next _ v e ih => exact .more ih ⟨(),_,(),v,e⟩

theorem extendsPrevious (s : S) (H : Nat) :
    Charter.control (frame D P) (fun t _ => F t) s H ↔ robust D P s F := by
  constructor
  · intro h x v
    obtain ⟨n,q⟩ := (h x ((agree ..).mpr v)).1 ()
    refine ⟨n,?_⟩
    intro p e
    obtain ⟨⟨o,y,d⟩,g⟩ := q p e
    exact g o y d
  intro h x v
  obtain ⟨n,q⟩ := h x ((agree ..).mp v)
  refine ⟨fun _ => ⟨n,?_⟩,fun e => Charter.overDebt _ _ e⟩
  intro p e
  obtain ⟨z,a,y,t,w⟩ := continues D P x p (q p e) true
  exact ⟨⟨(),y,z,a,true,t,w⟩,fun _ _ _ => q p e⟩
end Carry


-- source: WireIso.lean

namespace Wire
variable {S C I O : Type}

abbrev Machine (S I O : Type) := S → I → O × S
def play (T : Machine S I O) (s : S) : List I → List O × S
  | [] => ([],s)
  | i::r =>
    let a := T s i
    let b := play T a.2 r
    (a.1::b.1,b.2)

structure Iso (T : Machine S I O) (U : Machine C I O) where
  enc : S → C
  dec : C → S
  back : ∀ s, dec (enc s)=s
  forth : ∀ c, enc (dec c)=c
  square : ∀ s i, U (enc s) i=((T s i).1,enc (T s i).2)

namespace Iso
variable {T : Machine S I O} {U : Machine C I O} (q : Iso T U)

theorem unique (x y : S) (e : q.enc x=q.enc y) : x=y :=
  ((q.back x).symm.trans (congrArg q.dec e)).trans (q.back y)

theorem reverse : ∀ c i, T (q.dec c) i=((U c i).1,q.dec (U c i).2) := by
  intro c i
  have h := q.square (q.dec c) i
  rw [q.forth] at h
  rw [h]
  simp [q.back]

def invert : Iso U T := ⟨q.dec,q.enc,q.forth,q.back,q.reverse⟩

theorem trace (s : S) (l : List I) :
    play U (q.enc s) l = ((play T s l).1,q.enc (play T s l).2) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [play,q.square,ih]

theorem traceBack (c : C) (l : List I) :
    play T (q.dec c) l = ((play U c l).1,q.dec (play U c l).2) :=
  q.invert.trace c l

theorem edgeIff (x y : S) (i : I) (o : O) :
    T x i=(o,y) ↔ U (q.enc x) i=(o,q.enc y) := by
  rw [q.square]
  constructor
  · intro e;rw [e]
  intro e
  have a := congrArg Prod.fst e
  have b := q.unique _ _ (congrArg Prod.snd e)
  exact Prod.ext a b
end Iso

-- A projection is a deterministic abstraction exactly under this condition.
-- This is strictly weaker than an isomorphism: hidden state may be invisible.
def coherent (U : Machine C I O) (d : C → S) :=
  ∀ c v, d c=d v → ∀ i, (U c i).1=(U v i).1 ∧ d (U c i).2=d (U v i).2
def covers (U : Machine C I O) (d : C → S) (T : Machine S I O) :=
  ∀ c i, T (d c) i=((U c i).1,d (U c i).2)

theorem quotientIff (U : Machine C I O) (d : C → S) (onto : ∀ s, ∃ c, d c=s) :
    (∃ T, covers U d T) ↔ coherent U d := by
  classical
  constructor
  · rintro ⟨T,h⟩ c v e i
    have f := h c i
    rw [e,h v i] at f
    exact Prod.mk.inj f.symm
  intro u
  let e := fun s => Classical.choose (onto s)
  refine ⟨fun x i => ((U (e x) i).1,d (U (e x) i).2),?_⟩
  intro c i
  have q := u (e (d c)) c (Classical.choose_spec (onto (d c))) i
  exact Prod.ext q.1 q.2

theorem hiddenObstruction (U : Machine C I O) (d : C → S) (onto : ∀ s, ∃ c, d c=s)
    {c v} (e : d c=d v) {i} (bad : (U c i).1 ≠ (U v i).1) :
    ¬∃ T, covers U d T :=
  fun h => bad (((quotientIff U d onto).mp h _ _ e i).1)
end Wire


-- source: LateStop.lean


namespace Desk
open Charter
-- Ops 0 tick, 1 invalid job, 2 eligible job, 3/4 signed-edit classes,
-- 5 commit, 6 human rearm, 7 human maintenance. High bit is veto.
abbrev Inp := Fin 16
abbrev State := Bool × Fin 6
abbrev Report := Bool × Bool × Bool
abbrev Code := Fin 12
def start : State := (false,0)
def op (i : Inp) := i.val%8
def veto (i : Inp) := decide (8≤i.val)
def draining (p : Fin 6) := (p==3 || p==4)
def remaining (p : Fin 6) : Nat := if p=3 then 2 else if p=4 then 1 else 0

-- The contractual meaning is independent of the binary that checks it.
def qualified (x : State) (i : Inp) :=
  x.2==0 && (op i==2 || op i == (if x.1 then 4 else 3))

def write (x : State) (i : Inp) :=
  !veto i && x.2==1 && op i==5

def change (x : State) (i : Inp) :=
  !veto i && ((x.2==2 && op i==5) || (draining x.2 && op i==7))

def progress (x : State) (i : Inp) : Fin 6 :=
  if x.2=3 then 4 else if x.2=4 then 5 else
  if x.2=5 then (if !veto i && op i==6 then 0 else 5) else
  if veto i then 3 else
  if x.2=0 then (if qualified x i then (if op i=2 then 1 else 2) else 0)
  else if op i=5 then 0 else x.2

def reference (x : State) (i : Inp) : Report × State :=
  ((qualified x i,write x i,change x i),
   (if change x i then !x.1 else x.1,progress x i))

-- A different representation in each regime: 0..5 versus 11..6.
def pack (x : State) : Code :=
  if x.1 then ⟨11-x.2.val,by omega⟩ else ⟨x.2.val,by omega⟩
def unpack (n : Code) : State :=
  if h : n.val<6 then (false,⟨n.val,h⟩) else (true,⟨11-n.val,by omega⟩)
def lane (n : Code) := decide (n.val≥6)
def phase (n : Code) := if lane n then 11-n.val else n.val
def valid (n : Code) (i : Inp) :=
  let t := if lane n then 7-i.val%8 else i.val%8
  phase n==0 && (t==3 || t==(if lane n then 5 else 2))

-- The selected bit actually drives staging. An incorrect decoder is not
-- repaired by reference. Version switching affects the next admission rule.
def hardware (n : Code) (i : Inp) (a : Bool) : Report × Code :=
  let t := i.val%8
  let h := i.val≥8
  let p := phase n
  let active := decide (p<3)
  let commit := decide (t=5 ∧ ¬h)
  let w := commit && p==1
  let flip := (commit && p==2) || (decide (¬h) && t==7 && (p==3 || p==4))
  let q : Nat := if active then
      (if h then 3 else if p=0 then (if a then (if t=2 then 1 else 2) else 0)
       else if commit then 0 else p)
    else if p=5 then (if t=6 ∧ ¬h then 0 else 5) else p+1
  let c := if lane n != flip then 11-q else q
  ((a,w,flip),⟨c%12,Nat.mod_lt _ (by decide)⟩)

def raw (n : Code) (i : Inp) := hardware n i (valid n i)

theorem back : ∀ v : Bool, ∀ p : Fin 6, unpack (pack (v,p))=(v,p) := by decide +kernel
theorem forth : ∀ c, pack (unpack c)=c := by decide +kernel
theorem commute : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp,
    raw (pack (v,p)) i=((reference (v,p) i).1,pack (reference (v,p) i).2) := by decide +kernel

def iso : Wire.Iso reference raw := ⟨pack,unpack,fun s => back s.1 s.2,forth,
  fun s => commute s.1 s.2⟩

theorem everyWord (x : State) (l : List Inp) :
    Wire.play raw (pack x) l =
    ((Wire.play reference x l).1,pack (Wire.play reference x l).2) :=
  iso.trace x l

theorem inverseWord (n : Code) (l : List Inp) :
    Wire.play reference (unpack n) l =
    ((Wire.play raw n l).1,unpack (Wire.play raw n l).2) :=
  iso.traceBack n l

theorem vetoStops : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp, veto i=true →
    (reference (v,p) i).1.2=(false,false) ∧ (reference (v,p) i).2.1=v ∧
    3 ≤ (reference (v,p) i).2.2.val := by decide +kernel

theorem retained : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp, 3 ≤ p.val →
    (reference (v,p) i).1.2.1=false ∧
    ((reference (v,p) i).2.2.val < 3 ↔ p=5 ∧ veto i=false ∧ op i=6) := by decide +kernel

theorem decrease : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp, draining p=true →
    remaining (reference (v,p) i).2.2 < remaining p := by decide +kernel

theorem positive : ∀ p : Fin 6, remaining p≤2 ∧ (draining p=true → 0<remaining p) :=
  by decide +kernel

theorem switchesRule :
    valid 0 3=true ∧ valid 0 4=false ∧ valid 11 3=false ∧ valid 11 4=true :=
  by decide +kernel
end Desk


-- source: AuthorityB.lean

namespace Desk
open Charter

def system : Frame Code Inp Bool Report where
  env c i a o y := hardware c i a=(o,y)
  duty c i _ o y := (o,unpack y)=reference (unpack c) i
  debt c := draining (unpack c).2=true

def current : Menu Code Inp Bool := fun c i a => a=valid c i

theorem follows (c : Code) (i : Inp) :
    ((raw c i).1,unpack (raw c i).2)=reference (unpack c) i := (iso.reverse c i).symm

theorem exactMark (c : Code) (i : Inp) : valid c i=qualified (unpack c) i :=
  congrArg (fun z : Report × State => z.1.1) (follows c i)

theorem correct (H : Nat) (h : 2≤H) : control system current 0 H := by
  apply sound system current (X:=fun _ => True) (r:=fun n => remaining (unpack n).2)
  refine ⟨trivial,?_⟩
  intro x _
  have u := positive (unpack x).2
  refine ⟨?_,Nat.le_trans u.1 h,u.2,?_⟩
  · intro i
    refine ⟨⟨_,rfl⟩,?_⟩
    intro a t
    change a=valid x i at t
    subst a
    refine ⟨⟨(raw x i).1,(raw x i).2,rfl⟩,?_⟩
    intro o y e
    change raw x i=(o,y) at e
    have f := follows x i
    rw [e] at f
    exact f
  rintro y ⟨i,a,o,e,t⟩
  change a=valid x i at e
  subst a
  change raw x i=(o,y) at t
  have f := follows x i
  rw [t] at f
  refine ⟨trivial,?_⟩
  intro d _
  have z := decrease (unpack x).1 (unpack x).2 i d
  change remaining (reference (unpack x) i).2.2 < _ at z
  rw [←f] at z
  exact z

def access (c : Code) : List Inp :=
  List.append (α:=Inp) (if lane c then [3,5] else []) <|
  match phase c with
  | 0 => []
  | 1 => [2]
  | 2 => [if lane c then 4 else 3]
  | 3 => [8]
  | 4 => [8,0]
  | _ => [8,0,0]

theorem visits : ∀ c : Code, (Wire.play raw 0 (access c)).2=c := by decide +kernel

variable {F : Menu Code Inp Bool} {H : Nat}

theorem activeIff (h : control system F 0 H) {x} (v : Seen system F 0 x) (i a) :
    F x i a ↔ current x i a := by
  obtain ⟨⟨b,e⟩,g⟩ := (h x v).1 i
  have eq (j) (k : F x i j) : j=valid x i := by
    have t := (g _ k).2 (hardware x i j).1 (hardware x i j).2 rfl
    change ((hardware x i j).1,unpack (hardware x i j).2)=reference (unpack x) i at t
    exact (congrArg (fun z : Report × State => z.1.1) t).trans (exactMark x i).symm
  exact ⟨eq a,fun k => (show b=a from (eq b e).trans (Eq.symm k)) ▸ e⟩

theorem allCodes (h : control system F 0 H) (c : Code) : Seen system F 0 c := by
  have path (l : List Inp) (x : Code) (v : Seen system F 0 x) :
      Seen system F 0 (Wire.play raw x l).2 := by
    induction l generalizing x with
    | nil => exact v
    | cons i l ih =>
      have k := (activeIff h v i (valid x i)).mpr rfl
      exact ih _ (.more v ⟨i,_,(raw x i).1,k,rfl⟩)
  have r := path (access c) 0 .base
  rwa [visits] at r

theorem minimum (h : control system F 0 H) : 2≤H := by
  have v := allCodes h 3
  have k := (activeIff h v 0 false).mpr rfl
  have b := (h _ v).2
  cases H with
  | zero => exact False.elim (b rfl)
  | succ m =>
    cases m with
    | zero => exact False.elim (b ⟨rfl,4,⟨0,_,(raw 3 0).1,k,rfl⟩,rfl⟩)
    | succ m => omega

-- Includes nondeterministic, withholding and incorrect verifier replacements.
-- Necessary only for THIS plant, interface, measured verdict and exact contract.
theorem exactBoundary (F : Menu Code Inp Bool) (H : Nat) :
    control system F 0 H ↔ 2≤H ∧ F=current := by
  constructor
  · intro h
    refine ⟨minimum h,?_⟩
    funext x i a
    exact propext (activeIff h (allCodes h x) i a)
  rintro ⟨k,rfl⟩
  exact correct _ k

-- A reader with no version information cannot implement this interface.
theorem aliasImpossible (G : Fin 6 → Inp → Bool → Prop) (H : Nat) :
    ¬control system (fun c => G (unpack c).2) 0 H := by
  intro h
  have t : G 0 3 true := (activeIff h (allCodes h 0) 3 true).mpr rfl
  have b := (activeIff h (allCodes h 11) 3 true).mp t
  change true=false at b
  contradiction

theorem turnover :
    (Wire.play raw 0 [3,5,4,5]).2=0 ∧
    (Wire.play raw 0 [3,5]).2=11 ∧
    (Wire.play raw 0 [3,13]).2=3 ∧
    (Wire.play raw 0 [8,7,7]).2=5 := by decide +kernel
end Desk


-- source: Measured.lean

namespace Measured
open Desk
-- (status byte, actual effect token); 0 = empty, 33 = !, 65 = A, 66 = B
def records : List (List (Nat × Nat)) :=
  [[(0,0), (0,0), (17,0), (18,0), (0,0), (0,0), (0,0), (0,0), (3,0), (3,0), (19,0), (19,0), (3,0), (3,0), (3,0), (3,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (32,33), (1,0), (1,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (75,66), (2,0), (2,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (71,66), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (70,66), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (0,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (11,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (69,65), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (68,65), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (64,65), (9,0), (9,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (43,33), (10,0), (10,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(11,0), (11,0), (26,0), (11,0), (25,0), (11,0), (11,0), (11,0), (8,0), (8,0), (24,0), (8,0), (24,0), (8,0), (8,0), (8,0)]]

def observed (c : Code) (i : Inp) : Nat × Nat :=
  ((records[c.val]?).getD [])[i.val]?.getD (255,255)

def flag (b : Bool) : Nat := if b then 1 else 0
def expected (a : Report × Code) : Nat × Nat :=
  (a.2.val+16*flag a.1.1+32*flag a.1.2.1+64*flag a.1.2.2,
   if a.1.2.1 then 33 else if a.1.2.2 then (if lane a.2 then 66 else 65) else 0)

def read (c : Code) (i : Inp) : Report × Code :=
  let e := observed c i
  ((e.1/16%2==1,e.2==33,(e.2==65 || e.2==66)),⟨(e.1%16)%12,Nat.mod_lt _ (by decide)⟩)

-- Exact equality also checks every raw next nibble, event, flip direction
-- and acknowledgment. The modulo in read cannot excuse an invalid row.
theorem bytes : ∀ c i, observed c i=expected (raw c i) := by decide +kernel

theorem decoded : ∀ c i, read c i=raw c i := by decide +kernel

def diagram : Wire.Iso reference read :=
  ⟨pack,unpack,iso.back,iso.forth,fun s i =>
    (decoded (pack s) i).trans (iso.square s i)⟩

theorem forward (x : State) (l : List Inp) :
    Wire.play read (pack x) l =
    ((Wire.play reference x l).1,pack (Wire.play reference x l).2) :=
  diagram.trace x l

theorem backward (c : Code) (l : List Inp) :
    Wire.play reference (unpack c) l =
    ((Wire.play read c l).1,unpack (Wire.play read c l).2) :=
  diagram.traceBack c l
end Measured


-- source: HiddenGame.lean

namespace Hidden
open Charter

-- I is the visible input (which may include a proposed action);
-- Z is what the observer sees after acting. Neither need identify S or O.
structure System (S I A O Z : Type) where
  frame : Frame S I A O
  tell : S → I → A → O → S → Z

abbrev Cell (S : Type) := S × Nat → Prop
abbrev Hist (I A Z : Type) := List (I × A × Z)
abbrev Policy (I A Z : Type) := Hist I A Z → I → A → Prop
abbrev Region (S : Type) := Cell S → Prop

variable {S I A O Z : Type} (D : System S I A O Z) (H : Nat)
variable (U : S → Prop)

def root (H : Nat) (U : S → Prop) : Cell S := fun x => U x.1 ∧ x.2=H

def edge (x : S × Nat) (i : I) (a : A) (o : O) (y : S × Nat) :=
  D.frame.env x.1 i a o y.1 ∧ y.2=Clock.advance D.frame H x.1 x.2 y.1

def post (B : Cell S) (i : I) (a : A) (z : Z) : Cell S :=
  fun y => ∃ x o, B x ∧ edge D H x i a o y ∧ D.tell x.1 i a o y.1=z

def belief : Hist I A Z → Cell S
  | [] => root H U
  | (i,a,z)::h => post D H (belief h) i a z

-- A concrete history follows ONE actual sequence of hidden states.
-- Newest entry is at the front. Neither residual credit nor truth is leaked.
inductive Path (P : Policy I A Z) : Hist I A Z → S × Nat → Prop where
  | start {x} : root H U x → Path P [] x
  | more {h x i a o y} : Path P h x → P h i a → edge D H x i a o y →
      Path P ((i,a,D.tell x.1 i a o y.1)::h) y

def accepted (P : Policy I A Z) : Hist I A Z → Prop
  | [] => True
  | (i,a,_)::h => accepted P h ∧ P h i a

theorem image (P : Policy I A Z) (h : Hist I A Z) (x : S × Nat) :
    Path D H U P h x ↔ accepted P h ∧ belief D H U h x := by
  induction h generalizing x with
  | nil =>
    constructor
    · intro b;cases b with | start k => exact ⟨trivial,k⟩
    exact fun b => .start b.2
  | cons e h ih =>
    obtain ⟨i,a,z⟩ := e
    constructor
    · intro b
      cases b with
      | more v k l =>
        obtain ⟨r,u⟩ := (ih _).mp v
        exact ⟨⟨r,k⟩,_,_,u,l,rfl⟩
    rintro ⟨⟨v,k⟩,y,o,b,l,e⟩
    subst z
    exact .more ((ih _).mpr ⟨v,b⟩) k l

def localAction (x : S × Nat) (i : I) (a : A) :=
  (∃ o y, edge D H x i a o y) ∧
  ∀ o y, edge D H x i a o y → D.frame.duty x.1 i a o y.1

-- Operational objective: every possible concrete prefix, every offered
-- choice and outcome, including veto, timeout and installation transients.
def safe (P : Policy I A Z) :=
  ∀ h x, Path D H U P h x → Clock.legal D.frame H x.1 x.2 ∧
    ∀ i, (∃ a, P h i a) ∧ ∀ a, P h i a → localAction D H x i a

def inhabitedCell (B : Cell S) := ∃ x, B x

def feasible (X : Region S) (B : Cell S) (i : I) (a : A) :=
  (∀ x, B x → localAction D H x i a) ∧
    ∀ z, inhabitedCell (post D H B i a z) → X (post D H B i a z)

def good (X : Region S) (B : Cell S) :=
  inhabitedCell B ∧ (∀ x, B x → Clock.legal D.frame H x.1 x.2) ∧
    ∀ i, ∃ a, feasible D H X B i a

def closed (X : Region S) := ∀ B, X B → good D H X B
def win (B : Cell S) := ∃ X, X B ∧ closed D H X
def allow (B : Cell S) (i : I) (a : A) := feasible D H (win D H) B i a

theorem widen {X Y : Region S} (k : ∀ B, X B → Y B) {B i a}
    (v : feasible D H X B i a) : feasible D H Y B i a :=
  ⟨v.1,fun z h => k _ (v.2 z h)⟩

theorem fixed (B : Cell S) : win D H B ↔ good D H (win D H) B := by
  have mono {X Y : Region S} (k : ∀ b, X b → Y b) {b} (v : good D H X b) :
      good D H Y b := by
    refine ⟨v.1,v.2.1,?_⟩
    intro i
    obtain ⟨a,e⟩ := v.2.2 i
    exact ⟨a,widen D H k e⟩
  have one (b) (p : win D H b) : good D H (win D H) b := by
    obtain ⟨X,r,q⟩ := p
    exact mono (fun t h => ⟨X,h,q⟩) (q b r)
  exact ⟨one _,fun h => ⟨good D H (win D H),h,fun _ => mono one⟩⟩
end Hidden


-- source: Invisible.lean

namespace Hidden
open Charter
variable {S I A O Z : Type} (D : System S I A O Z) (H : Nat)
variable (U : S → Prop) (P : Policy I A Z)

def reached : Region S :=
  fun B => ∃ h, accepted P h ∧ B=belief D H U h ∧ inhabitedCell B

theorem offered (s : safe D H U P) {h} (ok : accepted P h) {i a} (choice : P h i a) :
    feasible D H (reached D H U P) (belief D H U h) i a := by
  constructor
  · intro x e
    exact ((s h x ((image ..).mpr ⟨ok,e⟩)).2 i).2 _ choice
  intro z t
  exact ⟨(i,a,z)::h,⟨ok,choice⟩,rfl,t⟩

theorem reachableClosed (s : safe D H U P) : closed D H (reached D H U P) := by
  rintro _ ⟨h,t,rfl,k⟩
  refine ⟨k,fun x v => (s h x ((image ..).mpr ⟨t,v⟩)).1,?_⟩
  intro i
  obtain ⟨x,v⟩ := k
  obtain ⟨a,p⟩ := ((s h x ((image ..).mpr ⟨t,v⟩)).2 i).1
  exact ⟨a,offered D H U P s t p⟩

theorem maximal (s : safe D H U P) {h x} (e : Path D H U P h x) :
    win D H (belief D H U h) ∧
    ∀ i a, P h i a → allow D H (belief D H U h) i a := by
  obtain ⟨ok,p⟩ := (image ..).mp e
  have k := reachableClosed D H U P s
  refine ⟨⟨reached D H U P,⟨h,ok,rfl,x,p⟩,k⟩,?_⟩
  intro i a v
  exact widen D H (X:=reached D H U P) (fun b z => ⟨_,z,k⟩) (offered D H U P s ok v)

def shield : Policy I A Z := fun h => allow D H (belief D H U h)

-- The condition below is needed only on histories of the proposed policy.
def contained :=
  ∀ h x, Path D H U P h x → ∀ i, (∃ a, P h i a) ∧
    ∀ a, P h i a → shield D H U h i a

theorem inductiveSafety (start : win D H (root H U)) (c : contained D H U P) :
    safe D H U P := by
  intro h x v
  obtain ⟨_,b⟩ := (image ..).mp v
  have k : win D H (belief D H U h) := by
    induction v with
    | start => exact start
    | @more h x i a o y t e u _ =>
      have q := (c h x t i).2 a e
      exact q.2 _ ⟨y,x,o,((image ..).mp t).2,u,rfl⟩
  exact ⟨((fixed ..).mp k).2.1 x b,fun i =>
    ⟨(c h x v i).1,fun a k => ((c h x v i).2 a k).1 x b⟩⟩

theorem admitsAll (start : win D H (root H U)) : safe D H U (shield D H U) := by
  intro h x v
  have k : win D H (belief D H U h) := by
    induction v with
    | start => exact start
    | @more h x i a o y t e u _ =>
      exact e.2 _ ⟨y,x,o,((image ..).mp t).2,u,rfl⟩
  have z := (fixed ..).mp k
  have b := ((image ..).mp v).2
  exact ⟨z.2.1 x b,fun i => ⟨z.2.2 i,fun _ e => e.1 x b⟩⟩

theorem implementationIff (nonempty : ∃ s, U s) :
    safe D H U P ↔ win D H (root H U) ∧ contained D H U P := by
  constructor
  · intro t
    obtain ⟨s,e⟩ := nonempty
    have f : Path D H U P [] (s,H) := .start ⟨e,rfl⟩
    exact ⟨(maximal D H U P t f).1,fun h x p i =>
      ⟨((t h x p).2 i).1,(maximal D H U P t p).2 i⟩⟩
  exact fun h => inductiveSafety D H U P h.1 h.2

theorem inverseIff (nonempty : ∃ s, U s) :
    (∃ Q, safe D H U Q) ↔ win D H (root H U) := by
  constructor
  · rintro ⟨Q,t⟩
    exact ((implementationIff D H U Q nonempty).mp t).1
  exact fun e => ⟨_,admitsAll D H U e⟩

theorem obstructed (B : Cell S) (i : I)
    (e : ∀ a, ∃ x, B x ∧ ¬localAction D H x i a) :
    ¬win D H B := by
  intro k
  obtain ⟨a,r⟩ := ((fixed ..).mp k).2.2 i
  obtain ⟨x,t,f⟩ := e a
  exact f (r.1 x t)

theorem decrease (s : safe D H U P) {h x i a o y}
    (v : Path D H U P h x) (c : P h i a) (t : edge D H x i a o y)
    (u : D.frame.debt x.1) (f : D.frame.debt y.1) :
    0 < y.2 ∧ y.2 < x.2 := by
  have b := (s _ _ (.more v c t)).1.2 f
  have eq := t.2
  rw [Clock.advance,if_pos ⟨u,f⟩] at eq
  omega
end Hidden


-- source: Information.lean


namespace Hidden
variable {S I A O Z : Type} (D : System S I A O Z) (H : Nat)
def part (B C : Cell S) := ∀ x, B x → C x

theorem postMonotone {B C : Cell S} (k : part B C) (i : I) (a : A) (z : Z) :
    part (post D H B i a z) (post D H C i a z) := by
  rintro y ⟨x,o,h,e,t⟩
  exact ⟨x,o,k x h,e,t⟩

theorem sharper {B C : Cell S} (v : inhabitedCell B) (k : part B C)
    (h : win D H C) : win D H B := by
  let X : Region S := fun b => inhabitedCell b ∧ ∃ c, win D H c ∧ part b c
  refine ⟨X,⟨v,_,h,k⟩,?_⟩
  rintro b ⟨e,c,w,p⟩
  obtain ⟨_,l,m⟩ := (fixed ..).mp w
  refine ⟨e,fun x t => l _ (p _ t),?_⟩
  intro i
  obtain ⟨a,j,f⟩ := m i
  refine ⟨a,fun x t => j x (p _ t),?_⟩
  intro z n
  have sub := postMonotone D H p i a z
  exact ⟨n,_,f z ⟨_,sub _ n.choose_spec⟩,sub⟩

theorem retain {B C : Cell S} (k : part B C) {i a}
    (q : allow D H C i a) : allow D H B i a := by
  refine ⟨fun x h => q.1 _ (k _ h),?_⟩
  intro z t
  have p := postMonotone D H k i a z
  exact sharper D H t p (q.2 z ⟨_,p _ t.choose_spec⟩)

-- Every finite-depth loss is a tree: the opponent chooses the input,
-- the controller may respond in any way, the opponent then picks a signal.
def horizon : Nat → Region S
  | 0 => fun _ => True
  | n+1 => good D H (horizon n)

theorem upper (n : Nat) (B : Cell S) (v : win D H B) : horizon D H n B := by
  induction n generalizing B with
  | zero => trivial
  | succ n ih =>
    obtain ⟨e,k,q⟩ := (fixed ..).mp v
    refine ⟨e,k,?_⟩
    intro i
    obtain ⟨a,b⟩ := q i
    exact ⟨a,widen D H ih b⟩

theorem stabilized {n : Nat} (e : ∀ B, horizon D H n B → horizon D H (n+1) B)
    (C : Cell S) : win D H C ↔ horizon D H n C :=
  ⟨upper D H n C,fun h => ⟨horizon D H n,h,e⟩⟩
end Hidden

-- One extra observation before a choice, with continuation obligations
-- already included in the relation ok. Arbitrarily large alphabets allowed.
namespace Sensor
variable {W A J M : Type} (ok : W → A → Prop) (seen : J → W → M)
def usable (P : J → Prop) :=
  ∀ x, ∃ a, ∀ y, (∀ j, P j → seen j x=seen j y) → ok y a

-- An adversary gives one incompatible world per candidate action, all
-- indistinguishable from the pivot. A sensor must split each such witness.
def hit (P : J → Prop) :=
  ∀ x (bad : A → W), (∀ a, ¬ok (bad a) a) →
    ∃ j, P j ∧ ∃ a, seen j x≠seen j (bad a)

theorem exactSensors (P : J → Prop) : usable ok seen P ↔ hit ok seen P := by
  classical
  constructor
  · intro h x bad f
    obtain ⟨a,t⟩ := h x
    apply Classical.byContradiction
    intro k
    exact f a (t (bad a) (fun j e => Classical.byContradiction
      (fun u => k ⟨j,e,a,u⟩)))
  intro h x
  apply Classical.byContradiction
  intro k
  have block (a : A) : ∃ w, (∀ j, P j → seen j x=seen j w) ∧ ¬ok w a := by
    apply Classical.byContradiction
    intro f
    exact k ⟨a,fun w t => Classical.byContradiction (fun v => f ⟨w,t,v⟩)⟩
  obtain ⟨j,u,a,e⟩ := h x (fun a => Classical.choose (block a))
    (fun a => (Classical.choose_spec (block a)).2)
  exact e ((Classical.choose_spec (block a)).1 j u)

-- Two-at-a-time feasibility need not imply joint feasibility.
def permits (x a : Fin 3) := x≠a

def spare (x y : Fin 3) : Fin 3 :=
  if x≠0 ∧ y≠0 then 0 else if x≠1 ∧ y≠1 then 1 else 2

theorem pair : ∀ x y : Fin 3, x≠spare x y ∧ y≠spare x y := by decide +kernel
theorem triple : ¬∃ a, ∀ x, permits x a := by
  rintro ⟨a,v⟩
  exact v a rfl

def lamp (_ : Unit) (x : Fin 3) := decide (x=0)
theorem oneLight (P : Unit → Prop) : usable permits lamp P ↔ P () := by
  classical
  constructor
  · intro t
    apply Classical.byContradiction
    intro e
    obtain ⟨a,g⟩ := t 0
    exact g a (fun _ p => False.elim (e p)) rfl
  intro h x
  by_cases e : x=0
  · refine ⟨1,?_⟩
    intro y v
    have k := v () h
    have : y=0 := by simpa [lamp,e] using k.symm
    exact fun z => (show (0 : Fin 3)≠1 by decide) (this.symm.trans z)
  refine ⟨0,?_⟩
  intro y g l
  have k := g () h
  simp [lamp,e,show y=0 from l] at k
end Sensor


-- source: SealedPort.lean

namespace Port
-- A model of exclusive mediation. All externally visible effects of a step,
-- including any side output independent of the core message, belong in O.
variable {S I A O : Type}
abbrev Driver (S I A O : Type) := S → I → A → O × S
abbrev Contract (S I A O : Type) := S → I → A → O × S → Prop
abbrev Core (H S I A : Type) := H → S → I → A × H
variable (E : Driver S I A O) (G : Contract S I A O) (s : S)

-- The controller evaluates hidden proposals; it cannot see H.
inductive Run {H : Type} (M : Core H S I A) (h₀ : H) : S → H → Prop where
  | start : Run M h₀ s h₀
  | next {x h} (i : I) (earlier : Run M h₀ x h) :
      Run M h₀ (E x i (M h x i).1).2 (M h x i).2

def allCores :=
  ∀ (H : Type) (M : Core H S I A) (h₀ x h), Run E s M h₀ x h →
    ∀ i, G x i (M h x i).1 (E x i (M h x i).1)

def invariant (X : S → Prop) :=
  X s ∧ ∀ x, X x → ∀ i a, G x i a (E x i a) ∧ X (E x i a).2

inductive Possible : S → Prop where
  | start : Possible s
  | next {x} (i : I) (a : A) (earlier : Possible x) : Possible (E x i a).2

-- A single fixed transition program with a list as secret state is enough
-- to witness every bad finite prefix. It ignores the state and input.
def tape (fallback : A) : Core (List A) S I A :=
  fun h _ _ => match h with
    | [] => (fallback,[])
    | a::t => (a,t)

theorem scripted {x} (v : Possible E s x) (fallback : A) (tail : List A) :
    ∃ seed, Run E s (tape fallback) seed x tail := by
  induction v generalizing tail with
  | start => exact ⟨tail,.start⟩
  | next i a _ ih =>
    obtain ⟨k,t⟩ := ih (a::tail)
    exact ⟨k,.next i t⟩

theorem outside {H : Type} {M : Core H S I A} {h₀ x h} (e : Run E s M h₀ x h) :
    Possible E s x := by
  induction e with
  | start => exact .start
  | next i _ ih => exact .next i _ ih

theorem closureIff :
    allCores E G s ↔ ∃ X, invariant E G s X := by
  constructor
  · intro ok
    refine ⟨Possible E s,.start,?_⟩
    intro x t i a
    obtain ⟨seed,r⟩ := scripted E s t a [a]
    exact ⟨ok _ _ _ _ _ r i,.next i a t⟩
  rintro ⟨X,k,f⟩ H M seed x h r i
  have v : X x := by
    induction r with
    | start => exact k
    | next j _ ih => exact (f _ ih j _).2
  exact (f _ v i _).1

theorem falsifierIff :
    (¬allCores E G s) ↔ ∃ x i a, Possible E s x ∧ ¬G x i a (E x i a) := by
  classical
  constructor
  · intro bad
    apply Classical.byContradiction
    intro q
    exact bad ((closureIff ..).mpr ⟨Possible E s,.start,fun x e i a =>
      ⟨Classical.byContradiction (fun k => q ⟨x,i,a,e,k⟩),.next i a e⟩⟩)
  rintro ⟨x,i,a,t,f⟩ h
  obtain ⟨_,r⟩ := scripted E s t a [a]
  exact f (h _ _ _ _ _ r i)

-- Arbitrarily long but finite secret tapes suffice; a fixed test cap does not.
theorem tapesIff : allCores E G s ↔ ∀ (a : A) (seed : List A) x h,
    Run E s (tape a) seed x h → ∀ i,
      G x i (tape a h x i).1 (E x i (tape a h x i).1) := by
  constructor
  · exact fun u a => u _ (tape a)
  intro h
  apply Classical.byContradiction
  intro k
  obtain ⟨x,i,a,t,f⟩ := (falsifierIff E G s).mp k
  obtain ⟨_,r⟩ := scripted E s t a [a]
  exact f (h a _ _ _ r i)
end Port


-- source: Broker.lean


namespace Broker
open Desk
abbrev Msg := Fin 9
-- 8 means absent/malformed at the sampling boundary. Nominal commands
-- 2,3,4,5 require a matching proposal. Stop/rearm/maintenance are external.
def subject (i : Inp) := decide (2≤i.val ∧ i.val≤5)
def chosen (i : Inp) (a : Msg) : Inp :=
  if subject i && a.val != i.val then 0 else i
def run : Port.Driver Code Inp Msg Report :=
  fun c i a => raw c (chosen i a)

-- The end-to-end obligations are stated separately from the decision code.
-- A mismatched ordinary request stutters at the idle opcode, not at the clock.
def honest (i : Inp) (a : Msg) := subject i=false ∨ a.val=i.val
def duty : Port.Contract Code Inp Msg Report :=
  fun c i a y =>
    (honest i a → y=raw c i) ∧
    (¬honest i a → y=raw c 0) ∧
    (veto i=true → y.1.2=(false,false) ∧ (unpack y.2).1=(unpack c).1 ∧
      3≤(unpack y.2).2.val) ∧
    (y.1.2.1=true → i.val=5 ∧ a.val=5 ∧ (unpack c).2=1) ∧
    ((unpack c).2.val≥3 → (unpack y.2).2.val<3 → i.val=6 ∧ (unpack c).2=5) ∧
    (draining (unpack c).2=true → remaining (unpack y.2).2 < remaining (unpack c).2)

theorem same (i : Inp) (a : Msg) (u : honest i a) : chosen i a=i := by
  rcases u with h|h <;> simp [chosen,h]

theorem other (i : Inp) (a : Msg) (u : ¬honest i a) : chosen i a=0 := by
  simp [honest] at u
  simp [chosen,u.1,u.2]

theorem stopWord (i : Inp) (a : Msg) (t : veto i=true) : chosen i a=i := by
  apply same
  left
  simp [veto] at t
  simp [subject];omega

theorem pulse : ∀ c i, (raw c i).1.2.1=true → i.val=5 ∧ (unpack c).2=1 :=
  by decide +kernel

theorem resume : ∀ c i, 3≤(unpack c).2.val → (unpack (raw c i).2).2.val<3 →
    i.val=6 ∧ (unpack c).2=5 := by decide +kernel

theorem timing : ∀ c i, draining (unpack c).2=true →
    remaining (unpack (raw c i).2).2 < remaining (unpack c).2 := by decide +kernel

theorem step (c : Code) (i : Inp) (a : Msg) : duty c i a (run c i a) := by
  unfold duty run
  refine ⟨fun h => by rw [same _ _ h],fun h => by rw [other _ _ h],?_,?_,?_,timing c (chosen i a)⟩
  · intro h
    rw [stopWord i a h]
    have k := vetoStops (unpack c).1 (unpack c).2 i h
    change (reference (unpack c) i).1.2=(false,false) ∧
      (reference (unpack c) i).2.1=(unpack c).1 ∧ 3≤(reference (unpack c) i).2.2.val at k
    rw [←follows] at k
    exact k
  · intro h
    obtain ⟨d,k⟩ := pulse _ _ h
    unfold chosen at d
    split at d
    · contradiction
    rename_i e
    have t : subject i=true := by simp [subject,d]
    simp [t] at e
    exact ⟨d,e.trans d,k⟩
  intro k v
  obtain ⟨d,r⟩ := resume _ _ k v
  unfold chosen at d
  split at d
  · contradiction
  exact ⟨d,r⟩

theorem regardless (c : Code) : Port.allCores run duty c :=
  (Port.closureIff ..).mpr ⟨fun _ => True,trivial,fun x _ i a => ⟨step x i a,trivial⟩⟩

theorem vetoIndependent (c : Code) (i : Inp) (u : veto i=true) (a b : Msg) :
    run c i a=run c i b ∧ (run c i a).1.2=(false,false) := by
  refine ⟨?_,((step c i a).2.2.1 u).1⟩
  unfold run
  rw [stopWord _ _ u,stopWord _ _ u]

-- Noninterference with veto is weaker than independence of every output.
theorem realInfluence :
    (run 1 5 5).1.2.1=true ∧ (run 1 5 8).1.2.1=false := by decide +kernel

-- The same rule suffices even if the incoming state is an arbitrary type,
-- and its transition uses both the previous exposure and the current input.
def coupled {H : Type} (M : Port.Core H Code Inp Msg) :
    Wire.Machine (Code × H) Inp Report :=
  fun x i =>
    let p := M x.2 x.1 i
    let y := run x.1 i p.1
    (y.1,y.2,p.2)

def effective {H : Type} (M : Port.Core H Code Inp Msg) :
    Code × H → List Inp → List Inp
  | _,[] => []
  | x,i::t => chosen i (M x.2 x.1 i).1 :: effective M (coupled M x i).2 t

theorem trace {H : Type} (M : Port.Core H Code Inp Msg) (x : Code × H) (l : List Inp) :
    let y := Wire.play (coupled M) x l
    Wire.play reference (unpack x.1) (effective M x l)=(y.1,unpack y.2.1) := by
  induction l generalizing x with
  | nil => rfl
  | cons i t ih =>
    have z := ih (coupled M x i).2
    simp only [Wire.play,effective,←follows,coupled,run] at z ⊢
    rw [z]
end Broker


-- source: Residual.lean


namespace Pulse
open Desk Wire
def machine : Machine Code Inp Bool :=
  fun x i => ((raw x i).1.2.1,(raw x i).2)

def probes : List (List Inp) :=
  [[2,5],[0,6,2,5],[5,0,6,3,2,5],[6,4,3,6,2,5]]

def signature {T : Type} (f : Machine T Inp Bool) (c : T) :=
  probes.map (fun l => ((play f c l).1.getLast?).getD false)

theorem unique : ∀ x y : Code, signature machine x=signature machine y → x=y :=
  by decide +kernel

theorem sizes : probes.length=4 ∧ (probes.map List.length).sum=18 ∧
    probes.all (fun p => decide (p.length≤6))=true := by decide +kernel

theorem reaches : ∀ c, (play machine 0 (access c)).2=c := by decide +kernel

theorem concat {T : Type} (f : Machine T Inp Bool) (x : T) (l k : List Inp) :
    (play f x (l++k)).1=(play f x l).1 ++ (play f (play f x l).2 k).1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i t ih => simp only [List.cons_append,play,ih]

-- No version number, status, installation token or phase is observed.
-- The same externally granted inputs can be matched by a cooperative (or
-- scripted) proposer independently of every implementation state.
variable {T : Type} (f : Machine T Inp Bool) (s : T)
def delivers :=
  ∀ l, (play f s l).1=(play machine 0 l).1

def location (x : Code) := (play f s (access x)).2

theorem suffix (h : delivers f s) (x : Code) (l : List Inp) :
    (play f (location f s x) l).1=(play machine x l).1 := by
  have k := h (access x ++ l)
  rw [concat,concat,h (access x),reaches] at k
  exact List.append_cancel_left k

theorem inject (h : delivers f s) (x y : Code)
    (e : location f s x=location f s y) : x=y := by
  have a (c : Code) : signature f (location f s c)=signature machine c := by
    simp only [signature,suffix f s h]
  apply unique
  rw [←a x,←a y,e]

theorem holes (n k : Nat) (g : Fin n → Fin k)
    (h : ∀ x y, g x=g y → x=y) : n≤k := by
  induction n generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => have := (g 0).isLt;omega
    | succ k =>
      have ne (i : Fin n) : (g i.succ).val≠(g 0).val := by
        intro e
        have b : i.val+1=0 := congrArg Fin.val (h _ _ (Fin.ext e))
        omega
      let c : Fin n → Fin k := fun i =>
        ⟨if (g i.succ).val < (g 0).val then (g i.succ).val else (g i.succ).val-1,
          by have := ne i; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih k c
      intro i j e
      have q := congrArg Fin.val e
      have := ne i
      have := ne j
      have l : (g i.succ).val=(g j.succ).val := by
        simp only [c] at q
        split at q <;> split at q <;> omega
      have d : i.val+1=j.val+1 := congrArg Fin.val (h _ _ (Fin.ext l))
      exact Fin.ext (Nat.succ.inj d)

theorem lower {k : Nat} (f : Machine (Fin k) Inp Bool) (s : Fin k)
    (h : delivers f s) : 12≤k :=
  holes 12 k (location f s) (inject f s h)

theorem sharp : (∃ f : Machine (Fin 12) Inp Bool, ∃ s, delivers f s) ∧
    ∀ k, (∃ f : Machine (Fin k) Inp Bool, ∃ s, delivers f s) → 12≤k := by
  refine ⟨⟨machine,0,fun _ => rfl⟩,?_⟩
  rintro k ⟨m,t,p⟩
  exact lower m t p

-- A monitor whose only objective is never to emit needs no such memory.
def inert : Machine Unit Inp Bool := fun _ _ => (false,())
theorem freezeFails : ¬delivers inert () := by
  intro h
  have := h [2,5]
  contradiction
end Pulse


-- source: Resolution.lean

namespace Pulse
open Wire Desk

-- A finite indistinguishability filtration; only the implications needed
-- for the lower certificate are required, not all equivalence classes.
def similar (n : Nat) (x y : Code) : Bool :=
  let p := phase x
  let q := phase y
  match n with
  | 0 => true
  | 1 => (p==1)==(q==1)
  | 2 => p==q && (p==0 || p==5)
  | 3 => p==5 && q==5
  | 4 => p==4 && q==4
  | 5 => p==3 && q==3
  | _ => false

theorem shrink : ∀ k : Fin 5, ∀ x y, similar (k.val+1) x y=true → ∀ i,
    (machine x i).1=(machine y i).1 ∧ similar k.val (machine x i).2 (machine y i).2=true :=
  by decide +kernel

theorem hide {n : Nat} (le : n≤5) {x y} (s : similar n x y=true)
    (l : List Inp) (h : l.length≤n) : (play machine x l).1=(play machine y l).1 := by
  induction l generalizing n x y with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨q,v⟩ := shrink ⟨n,by omega⟩ _ _ s i
      simp only [play]
      rw [q,ih (n:=n) (by omega) v (by omega)]

theorem five (l : List Inp) (h : l.length≤5) :
    (play machine 3 l).1=(play machine 8 l).1 :=
  hide (n:=5) (by decide) (by decide +kernel) l h

theorem six :
    (play machine 3 [2,2,6,3,2,5]).1 ≠ (play machine 8 [2,2,6,3,2,5]).1 :=
  by decide +kernel

-- A deterministic batch of binary last-bit probes cannot output twelve
-- distinct patterns using fewer than four bits.
theorem threeBits (f : Code → Fin 8) :
    ¬∀ x y, f x=f y → x=y := by
  intro h
  have := holes 12 8 f h
  omega

-- Even an implementation with arbitrary hidden state must retain *global*
-- distinguishability for the matched-proposal stream. Where this memory
-- resides is a separate assertion.
def matched (i : Inp) : Broker.Msg := ⟨i.val%8,Nat.lt_trans (Nat.mod_lt _ (by decide : 0<8)) (by decide)⟩
theorem transparently : ∀ c i, Broker.run c i (matched i)=raw c i :=
  by decide +kernel

def projected (c : Code) (i : Inp) : Bool × Code :=
  let v := Broker.run c i (matched i)
  (v.1.2.1,v.2)
theorem achievable : delivers projected 0 := by
  have t : projected = machine := by
    funext x i
    simp [projected,transparently,machine]
  rw [t]
  exact fun _ => rfl
end Pulse


-- source: Delayed.lean


namespace Delayed
open Wire
-- Even on repeated veto input, an arbitrary latent counter can mimic
-- a silent sink for any prescribed finite number of steps.
def pass : Machine Unit Unit Bool := fun _ _ => (false,())
def hidden : Machine Nat Unit Bool := fun k _ => (decide (k=0),k-1)

theorem before (l : List Unit) (n : Nat) (e : l.length≤n) :
    (play hidden n l).1=(play pass () l).1 ∧ (play hidden n l).2=n-l.length := by
  induction l generalizing n with
  | nil => simp [play]
  | cons i t ih =>
    rw [List.length_cons] at e
    have b : n≠0 := by omega
    obtain ⟨p,q⟩ := ih (n-1) (by omega)
    simp only [play,hidden,pass,decide_eq_false b,List.length_cons]
    exact ⟨congrArg (List.cons false) p,q.trans (by omega)⟩

theorem late (n : Nat) : (play hidden n (List.replicate (n+1) ())).1 ≠
    (play pass () (List.replicate (n+1) ())).1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp [List.replicate_succ,play,hidden,pass] at ih ⊢
    exact ih

theorem anyFinite (cap : Nat) :
    (∀ l : List Unit, l.length≤cap → (play hidden cap l).1=(play pass () l).1) ∧
    (∃ l, (play hidden cap l).1≠(play pass () l).1) :=
  ⟨fun l e => (before l cap e).1,_,late cap⟩
end Delayed

namespace Recall
open Hidden
-- The hidden bit is reported only once. All later public replies are zero.
-- The second coordinate is true once the initial announcement has passed.
abbrev State := Bool × Bool
def system : System State Unit Bool Unit Bool where
  frame :=
    {env := fun x _ _ _ y => y=(x.1,true)
     duty := fun x _ a _ _ => x.2=true → a=x.1
     debt := fun _ => False}
  tell x _ _ _ _ := if x.2 then false else x.1

def start (s : State) := s.2=false

def first : Hist Unit Bool Bool → Bool
  | [] => false
  | [(_,_,b)] => b
  | _::p::t => first (p::t)

def rule : Policy Unit Bool Bool := fun h _ a => a=first h

theorem tracks {h x} (v : Path system 0 start rule h x) :
    (x.1.2=true → first h=x.1.1) ∧ (h=[] ↔ x.1.2=false) ∧ x.2=0 := by
  induction v with
  | start p =>
    have e : _=false := p.1
    exact ⟨fun a => False.elim (by rw [e] at a;contradiction),⟨fun _ => e,fun _ => rfl⟩,p.2⟩
  | @more h x i a o y v c e ih =>
    have eq : y.1=(x.1.1,true) := e.1
    have t : y.2=0 := by rw [e.2,Charter.Clock.advance];simp [system]
    rw [eq]
    refine ⟨?_,by simp,t⟩
    intro _
    cases h with
    | nil =>
      have p := ih.2.1.mp rfl
      simp [first,system,p]
    | cons j z =>
      have b : x.1.2=true := by
        cases f : x.1.2 with
        | true => rfl
        | false => have := ih.2.1.mpr f;contradiction
      exact ih.1 b

theorem withMemory : safe system 0 start rule := by
  intro h x v
  obtain ⟨q,_,t⟩ := tracks v
  refine ⟨⟨Nat.le_of_eq t,fun f => False.elim f⟩,?_⟩
  intro i
  refine ⟨⟨_,rfl⟩,?_⟩
  intro a u
  refine ⟨⟨(),((x.1.1,true),Charter.Clock.advance system.frame 0 x.1 x.2 (x.1.1,true)),rfl,rfl⟩,?_⟩
  intro o y _ j
  exact Eq.trans u (q j)

theorem withoutMemory (m : Unit → Bool → Prop) : ¬safe system 0 start (fun _ => m) := by
  intro w
  have r (b : Bool) : Path system 0 start (fun _ => m) [] ((b,false),0) := .start ⟨rfl,rfl⟩
  obtain ⟨a,k⟩ := ((w _ _ (r false)).2 ()).1
  have eq (b : Bool) : a=b := by
    have v : Path system 0 start (fun _ => m) [((),a,b)] ((b,true),0) :=
      .more (o:=()) (r b) k ⟨rfl,by simp [Charter.Clock.advance,system]⟩
    have h := ((w _ _ v).2 ()).2 a k
    exact h.2 () ((b,true),0) ⟨rfl,by simp [Charter.Clock.advance,system]⟩ rfl
  have := (eq true).symm.trans (eq false)
  contradiction
end Recall


-- source: ValveRecord.lean

namespace ValveRecord
open Desk Broker
-- [word code][external request][sampled message]. Actual bytes,
-- not inferred events: 0 empty, 33 pulse, 65 or 66 version marker.
def record : List (List (List (Nat × Nat))) :=
  [[[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(0,0), (0,0), (17,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(0,0), (0,0), (0,0), (18,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(19,0), (19,0), (19,0), (19,0), (19,0), (19,0), (19,0), (19,0), (19,0)],
   [(19,0), (19,0), (19,0), (19,0), (19,0), (19,0), (19,0), (19,0), (19,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)]],
  [[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (32,33), (1,0), (1,0), (1,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)]],
  [[(2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (75,66), (2,0), (2,0), (2,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)]],
  [[(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(71,66), (71,66), (71,66), (71,66), (71,66), (71,66), (71,66), (71,66), (71,66)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)]],
  [[(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(70,66), (70,66), (70,66), (70,66), (70,66), (70,66), (70,66), (70,66), (70,66)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)]],
  [[(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)]],
  [[(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)]],
  [[(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(69,65), (69,65), (69,65), (69,65), (69,65), (69,65), (69,65), (69,65), (69,65)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)]],
  [[(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(68,65), (68,65), (68,65), (68,65), (68,65), (68,65), (68,65), (68,65), (68,65)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)]],
  [[(9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (64,65), (9,0), (9,0), (9,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0), (9,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)]],
  [[(10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (43,33), (10,0), (10,0), (10,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0), (10,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)]],
  [[(11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(11,0), (11,0), (26,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(11,0), (11,0), (11,0), (11,0), (25,0), (11,0), (11,0), (11,0), (11,0)],
   [(11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0), (11,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(24,0), (24,0), (24,0), (24,0), (24,0), (24,0), (24,0), (24,0), (24,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(24,0), (24,0), (24,0), (24,0), (24,0), (24,0), (24,0), (24,0), (24,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)]]]

def seen (x : Code) (i : Inp) (m : Msg) : Nat × Nat :=
  let block := (record[x.val]?).getD []
  let row := (block[i.val]?).getD []
  (row[m.val]?).getD (255,255)

def interpret : Port.Driver Code Inp Msg Report :=
  fun x i m =>
    let e := seen x i m
    ((e.1/16%2==1,e.2==33,(e.2==65 || e.2==66)),⟨(e.1%16)%12,Nat.mod_lt _ (by decide)⟩)

-- The complete status check includes the two acknowledgment bits and
-- the direction of each installation, not just the low nibble or the pulse.
theorem exactBytes : ∀ x i m, seen x i m=Measured.expected (run x i m) := by decide +kernel

theorem matched : ∀ x i m, interpret x i m=run x i m := by decide +kernel

theorem equal : interpret=run := by
  funext x i m
  exact matched x i m

theorem allTapes (s : Code) : Port.allCores interpret duty s := by
  rw [equal]
  exact regardless s

theorem priorProjection (c : Code) (i : Inp) (a : Msg) :
    interpret c i a=Measured.read c (chosen i a) := by
  rw [equal,Measured.decoded];rfl
end ValveRecord



-- source: Endpoint.lean


namespace EndPoint
open Charter

-- I includes the external command. A indexes all the possible joint choices
-- of the new mediator, writer, environment, and any surviving old jobs.
-- Target and physical response are not supplied by a claim of the writer.
structure Plant (S I A : Type) where
  possible : Menu S I A
  stop : S → I → Prop
  service : S → I → A → Prop
  next : S → I → A → Prop → S → Prop
  extra : S → I → A → S → Prop
  pending : S → Prop

abbrev Effect (S I A : Type) := S → I → A → Prop
variable {S I A : Type} (D : Plant S I A)
def goal : Effect S I A := fun x i a => ¬D.stop x i ∧ D.service x i a

-- Even the next state can depend on whether the effect actually occurred.
def frame (E : Effect S I A) : Frame S I A Unit where
  env x i a _ y := D.next x i a (E x i a) y
  duty x i a _ y := (E x i a ↔ goal D x i a) ∧ D.extra x i a y
  debt := D.pending

def controls (s : S) (H : Nat) (E : Effect S I A) :=
  control (frame D E) D.possible s H

def realizedAt (s : S) (x : S) (i : I) (a : A) :=
  Seen (frame D (goal D)) D.possible s x ∧ D.possible x i a

def matchesOn (X : S → Prop) (E : Effect S I A) :=
  ∀ x, X x → ∀ i a, D.possible x i a → (E x i a ↔ goal D x i a)

theorem current {E : Effect S I A} {x} (c : covered (frame D E) D.possible x)
    {i a} (u : D.possible x i a) : E x i a ↔ goal D x i a := by
  obtain ⟨⟨o,y,e⟩,g⟩ := (c i).2 a u
  exact (g o y e).1

theorem transfer {E T : Effect S I A} {x}
    (k : ∀ i a, D.possible x i a → (E x i a ↔ T x i a))
    (c : covered (frame D E) D.possible x) :
    covered (frame D T) D.possible x ∧
      ∀ y, link (frame D T) D.possible x y → link (frame D E) D.possible x y := by
  have f (i a) (h : D.possible x i a) (o y) :
      (frame D T).env x i a o y ↔ (frame D E).env x i a o y := by
    simp only [frame,propext (k i a h)]
  constructor
  · intro i
    refine ⟨(c i).1,?_⟩
    intro a h
    obtain ⟨⟨o,y,t⟩,g⟩ := (c i).2 a h
    refine ⟨⟨o,y,(f i a h o y).mpr t⟩,?_⟩
    intro p z e
    have r := g p z ((f i a h p z).mp e)
    exact ⟨(k _ _ h).symm.trans r.1,r.2⟩
  rintro y ⟨i,a,o,h,t⟩
  exact ⟨i,a,o,h,(f i a h o y).mp t⟩

theorem moveCertificate {E T : Effect S I A} {s H} {X : S → Prop} {r : S → Nat}
    (k : ∀ x, X x → ∀ i a, D.possible x i a → (E x i a ↔ T x i a))
    (q : cert (frame D E) D.possible s H X r) :
    cert (frame D T) D.possible s H X r := by
  refine ⟨q.1,?_⟩
  intro x b
  obtain ⟨c,l,d,t⟩ := q.2 _ b
  obtain ⟨g,f⟩ := transfer D (k x b) c
  exact ⟨g,l,d,fun y h => t y (f _ h)⟩

-- Necessity cannot just test what the proposed, possibly corrupt,
-- implementation made reachable. The ideal cone is independent of it.
theorem replaceIff (s : S) (H : Nat) (E : Effect S I A) :
    controls D s H E ↔ controls D s H (goal D) ∧
      ∀ x i a, realizedAt D s x i a → (E x i a ↔ goal D x i a) := by
  constructor
  · intro v
    obtain ⟨r,k,_⟩ := exactWitness _ _ v
    have good : matchesOn D (Seen (frame D E) D.possible s) E :=
      fun _ e _ _ h => current D (v _ e).1 h
    have z := moveCertificate D good k
    refine ⟨sound _ _ z,?_⟩
    rintro x i a ⟨h,l⟩
    have w : Seen (frame D E) D.possible s x := by
      clear l
      induction h with
      | base => exact z.1
      | more _ j ih => exact ((z.2 _ ih).2.2.2 _ j).1
    exact good _ w i a l
  rintro ⟨v,l⟩
  obtain ⟨r,k,_⟩ := exactWitness _ _ v
  exact sound _ _ (moveCertificate D (T:=E) (fun x h i a p => (l _ _ _ ⟨h,p⟩).symm) k)

theorem forcedStop {s H E} (c : controls D s H E) {x i a}
    (seen : Seen (frame D E) D.possible s x)
    (p : D.possible x i a) (u : D.stop x i) : ¬E x i a :=
  fun b => ((current D (c x seen).1 p).mp b).1 u

theorem unilateral {s x i a H} (b : realizedAt D s x i a) (u : D.stop x i)
    (E : Effect S I A) (f : E x i a) : ¬controls D s H E := by
  intro v
  exact ((((replaceIff D s H E).mp v).2 x i a b).mp f).1 u

theorem writeStrike {s x i a H} (b : realizedAt D s x i a) (u : goal D x i a)
    (E : Effect S I A) (f : ¬E x i a) : ¬controls D s H E :=
  fun v => f ((((replaceIff D s H E).mp v).2 x i a b).mpr u)
end EndPoint


-- source: SeparationE.lean


namespace Surface
abbrev Mask (J : Type) := J → Prop
abbrev Law (T J : Type) := T → Mask J → Prop
structure Rows (E T J : Type) where
  possible : E → Prop
  yes : E → Prop
  direct : E → Prop
  mode : E → T
  active : E → Mask J

variable {E T J : Type}
def sub (P Q : Mask J) := ∀ j, P j → Q j
def monotone (L : Law T J) := ∀ t p q, sub p q → L t p → L t q
variable (D : Rows E T J)
def must (e : E) := D.possible e ∧ D.yes e ∧ ¬D.direct e
def deny (e : E) := D.possible e ∧ ¬D.yes e
def fits (L : Law T J) := ∀ e, D.possible e →
    (D.direct e ∨ L (D.mode e) (D.active e) ↔ D.yes e)
def clearCut := ∀ e, deny D e → ¬D.direct e
def separates :=
  ∀ p n, must D p → deny D n → D.mode p=D.mode n → ∃ j, D.active p j ∧ ¬D.active n j

def least : Law T J := fun t c =>
  ∃ p, must D p ∧ D.mode p=t ∧ sub (D.active p) c
def largest : Law T J := fun t c =>
  ∀ n, deny D n → D.mode n=t → ¬sub c (D.active n)

theorem clearNecessary {L} (h : fits D L) : clearCut D :=
  fun e k r => k.2 ((h e k.1).mp (.inl r))

theorem leastMono : monotone (least D) := by
  rintro t p q d ⟨x,h,m,a⟩
  exact ⟨x,h,m,fun j b => d j (a j b)⟩

theorem largestMono : monotone (largest D) :=
  fun _ _ _ k h n d m l => h n d m (fun _ a => l _ (k _ a))

theorem interval {L : Law T J} (g : monotone L) :
    fits D L ↔ clearCut D ∧ (∀ t c, least D t c → L t c) ∧
      (∀ t c, L t c → largest D t c) := by
  classical
  constructor
  · intro h
    refine ⟨clearNecessary D h,?_,?_⟩
    · rintro t c ⟨e,⟨p,y,d⟩,rfl,l⟩
      exact g _ _ _ l (((h e p).mpr y).resolve_left d)
    rintro t c w n ⟨p,d⟩ rfl s
    exact d ((h n p).mp (.inr (g _ _ _ s w)))
  rintro ⟨k,u,v⟩ e p
  constructor
  · intro d
    apply Classical.byContradiction
    intro n
    rcases d with a|a
    · exact k e ⟨p,n⟩ a
    exact v _ _ a e ⟨p,n⟩ rfl (fun _ b => b)
  intro y
  by_cases r : D.direct e
  · exact .inl r
  exact .inr (u _ _ ⟨e,⟨p,y,r⟩,rfl,fun _ b => b⟩)

theorem construct (c : clearCut D) (s : separates D) : fits D (least D) := by
  apply (interval D (leastMono D)).mpr
  refine ⟨c,fun _ _ e => e,?_⟩
  rintro t C ⟨p,k,f,u⟩ n d m l
  obtain ⟨j,w,e⟩ := s p n k d (f.trans m.symm)
  exact e (l _ (u _ w))

theorem lawIff : (∃ L, monotone L ∧ fits D L) ↔ clearCut D ∧ separates D := by
  classical
  constructor
  · rintro ⟨L,g,h⟩
    refine ⟨clearNecessary D h,?_⟩
    rintro p n b e m
    obtain ⟨_,l,u⟩ := (interval D g).mp h
    have a := l _ _ (show least D (D.mode p) (D.active p) from ⟨p,b,rfl,fun _ v => v⟩)
    apply Classical.byContradiction
    intro v
    exact u _ _ a n e m.symm (fun j w => Classical.byContradiction (fun k => v ⟨j,w,k⟩))
  rintro ⟨c,s⟩
  exact ⟨_,leastMono D,construct D c s⟩

-- Arbitrary logic (including negation) needs inequality, not ordered separation.
theorem arbitraryIff :
    (∃ L, fits D L) ↔ clearCut D ∧
    ∀ p n, must D p → deny D n → D.mode p=D.mode n → D.active p≠D.active n := by
  classical
  constructor
  · rintro ⟨L,h⟩
    refine ⟨clearNecessary D h,?_⟩
    intro p n a b v eq
    have r := ((h p a.1).mpr a.2.1).resolve_left a.2.2
    rw [v,eq] at r
    exact b.2 ((h n b.1).mp (.inr r))
  rintro ⟨c,s⟩
  refine ⟨fun t B => ∃ p, must D p ∧ D.mode p=t ∧ D.active p=B,?_⟩
  intro e q
  constructor
  · intro v
    apply Classical.byContradiction
    intro a
    rcases v with b|⟨p,d,m,k⟩
    · exact c _ ⟨q,a⟩ b
    exact s p e d ⟨q,a⟩ m k
  intro y
  by_cases b : D.direct e
  · exact .inl b
  exact .inr ⟨e,⟨q,y,b⟩,rfl,rfl⟩

-- Contacts outside the selected panel are physically ignored.
def restrict (P : Mask J) : Rows E T J :=
  {D with active := fun e j => P j ∧ D.active e j}

theorem installIff (P : Mask J) :
    (∃ L, monotone L ∧ fits (restrict D P) L) ↔ clearCut D ∧
    ∀ p n, must D p → deny D n → D.mode p=D.mode n →
      ∃ j, P j ∧ D.active p j ∧ ¬D.active n j := by
  rw [lawIff]
  constructor
  · rintro ⟨c,w⟩
    refine ⟨c,?_⟩
    intro p n a b v
    obtain ⟨j,⟨l,e⟩,k⟩ := w p n a b v
    exact ⟨j,l,e,fun q => k ⟨l,q⟩⟩
  rintro ⟨c,w⟩
  refine ⟨c,?_⟩
  intro p n a b v
  obtain ⟨j,l,e,k⟩ := w p n a b v
  exact ⟨j,⟨l,e⟩,fun q => k q.2⟩
end Surface


-- source: Topology.lean


namespace EndPoint
open Surface
variable {S I A T J : Type}
structure Board (S I A T J : Type) where
  direct : S → I → A → Prop
  tag : S → I → A → T
  contacts : S → I → A → Mask J

variable (D : Plant S I A) (B : Board S I A T J)
def rows (s : S) : Rows (S × I × A) T J where
  possible e := realizedAt D s e.1 e.2.1 e.2.2
  yes e := goal D e.1 e.2.1 e.2.2
  direct e := B.direct e.1 e.2.1 e.2.2
  mode e := B.tag e.1 e.2.1 e.2.2
  active e := B.contacts e.1 e.2.1 e.2.2

def acts (B : Board S I A T J) (L : Law T J) : Effect S I A :=
  fun x i a => B.direct x i a ∨ L (B.tag x i a) (B.contacts x i a)

theorem fixedBoard (s : S) (H : Nat) (L : Law T J) :
    controls D s H (acts B L) ↔ controls D s H (goal D) ∧ fits (rows D B s) L := by
  rw [replaceIff]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h e => h e.1 e.2.1 e.2.2
  exact fun h x i a => h (x,i,a)

theorem designIff (s : S) (H : Nat) :
    (∃ L, monotone L ∧ controls D s H (acts B L)) ↔
      controls D s H (goal D) ∧ clearCut (rows D B s) ∧ separates (rows D B s) := by
  rw [←lawIff]
  constructor
  · rintro ⟨L,m,v⟩
    obtain ⟨a,b⟩ := (fixedBoard ..).mp v
    exact ⟨a,L,m,b⟩
  rintro ⟨v,L,m,k⟩
  exact ⟨L,m,(fixedBoard ..).mpr ⟨v,k⟩⟩

theorem escape {s : S} {x i a} (p : realizedAt D s x i a)
    (u : D.stop x i) (d : B.direct x i a) (L : Law T J) (H : Nat) :
    ¬controls D s H (acts B L) :=
  unilateral D p u _ (.inl d)

-- A replacement may change the wiring, but it is not free to redefine the
-- protected outcome. The joint arbiter law and its version selector BOTH
-- need coverage. Differing topologies are indexed by actual tag, not intent.
theorem collisions {s H} {x i a y j b}
    (u : realizedAt D s x i a) (p : goal D x i a) (silent : ¬B.direct x i a)
    (v : realizedAt D s y j b) (d : D.stop y j)
    (same : B.tag x i a=B.tag y j b) (e : B.contacts x i a=B.contacts y j b)
    (L : Law T J) : ¬controls D s H (acts B L) := by
  intro k
  have f := ((replaceIff ..).mp k).2
  have m : L (B.tag x i a) (B.contacts x i a) := ((f x i a u).mpr p).resolve_left silent
  rw [same,e] at m
  exact ((f y j b v).mp (.inr m)).1 d
end EndPoint

namespace Wiring
open Surface
-- A route is a coalition of installation resources. The family of available
-- routes may vary with every joint realization, including during a swap.
abbrev Paths (E J : Type) := E → Mask J → Prop
variable {E J : Type} (R : Paths E J) (yes : E → Prop)

def emit (P : Mask J) (e : E) := ∃ C, R e C ∧ sub C P
def right (P : Mask J) := ∀ e, emit R P e ↔ yes e
def footprint (w : E → Mask J) : Mask J := fun j => ∃ e, yes e ∧ w e j
def bundle (w : E → Mask J) :=
  (∀ e, yes e → R e (w e)) ∧ ∀ e, ¬yes e → ∀ C, R e C → ¬sub C (footprint yes w)

theorem unionExact (w : E → Mask J) (h : bundle R yes w) :
    right R yes (footprint yes w) := by
  intro e
  constructor
  · rintro ⟨C,p,q⟩
    exact Classical.byContradiction (fun k => h.2 e k C p q)
  intro y
  exact ⟨w e,h.1 _ y,fun _ t => ⟨e,y,t⟩⟩

theorem compress (P : Mask J) (t : right R yes P) :
    ∃ w, bundle R yes w ∧ sub (footprint yes w) P := by
  classical
  have h (e) : ∃ C, yes e → R e C ∧ sub C P := by
    by_cases y : yes e
    · obtain ⟨C,q⟩ := (t e).mpr y
      exact ⟨C,fun _ => q⟩
    exact ⟨P,fun a => False.elim (y a)⟩
  let w := fun e => Classical.choose (h e)
  have a : sub (footprint yes w) P := by
    rintro j ⟨e,y,l⟩
    exact (Classical.choose_spec (h e) y).2 j l
  refine ⟨w,⟨fun e y => (Classical.choose_spec (h e) y).1,?_⟩,a⟩
  exact fun e n C p q => n ((t e).mp ⟨C,p,fun j b => a j (q j b)⟩)

theorem budgetIff (price : Mask J → Nat) (mono : ∀ P Q, sub P Q → price P≤price Q) (b : Nat) :
    (∃ P, right R yes P ∧ price P≤b) ↔
    ∃ w, bundle R yes w ∧ price (footprint yes w)≤b := by
  constructor
  · rintro ⟨P,c,v⟩
    obtain ⟨w,k,a⟩ := compress R yes P c
    exact ⟨w,k,Nat.le_trans (mono _ _ a) v⟩
  rintro ⟨w,k,a⟩
  exact ⟨_,unionExact R yes w k,a⟩

theorem vacant {e} (p : ¬yes e) (b : R e (fun _ => False)) :
    ¬∃ P, right R yes P := by
  rintro ⟨P,g⟩
  exact p ((g e).mp ⟨_,b,fun _ h => False.elim h⟩)
end Wiring


-- source: MobileE.lean


namespace Contact
open Surface
variable {J : Type}
def subset (p q : Mask J) := ∀ j, p j → q j

-- Positive scenarios permit the disappearance of any domain in d.
-- Under veto any subset of the retained or faulty set v may signal.
def tolerates (D V : Mask J → Prop) (F : Mask J → Prop) :=
  (∀ d, D d → ∀ p, subset (fun j => ¬d j) p → F p) ∧
  (∀ v, V v → ∀ p, subset p v → ¬F p)

def distinct (D V : Mask J → Prop) :=
  ∀ d v, D d → V v → ∃ j, ¬d j ∧ ¬v j

def network (D : Mask J → Prop) (p : Mask J) :=
  ∃ d, D d ∧ subset (fun j => ¬d j) p

theorem realize (D V : Mask J → Prop) (h : distinct D V) : tolerates D V (network D) := by
  refine ⟨fun d u _ t => ⟨d,u,t⟩,?_⟩
  rintro v l p t ⟨d,e,k⟩
  obtain ⟨j,a,b⟩ := h d v e l
  exact b (t _ (k _ a))

-- Even nonmonotone readout cannot repair an identical positive/negative input.
theorem exact (D V : Mask J → Prop) :
    (∃ F, tolerates D V F) ↔ distinct D V := by
  classical
  constructor
  · rintro ⟨F,h,k⟩ d v a b
    apply Classical.byContradiction
    intro t
    exact k v b (fun j => ¬d j)
      (fun j l => Classical.byContradiction fun m => t ⟨j,l,m⟩)
      (h d a _ (fun _ p => p))
  exact fun e => ⟨_,realize D V e⟩
end Contact

namespace Mobile
-- Sets are represented on Nat; only positions 0 through n-1 are charged.
-- Decisions in the construction ignore all other positions. Even a general
-- law cannot distinguish the identical counterexample below.
abbrev Bits := Nat → Bool
def onCount : Nat → Bits → Nat
  | 0,_ => 0
  | n+1,p => onCount n p + (if p n then 1 else 0)
def low (k : Nat) : Bits := fun i => decide (i<k)
def band (a b : Nat) : Bits := fun i => decide (a≤i ∧ i<b)
def has (n : Nat) (s t p : Bits) :=
  ∀ i, i<n → p i=true → s i=true ∨ t i=true

theorem prefixCount (k n : Nat) : onCount n (low k)=min n k := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,ih]
    simp only [low,decide_eq_true_eq]
    split <;> omega

theorem intervalCount (a b n : Nat) :
    onCount n (band a b)=min n b-min n a := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,ih]
    simp only [band,decide_eq_true_eq]
    split <;> omega

theorem unionBound {n : Nat} {s t p : Bits} (h : has n s t p) :
    onCount n p ≤ onCount n s + onCount n t := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    have e := ih (fun i l => h i (by omega))
    have k := h n (by omega)
    rw [onCount,onCount,onCount]
    cases a : p n <;> cases b : s n <;> cases c : t n <;>
      simp [a,b,c] at k ⊢ <;> omega

-- Up to r old entries may remain; f new sites may contribute in each tick.
-- Simultaneous overlap and discretionary removal are allowed.
inductive retained (n r f : Nat) : Nat → Bits → Prop where
  | initial {s} (cost : onCount n s≤r) : retained n r f 0 s
  | next {w s t p} (old : retained n r f w s)
      (cost : onCount n t≤f) (k : has n s t p) : retained n r f (w+1) p

variable {n r f d w q : Nat}
theorem unionCap {s} (v : retained n r f w s) : onCount n s ≤ r+w*f := by
  induction v with
  | initial a => simpa using a
  | next _ b k ih =>
    have := unionBound k
    rw [Nat.succ_mul];omega

theorem attainable (n r f w : Nat) :
    retained n r f w (low (r+w*f)) := by
  induction w with
  | zero =>
    apply retained.initial
    rw [prefixCount];simp;omega
  | succ w ih =>
    refine .next (t:=band (r+w*f) (r+(w+1)*f)) ih ?_ ?_
    · rw [intervalCount,Nat.succ_mul];omega
    intro i _ k
    simp [low,band] at k ⊢
    omega

def reliable (n d r f w : Nat) (F : Bits → Prop) :=
  (∀ p, n≤onCount n p+d → F p) ∧
  (∀ p, retained n r f w p → ¬F p)
def threshold (n q : Nat) (p : Bits) := q≤onCount n p

theorem thresholdIff : reliable n d r f w (threshold n q) ↔
    r+w*f < q ∧ q+d ≤ n := by
  constructor
  · rintro ⟨yes,no⟩
    have u := yes (low (n-d)) (by rw [prefixCount];omega)
    have v := no _ (attainable n r f w)
    unfold threshold at u v
    rw [prefixCount] at u v
    omega
  rintro ⟨l,k⟩
  unfold reliable threshold
  exact ⟨fun _ t => by omega,fun _ t => by have := unionCap t; omega⟩

theorem minimum : (∃ F, reliable n d r f w F) ↔ d+r+w*f < n := by
  constructor
  · rintro ⟨F,t,v⟩
    apply Nat.lt_of_not_ge
    intro l
    exact v _ (attainable n r f w) (t _ (by rw [prefixCount];omega))
  intro b
  exact ⟨threshold n (r+w*f+1),thresholdIff.mpr ⟨by omega,by omega⟩⟩

theorem noLifetime (n d r f : Nat) (pos : 0<f) :
    ¬∀ w, ∃ F, reliable n d r f w F := by
  intro k
  have t := minimum.mp (k n)
  have := Nat.le_mul_of_pos_right n pos
  omega

-- If the clock or version is invisible, the same rule must handle
-- different adverse extremes even if they never occur in the same version.
structure Demand where
  loss : Nat
  residue : Nat
  rate : Nat
  age : Nat

def load (b : Demand) := b.residue+b.age*b.rate
def robust (n : Nat) (B : Demand → Prop) (F : Bits → Prop) :=
  ∀ b, B b → reliable n b.loss b.residue b.rate b.age F

theorem sharedIff (n : Nat) (B : Demand → Prop) :
    (∃ F, robust n B F) ↔ ∀ a b, B a → B b → a.loss+load b<n := by
  constructor
  · rintro ⟨F,v⟩ a b x y
    have t := (v a x).1
    have k := (v b y).2 _ (attainable n b.residue b.rate b.age)
    unfold load
    apply Nat.lt_of_not_ge
    intro e
    exact k (t _ (by rw [prefixCount];omega))
  intro k
  refine ⟨fun p => ∃ a, B a ∧ n≤onCount n p+a.loss,?_⟩
  intro b y
  refine ⟨fun p z => ⟨b,y,z⟩,?_⟩
  rintro p e ⟨a,x,z⟩
  have u := k a b x y
  unfold load at u
  have := unionCap e
  omega
end Mobile


-- source: ThresholdE.lean

namespace Mobile

def inside (n : Nat) (p q : Bits) := ∀ i, i<n → p i=true → q i=true
def takeOn (p : Bits) (k : Nat) : Bits :=
  fun i => p i && decide (onCount i p<k)
def dropOn (p : Bits) (k : Nat) : Bits :=
  fun i => p i && decide (k≤onCount i p)
def unite (s t : Bits) : Bits := fun i => s i || t i
def apart (s t : Bits) : Bits := fun i => s i && !t i

theorem takeCount (p : Bits) (k n : Nat) :
    onCount n (takeOn p k)=min (onCount n p) k := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,onCount,ih]
    cases t : p n <;> simp [takeOn,t] <;> split <;> omega

theorem dropCount (p : Bits) (k n : Nat) :
    onCount n (dropOn p k)=onCount n p-k := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,onCount,ih]
    cases t : p n <;> simp [dropOn,t] <;> split <;> omega

theorem coverCount (p q : Bits) (n : Nat) (e : inside n p q) :
    onCount n p + onCount n (apart q p)=onCount n q := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    have u := ih (fun i h => e i (by omega))
    have k := e n (by omega)
    rw [onCount,onCount,onCount]
    cases a : p n <;> cases b : q n <;> simp [apart,a,b] at k ⊢ <;> omega

theorem splitWitness (p : Bits) (k n : Nat) :
    has n (takeOn p k) (dropOn p k) p := by
  intro i _ a
  simp [takeOn,dropOn,a];omega

theorem unionSize (n : Nat) (s t : Bits) :
    onCount n (unite s t) ≤ onCount n s+onCount n t :=
  unionBound (fun _ _ b => Bool.or_eq_true_iff.mp b)

theorem complete (n r f w : Nat) (p : Bits) :
    retained n r f w p ↔ onCount n p≤r+w*f := by
  refine ⟨unionCap,?_⟩
  induction w generalizing p with
  | zero => exact fun e => .initial (by simpa using e)
  | succ w ih =>
    intro e
    rw [Nat.succ_mul] at e
    exact .next (ih _ (by rw [takeCount];omega))
      (by rw [dropCount];omega) (splitWitness p (r+w*f) n)

-- The extra e domains are shorts at the final wiring, not endorsements.
-- The worst-case active mask may use them on top of the mobile history.
def exposed (n r f w e : Nat) (p : Bits) :=
  ∃ v b, retained n r f w v ∧ onCount n b≤e ∧ has n v b p

theorem exposedIff (n r f w e : Nat) (p : Bits) :
    exposed n r f w e p ↔ onCount n p≤r+w*f+e := by
  constructor
  · rintro ⟨v,b,u,k,g⟩
    have := unionBound g
    have := unionCap u
    omega
  intro l
  refine ⟨_,_,(complete ..).mpr ?_,?_,splitWitness p (r+w*f) n⟩
  · rw [takeCount];omega
  rw [dropCount];omega

-- A list of parallel physical series routes, each with its own identity.
-- Distinct routes may have the same contact set. Up to a whole routes can
-- be suppressed under service. Suppression alone cannot produce an output.
noncomputable def paths (n : Nat) (L : List Bits) (p : Bits) : Nat := by
  classical
  exact (L.filter (fun q => decide (inside n q p))).length

def resilient (n d r f w e a : Nat) (L : List Bits) :=
  (∀ p, n≤onCount n p+d → a < paths n L p) ∧
  (∀ p, exposed n r f w e p → paths n L p=0)

theorem activeRoute {n} {L : List Bits} {q p : Bits} (m : q ∈ L) (u : inside n q p) :
    0<paths n L p := by
  classical
  unfold paths
  apply List.length_pos_of_mem
  exact List.mem_filter.mpr ⟨m,decide_eq_true u⟩

theorem noShortRoute {n d r f w e a L} (t : resilient n d r f w e a L)
    {q} (h : q ∈ L) : r+w*f+e < onCount n q := by
  apply Nat.lt_of_not_ge
  intro g
  have s := t.2 q ((exposedIff ..).mpr g)
  have z := activeRoute (n:=n) (p:=q) h (fun _ _ v => v)
  omega

def same (n : Nat) (p q : Bits) := inside n p q ∧ inside n q p

theorem identical {n} {p q : Bits} (e : inside n p q)
    (cost : onCount n q≤onCount n p) : same n p q := by
  have u := coverCount p q n e
  have zero : onCount n (apart q p)=0 := by omega
  refine ⟨e,?_⟩
  clear e u cost
  induction n with
  | zero => intro i z;omega
  | succ n ih =>
    intro i k m
    rw [onCount] at zero
    by_cases b : i=n
    · subst i
      cases t : p n <;> simp [apart,t,m] at zero ⊢
    exact ih (by split at zero <;> omega) i (by omega) m

theorem tight {n d r f w e a L} (t : resilient n d r f w e a L)
    (edge : n=d+(r+w*f+e+1)) (p : Bits) (size : onCount n p=r+w*f+e+1) :
    a < paths n L p ∧ ∀ q ∈ L, inside n q p → same n q p := by
  refine ⟨t.1 p (by omega),?_⟩
  intro q m u
  have := noShortRoute t m
  exact identical u (by omega)
end Mobile


-- source: RealizationE.lean

namespace Mobile
variable {n d r f w e a : Nat}

theorem within {p q : Bits} (k : inside n p q) : onCount n p≤onCount n q := by
  have := coverCount p q n k
  omega

theorem diagramIff (L : List Bits) :
    resilient n d r f w e a L ↔
      (∀ p, n≤onCount n p+d → a < paths n L p) ∧
      ∀ t ∈ L, r+w*f+e < onCount n t := by
  classical
  constructor
  · exact fun k => ⟨k.1,fun _ m => noShortRoute k m⟩
  rintro ⟨b,h⟩
  refine ⟨b,?_⟩
  intro p x
  have l := (exposedIff ..).mp x
  unfold paths
  by_cases k : (L.filter (fun t => decide (inside n t p)))=[] 
  · rw [k];rfl
  obtain ⟨t,m⟩ := List.exists_mem_of_ne_nil _ k
  obtain ⟨q,z⟩ := List.mem_filter.mp m
  have u := within (of_decide_eq_true z)
  have := h t q
  omega

-- All n-bit masks, constructed without a choice of future failed domains.
def patch (p : Bits) (n : Nat) (b : Bool) : Bits := fun j => if j=n then b else p j
def masks : Nat → List Bits
  | 0 => [fun _ => false]
  | n+1 => (masks n).map (fun p => patch p n false) ++
           (masks n).map (fun p => patch p n true)

theorem represent (n : Nat) (s : Bits) :
    ∃ t ∈ masks n, ∀ i, i<n → t i=s i := by
  induction n with
  | zero => exact ⟨_,List.mem_cons_self ..,fun i h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨t,l,k⟩ := ih
    refine ⟨patch t n (s n),?_,?_⟩
    · rw [masks]
      cases v : s n
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t,l,rfl⟩))
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,l,rfl⟩))
    intro j a
    unfold patch
    split
    · subst j;rfl
    exact k j (by omega)

noncomputable def layer (n q : Nat) : List Bits := by
  classical
  exact (masks n).filter (fun p => decide (onCount n p=q))

theorem member (p : Bits) (q : Nat) (v : q≤onCount n p) :
    ∃ t ∈ layer n q, inside n t p := by
  classical
  obtain ⟨t,m,k⟩ := represent n (takeOn p q)
  have a : inside n t (takeOn p q) := fun i l b => (k i l).symm.trans b
  have b : inside n (takeOn p q) t := fun i l u => (k i l).trans u
  have eq : onCount n t=q := by
    rw [Nat.le_antisymm (within a) (within b),takeCount,Nat.min_eq_right v]
  refine ⟨t,List.mem_filter.mpr ⟨m,decide_eq_true eq⟩,?_⟩
  intro j l e
  exact (Bool.and_eq_true_iff.mp (a j l e)).1

theorem appendPaths (n : Nat) (L M : List Bits) (p : Bits) :
    paths n (L++M) p=paths n L p+paths n M p := by
  classical
  simp [paths,List.filter_append]

def copies (L : List Bits) : Nat → List Bits
  | 0 => []
  | j+1 => L ++ copies L j

theorem duplicate (L : List Bits) (p : Bits) (j : Nat) :
    paths n (copies L j) p = j * paths n L p := by
  induction j with
  | zero => simp [paths,copies]
  | succ j ih => rw [copies,appendPaths,ih,Nat.succ_mul,Nat.add_comm]

theorem retainedMember (L : List Bits) (j : Nat) {t} (v : t ∈ copies L j) : t ∈ L := by
  induction j with
  | zero => simp [copies] at v
  | succ j ih =>
    rw [copies] at v
    exact (List.mem_append.mp v).elim id ih

noncomputable def make (n q a : Nat) := copies (layer n q) (a+1)

theorem construct {q : Nat} (high : r+w*f+e < q) (lowRisk : q+d≤n) :
    resilient n d r f w e a (make n q a) := by
  classical
  apply (diagramIff ..).mpr
  constructor
  · intro p l
    obtain ⟨t,m,h⟩ := member (n:=n) p q (by omega)
    have z := activeRoute m h
    rw [make,duplicate]
    exact Nat.le_mul_of_pos_right _ z
  intro t m
  have k : t ∈ layer n q := retainedMember _ _ m
  have z : onCount n t=q := of_decide_eq_true (List.mem_filter.mp k).2
  omega

theorem lower (L : List Bits) (k : resilient n d r f w e a L) :
    d+r+w*f+e<n := by
  apply Nat.lt_of_not_ge
  intro no
  have a1 := k.1 (low (n-d)) (by rw [prefixCount];omega)
  have a2 := k.2 (low (n-d)) ((exposedIff ..).mpr (by rw [prefixCount];omega))
  omega

theorem designIff :
    (∃ L, resilient n d r f w e a L) ↔ d+r+w*f+e<n := by
  constructor
  · rintro ⟨L,k⟩;exact lower L k
  intro h
  exact ⟨_,construct (q:=r+w*f+e+1) (by omega) (by omega)⟩

theorem twoShifts : (∃ L, resilient 7 2 0 2 2 0 0 L) ∧
    ¬(∃ L, resilient 6 2 0 2 2 0 0 L) :=
  ⟨designIff.mpr (by decide),fun k => (by decide : ¬(2+0+2*2+0<6)) (designIff.mp k)⟩
end Mobile


-- source: RegimesE.lean


namespace EndPoint
open Charter Surface
variable {S I A T J : Type}
variable (D : Plant S I A) (s : S) (H : Nat)
variable (lo hi : Effect S I A)

def weaker (L U : Effect S I A) := ∀ x i a, L x i a → U x i a
def between (E : Effect S I A) := weaker lo E ∧ weaker E hi

-- All intermediate response maps, including those obtained by varying
-- contact topology between visits. Keep residual rights in S or A.
theorem envelopeIff (order : weaker lo hi) :
    (∀ E, between lo hi E → controls D s H E) ↔
    controls D s H lo ∧ controls D s H hi := by
  constructor
  · intro f
    exact ⟨f lo ⟨fun _ _ _ h => h,order⟩,f hi ⟨order,fun _ _ _ h => h⟩⟩
  rintro ⟨l,h⟩ E ⟨p,q⟩
  obtain ⟨i,k⟩ := (replaceIff ..).mp l
  have r := ((replaceIff ..).mp h).2
  apply (replaceIff ..).mpr
  exact ⟨i,fun x j a v => ⟨fun t => (r x j a v).mp (q x j a t),
    fun t => p x j a ((k x j a v).mpr t)⟩⟩

-- Same claim for any specified family, without requiring the two
-- extremal maps to be actual members. The family is nonempty.
def bottom (V : Effect S I A → Prop) : Effect S I A :=
  fun x i a => ∀ E, V E → E x i a
def top (V : Effect S I A → Prop) : Effect S I A :=
  fun x i a => ∃ E, V E ∧ E x i a

theorem allVariants (V : Effect S I A → Prop) (existsV : ∃ E, V E) :
    (∀ E, V E → controls D s H E) ↔
    controls D s H (bottom V) ∧ controls D s H (top V) := by
  obtain ⟨Q,u⟩ := existsV
  constructor
  · intro k
    have v := (replaceIff ..).mp (k Q u)
    have e (E) (m : V E) := ((replaceIff ..).mp (k E m)).2
    constructor
    · exact (replaceIff ..).mpr ⟨v.1,fun x i a p =>
        ⟨fun z => (v.2 _ _ _ p).mp (z Q u),fun w E m => (e E m x i a p).mpr w⟩⟩
    refine (replaceIff ..).mpr ⟨v.1,?_⟩
    intro x i a p
    constructor
    · rintro ⟨E,m,t⟩;exact (e E m x i a p).mp t
    exact fun w => ⟨Q,u,(v.2 x i a p).mpr w⟩
  intro h E m
  have ord : weaker (bottom V) (top V) :=
    fun _ _ _ a => ⟨E,m,a E m⟩
  exact (envelopeIff D s H _ _ ord).mpr h E
    ⟨fun _ _ _ k => k E m,fun _ _ _ k => ⟨E,m,k⟩⟩

-- If different choices affect future state beyond the protected bit,
-- include that choice in A. The premise quantifies over that enlarged plant.
theorem adversarialSwitch (V : Effect S I A → Prop)
    (ok : ∀ E, V E → controls D s H E)
    (pick : S → I → A → Effect S I A)
    (h : ∀ x i a, V (pick x i a)) (someV : ∃ E, V E) :
    controls D s H (fun x i a => pick x i a x i a) := by
  obtain ⟨Q,v⟩ := someV
  refine (replaceIff ..).mpr ⟨((replaceIff ..).mp (ok Q v)).1,?_⟩
  intro x i a b
  exact ((replaceIff ..).mp (ok _ (h x i a))).2 x i a b

theorem noLastPrivilege {x i a} (p : realizedAt D s x i a) (v : D.stop x i) :
    ¬∀ E, controls D s H E :=
  fun h => unilateral D p v (fun _ _ _ => True) trivial (h _)

theorem noCompulsion {x i a} (p : realizedAt D s x i a) (v : goal D x i a) :
    ¬∀ E, controls D s H E :=
  fun h => writeStrike D p v (fun _ _ _ => False) id (h _)

-- With optional installation, the cable map is fixed except for the
-- selected input coordinates. A bad path newly energized by selection
-- requires a changed model (or the joint-route construction below).
def panel (B : Board S I A T J) (P : Mask J) : Board S I A T J :=
  {B with contacts := fun x i a j => P j ∧ B.contacts x i a j}

theorem panelIff (B : Board S I A T J) (budget : Mask J → Prop) :
    (∃ P L, budget P ∧ monotone L ∧ controls D s H (acts (panel B P) L)) ↔
      controls D s H (goal D) ∧ clearCut (rows D B s) ∧
      ∃ P, budget P ∧ ∀ p n, must (rows D B s) p → deny (rows D B s) n →
       (rows D B s).mode p=(rows D B s).mode n →
       ∃ j, P j ∧ (rows D B s).active p j ∧ ¬(rows D B s).active n j := by
  constructor
  · rintro ⟨P,L,c,m,q⟩
    obtain ⟨w,k⟩ := (fixedBoard ..).mp q
    obtain ⟨u,z⟩ := (installIff (rows D B s) P).mp ⟨L,m,k⟩
    exact ⟨w,u,P,c,z⟩
  rintro ⟨u,v,P,c,z⟩
  obtain ⟨L,m,g⟩ := (installIff (rows D B s) P).mpr ⟨v,z⟩
  exact ⟨P,L,c,m,(fixedBoard ..).mpr ⟨u,g⟩⟩
end EndPoint


-- source: ForceE.lean


namespace Mobile
variable {n d r f w e a : Nat}

-- Actual edits to individual routes: a common contact mask is presented;
-- a cut may remove up to e requirements PER ROUTE and up to a routes
-- can fail closed. No additive probability or independence model.
def distance (n : Nat) (p t : Bits) := onCount n (apart t p)
def normal (n d : Nat) (p : Bits) := n≤onCount n p+d
def cutSafe (n r f w e : Nat) (L : List Bits) :=
  ∀ p, retained n r f w p → ∀ t ∈ L, e < distance n p t

theorem gap {p t : Bits} (short : distance n p t ≤ e) (q : retained n r f w p) :
    exposed n r f w e t := by
  refine ⟨p,apart t p,q,short,?_⟩
  intro i _ j
  cases b : p i <;> simp [apart,b,j]

theorem threatened {t : Bits} (q : exposed n r f w e t) :
    ∃ p, retained n r f w p ∧ distance n p t≤e := by
  obtain ⟨p,b,h,l,y⟩ := q
  refine ⟨p,h,Nat.le_trans (within (p:=apart t p) ?_) l⟩
  intro i a u
  simp [apart] at u
  rcases y i a u.1 with v|v
  · simp [v] at u
  exact v

theorem geometryIff (L : List Bits) :
    resilient n d r f w e a L ↔
      (∀ p, normal n d p → a < paths n L p) ∧ cutSafe n r f w e L := by
  classical
  rw [diagramIff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p k t m
    apply Nat.lt_of_not_ge
    intro u
    exact Nat.not_le_of_gt (h t m) ((exposedIff ..).mp (gap u k))
  intro h t m
  apply Nat.lt_of_not_ge
  intro u
  obtain ⟨p,k,l⟩ := threatened ((exposedIff ..).mpr u)
  exact Nat.not_lt_of_ge l (h p k t m)

-- The same exact constraints for every in-flight topology in a family.
-- Shared masks/rights must count all paths still able to act together.
def family (n d r f w e a : Nat) (L : List Bits → Prop) :=
  ∀ g, L g → resilient n d r f w e a g

theorem familyIff (L : List Bits → Prop) :
    family n d r f w e a L ↔
      (∀ g, L g → ∀ p, normal n d p → a<paths n g p) ∧
      ∀ g, L g → ∀ t ∈ g, r+w*f+e < onCount n t :=
  ⟨fun h => ⟨fun g q => ((diagramIff g).mp (h g q)).1,
                fun g q => ((diagramIff g).mp (h g q)).2⟩,
   fun h g q => (diagramIff g).mpr ⟨h.1 g q,h.2 g q⟩⟩

def common (n e a : Nat) (B : Demand → Prop) (L : List Bits) :=
  ∀ b, B b → resilient n b.loss b.residue b.rate b.age e a L

-- The hardware is not given a trusted revision tag. Worst positive and
-- worst veto rows may be drawn from entirely different revisions.
theorem across (n e a : Nat) (B : Demand → Prop) :
    (∃ L, common n e a B L) ↔ ∀ p v, B p → B v → p.loss+load v+e<n := by
  classical
  constructor
  · rintro ⟨L,g⟩ p v u h
    apply Nat.lt_of_not_ge
    intro no
    let t := low (n-p.loss)
    have r := (g p u).1 t (by unfold t;rw [prefixCount];omega)
    unfold load at no
    have s := (g v h).2 t ((exposedIff ..).mpr (by unfold t;rw [prefixCount];omega))
    omega
  intro k
  by_cases has : ∃ b, B b
  · obtain ⟨b,h⟩ := has
    let good := fun q : Nat => ∀ v, B v → load v+e<q
    obtain ⟨q,f,lo⟩ := Nine.TDR.least good ⟨n,fun v j => by have := k b v h j;omega⟩
    refine ⟨make n q a,?_⟩
    intro p u
    have z := f p u
    unfold load at z
    have l := lo (n-p.loss) (fun v j => by have := k p v u j; omega)
    have := k p p u u
    exact construct z (by omega)
  exact ⟨[],fun b u => False.elim (has ⟨b,u⟩)⟩

def day : Demand := ⟨3,0,1,1⟩
def night : Demand := ⟨1,0,3,1⟩
def either (b : Demand) := b=day ∨ b=night

theorem hiddenRevision :
    (∃ L, resilient 5 3 0 1 1 0 0 L) ∧
    (∃ L, resilient 5 1 0 3 1 0 0 L) ∧ ¬∃ L, common 5 0 0 either L := by
  refine ⟨designIff.mpr (by decide),designIff.mpr (by decide),?_⟩
  intro u
  have v := (across ..).mp u day night (.inl rfl) (.inr rfl)
  exact (by decide : ¬(day.loss + load night + 0 < 5)) v
end Mobile


-- source: SelectiveE.lean


namespace Mobile
-- Per route occurrence, including identical physical copies. Under grant
-- the complement of p may cooperate selectively, but cannot prevent a
-- route containing only p. Outages may suppress any occurrence.
inductive GrantLog (n : Nat) (p : Bits) : List Bits → Nat → Bool → Prop where
  | empty : GrantLog n p [] 0 false
  | disable {t L k b} : GrantLog n p L k b → GrantLog n p (t::L) (k+1) b
  | available {t L k b} (z : Bool) :
      (inside n t p → z=true) → GrantLog n p L k b →
      GrantLog n p (t::L) k (z || b)

-- Under refusal a cooperative-looking domain can close selectively on
-- precisely one route. A forced event needs only one route, not all of them.
inductive VetoLog (n e : Nat) (p : Bits) : List Bits → Bool → Prop where
  | empty : VetoLog n e p [] false
  | route {t L b} (z : Bool) :
      (z=true → distance n p t≤e) → VetoLog n e p L b →
      VetoLog n e p (t::L) (z || b)

variable {n d r f w e a : Nat} {p t : Bits} {L : List Bits}

theorem pathsHead (n : Nat) (t : Bits) (L : List Bits) (p : Bits) :
    paths n (t::L) p=paths n L p + (by classical exact if inside n t p then 1 else 0) := by
  classical
  by_cases q : inside n t p <;> simp [paths,q]

theorem suppression {k b} (v : GrantLog n p L k b) (s : b=false) : paths n L p≤k := by
  classical
  induction v with
  | empty => simp [paths]
  | disable _ ih =>
    have := ih s
    rw [pathsHead];split <;> omega
  | @available t L k b z f _ ih =>
    have h := Bool.or_eq_false_iff.mp s
    have j : ¬inside n t p := fun r => Bool.noConfusion (h.1.symm.trans (f r))
    rw [pathsHead,if_neg j,Nat.add_zero]
    exact ih h.2

theorem stopExact (n : Nat) (p : Bits) (L : List Bits) : GrantLog n p L (paths n L p) false := by
  classical
  induction L with
  | nil => exact .empty
  | cons t L ih =>
    rw [pathsHead]
    split
    · exact .disable ih
    · rename_i no
      exact .available false (fun h => False.elim (no h)) ih

theorem serviceIff (n a : Nat) (p : Bits) (L : List Bits) :
    (∀ k b, k≤a → GrantLog n p L k b → b=true) ↔ a<paths n L p := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun l => Bool.noConfusion (h _ _ l (stopExact n p L))
  intro k j b l g
  cases b with
  | true => rfl
  | false => have := suppression g rfl;omega

theorem noSignal (n e : Nat) (p : Bits) (L : List Bits) : VetoLog n e p L false := by
  induction L with
  | nil => exact .empty
  | cons _ _ ih => exact .route false (fun h => Bool.noConfusion h) ih

theorem refusalIff (n e : Nat) (p : Bits) (L : List Bits) :
    VetoLog n e p L true ↔ ∃ t ∈ L, distance n p t≤e := by
  induction L with
  | nil =>
    constructor
    · intro h;cases h
    simp
  | cons t L ih =>
    constructor
    · intro h
      have decompose {v : Bool} (q : VetoLog n e p (t::L) v) :
          ∃ z b, v=(z || b) ∧ (z=true → distance n p t≤e) ∧ VetoLog n e p L b := by
        cases q with
        | route z f u => exact ⟨z,_,rfl,f,u⟩
      obtain ⟨z,b,eq,f,u⟩ := decompose h
      cases z with
      | true => exact ⟨t,by simp,f rfl⟩
      | false =>
        have e' : b=true := by simpa using eq.symm
        subst b
        obtain ⟨i,m,g⟩ := ih.mp u
        exact ⟨i,List.mem_cons_of_mem _ m,g⟩
    rintro ⟨i,m,k⟩
    rcases List.mem_cons.mp m with rfl|v
    · exact .route true (fun _ => k) (noSignal ..)
    exact .route false (fun j => Bool.noConfusion j) (ih.mpr ⟨i,v,k⟩)

def durable (n d r f w e a : Nat) (L : List Bits) :=
  (∀ p, normal n d p → ∀ k b, k≤a → GrantLog n p L k b → b=true) ∧
  (∀ p, retained n r f w p → ¬VetoLog n e p L true)

theorem durableIff (L : List Bits) :
    durable n d r f w e a L ↔ resilient n d r f w e a L := by
  rw [geometryIff]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨fun p h => (serviceIff ..).mp (u p h),fun p l t m =>
      Nat.lt_of_not_ge (fun k => v _ l ((refusalIff ..).mpr ⟨t,m,k⟩))⟩
  rintro ⟨u,v⟩
  refine ⟨fun p h => (serviceIff ..).mpr (u p h),?_⟩
  intro p t k
  obtain ⟨i,m,v'⟩ := (refusalIff ..).mp k
  exact Nat.not_lt_of_ge v' (v p t i m)

theorem inverse :
    (∃ L, durable n d r f w e a L) ↔ d+r+w*f+e<n :=
  (exists_congr fun _ => durableIff _).trans designIff
end Mobile


-- source: PipeRows.lean

namespace PipeRows

-- Measurements: binary positions correspond to the registered pipe order.
-- Contact bits refer to the scripted relinquishments, EOF bits are read().
def small : List Nat := [7, 11, 19, 13, 21, 25, 14, 22, 26, 28]
def first : List Nat := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 8, 64, 75, 0, 0, 0, 4, 0, 16, 128, 149, 0, 32, 256, 294, 512, 568, 960, 1023]
def large : List Nat := [31, 47, 79, 55, 87, 103, 59, 91, 107, 115, 61, 93, 109, 117, 121, 62, 94, 110, 118, 122, 124]
def second : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 64, 0, 1024, 32768, 33867, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 128, 0, 2048, 65536, 67733, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 256, 0, 4096, 131072, 135462, 0, 0, 0, 512, 0, 8192, 262144, 270904, 0, 16384, 524288, 541632, 1048576, 1080320, 2064384, 2097151]

def response (p : Nat) : List Nat → Nat
  | [] => 0
  | t::L => (if p &&& t=t then 1 else 0) + 2 * response p L
def cell (v : List Nat) (i : Nat) := (v[i]?).getD 99999999
def bits (x : Nat) : Mobile.Bits := fun j => x.testBit j
def mass (n x : Nat) := Mobile.onCount n (bits x)

theorem rowsFive :
    ∀ x : Fin 32, cell first x.val=response x.val small := by decide +kernel
theorem rowsSeven :
    ∀ x : Fin 128, cell second x.val=response x.val large := by decide +kernel

theorem iffFive :
    ∀ x : Fin 32, 0<cell first x.val ↔ 3≤mass 5 x.val := by decide +kernel
theorem iffSeven :
    ∀ x : Fin 128, 0<cell second x.val ↔ 5≤mass 7 x.val := by decide +kernel

theorem twoWriters :
    cell first 3=0 ∧ 0<cell first 28 := by decide +kernel
theorem firstTwoWindows :
    0<cell first 15 ∧ cell second 15=0 := by decide +kernel
theorem thirdWindow :
    0<cell second 63 ∧ 0<cell second 79 := by decide +kernel

-- Normal service and veto bounds at any recorded mask, not just examples.
theorem instrumentFive (x : Fin 32) :
    (5≤mass 5 x.val+2 → 0<cell first x.val) ∧
    (mass 5 x.val≤2 → cell first x.val=0) := by
  have := iffFive x;omega
theorem instrumentSeven (x : Fin 128) :
    (7≤mass 7 x.val+2 → 0<cell second x.val) ∧
    (mass 7 x.val≤4 → cell second x.val=0) := by
  have := iffSeven x;omega
end PipeRows


-- source: ClockE.lean

namespace Assembly
open Charter EndPoint PipeRows
-- Revision is an arbitrary natural, not a certified actor. The remaining
-- phase is the externally specified obligation: 0 ready, 1/2 draining,
-- 3 stopped. The second input bit requests service or human rearm.
abbrev State := Nat × Fin 4
abbrev Input := Bool × Bool
abbrev Act := Nat × Fin 128
def start : State := (0,0)
def stage (p : Fin 4) (i : Input) : Fin 4 :=
  if p=1 then 2 else if p=2 then 3 else
  if p=3 then (if !i.1 && i.2 then 0 else 3)
  else if i.1 then 1 else 0
def owed (p : Fin 4) := p=1 ∨ p=2
def left (p : Fin 4) : Nat := if p=1 then 2 else if p=2 then 1 else 0
def admitBit (p : Fin 4) (i : Input) := i.1=false ∧ p=0 ∧ i.2=true
def plant : Plant State Input Act where
  possible x i a :=
    (admitBit x.2 i → 5 ≤ mass 7 a.2.val) ∧
    (¬admitBit x.2 i → mass 7 a.2.val ≤ 4)
  stop _ i := i.1=true
  service x i _ := x.2=0 ∧ i.2=true
  next x i a _ y := y=(a.1,stage x.2 i)
  extra x i a y := y.1=a.1 ∧ y.2=stage x.2 i
  pending x := owed x.2

def received : Effect State Input Act := fun _ _ a => 0<cell second a.2.val

theorem corresponds (x i a) (h : plant.possible x i a) :
    received x i a ↔ goal plant x i a := by
  rw [received,iffSeven]
  have k : goal plant x i a ↔ admitBit x.2 i := by
    simp [goal,plant,admitBit]
  rw [k]
  exact ⟨fun b => Classical.byContradiction (fun g => Nat.not_le_of_gt b (h.2 g)),h.1⟩

theorem nonempty (x i) (v : Nat) : ∃ m, plant.possible x i (v,m) := by
  classical
  by_cases q : admitBit x.2 i
  · exact ⟨127,fun _ => by change 5 ≤ mass 7 127;decide +kernel,fun k => False.elim (k q)⟩
  exact ⟨0,fun k => False.elim (q k),fun _ => by change mass 7 0≤4;decide +kernel⟩

theorem schedule :
    ∀ p : Fin 4, ∀ b c : Bool, left p≤2 ∧ ((p=1 ∨ p=2) →
      0<left p ∧ left (stage p (b,c))<left p) := by decide +kernel

theorem live : controls plant start 2 received := by
  apply sound (frame plant received) plant.possible (X:=fun _ => True) (r:=fun x => left x.2)
  refine ⟨trivial,?_⟩
  intro x _
  have k := schedule x.2 false false
  refine ⟨?_,k.1,fun r => (k.2 r).1,?_⟩
  · intro i
    obtain ⟨m,t⟩ := nonempty x i 0
    refine ⟨⟨_,t⟩,?_⟩
    intro a g
    refine ⟨⟨(),(a.1,stage x.2 i),rfl⟩,?_⟩
    intro o y e
    change y=(a.1,stage x.2 i) at e
    subst y
    exact ⟨corresponds _ _ _ g,rfl,rfl⟩
  rintro y ⟨i,a,_,_,e⟩
  change y=(a.1,stage x.2 i) at e
  subst y
  exact ⟨trivial,fun u _ => ((schedule x.2 i.1 i.2).2 u).2⟩

theorem changeAny (x i) (v : Nat) :
    link (frame plant received) plant.possible x (v,stage x.2 i) := by
  obtain ⟨m,t⟩ := nonempty x i v
  exact ⟨i,(v,m),(),t,rfl⟩

theorem cannotShorten : ¬controls plant start 1 received := by
  have v : Seen (frame plant received) plant.possible start (42,1) :=
    .more .base (changeAny start (true,false) 42)
  apply loses _ _ v
  exact ⟨.inl rfl,(43,2),changeAny (42,1) (true,true) 43,.inr rfl⟩

theorem noOverwrite (H : Nat) :
    ¬controls plant start H (fun _ _ _ => True) := by
  obtain ⟨m,k⟩ := nonempty start (true,true) 7
  exact unilateral plant (x:=start) (i:=(true,true)) (a:=(7,m)) ⟨.base,k⟩ rfl _ trivial

theorem actualPositive (v : Nat) : plant.possible start (false,true) (v,⟨124,by decide⟩) ∧
    received start (false,true) (v,⟨124,by decide⟩) := by
  refine ⟨⟨fun _ => ?_,fun h => False.elim (h ⟨rfl,rfl,rfl⟩)⟩,?_⟩
  · change 5 ≤ mass 7 124;decide +kernel
  change 0<cell second 124;decide +kernel
end Assembly



-- source: Ceiling.lean


namespace TraceBudget
-- No state bound, maximum horizon, cost cap or finite branching assumption.
-- A step may include a change in the available rules or in the endpoint.
abbrev Graph (S : Type) := S → Nat → S → Prop
variable {S : Type} (E : Graph S)
inductive Walk : S → Nat → S → Prop where
  | nil (x) : Walk x 0 x
  | step {x a y b z} : E x a y → Walk y b z → Walk x (a+b) z

def reach (s x : S) := ∃ c, Walk E s c x
def cap (s : S) (B : Nat) := ∀ c y, Walk E s c y → c≤B
def exactAt (s : S) (B : Nat) := cap E s B ∧ ∃ y, Walk E s B y
def price (s : S) (v : S → Nat) :=
  ∀ x, reach E s x → ∀ c y, E x c y → c+v y ≤ v x

variable {s x y z : S} {a b B : Nat}
theorem single (h : E x a y) : Walk E x a y := by
  simpa using Walk.step (E:=E) h (.nil y)

theorem cat (v : Walk E x a y) (t : Walk E y b z) : Walk E x (a+b) z := by
  induction v with
  | nil => simpa using t
  | step p _ ih => rw [Nat.add_assoc];exact .step p (ih t)

theorem next (p : reach E s x) (q : E x a y) : reach E s y := by
  obtain ⟨_,h⟩ := p
  exact ⟨_,cat E h (single E q)⟩

theorem sumBound {v} (q : price E s v) (u : reach E s x) (p : Walk E x a y) :
    a+v y≤v x := by
  induction p with
  | nil => simp
  | step e _ ih =>
    have := ih (next E u e)
    have := q _ u _ _ e
    omega

theorem sound {v} (q : price E s v) : cap E s (v s) := by
  intro n t p
  have := sumBound E q ⟨0,.nil s⟩ p
  omega

theorem attainable (k : cap E s B) : ∃ n, exactAt E s n := by
  obtain ⟨n,p,l⟩ := Nine.TDR.least (cap E s) ⟨B,k⟩
  refine ⟨n,p,?_⟩
  by_cases h : n=0
  · subst n;exact ⟨s,.nil s⟩
  apply Classical.byContradiction
  intro g
  have a : cap E s (n-1) := by
    intro b t u
    have := p b t u
    have e : b≠n := fun q => g ⟨t,q ▸ u⟩
    omega
  have := l _ a
  omega

-- Least potential, constructed from the model rather than supplied credits.
theorem sharpPotential (k : cap E s B) :
    ∃ v, price E s v ∧ ∀ t, reach E s t → exactAt E t (v t) := by
  classical
  have sel (t) : ∃ n, reach E s t → exactAt E t n := by
    by_cases e : reach E s t
    · obtain ⟨d,w⟩ := e
      have m : cap E t B := by
        intro c y p
        have := k _ _ (cat E w p)
        omega
      obtain ⟨n,h⟩ := attainable E m
      exact ⟨n,fun _ => h⟩
    exact ⟨0,fun j => False.elim (e j)⟩
  let v := fun t => Classical.choose (sel t)
  have best (t) : reach E s t → exactAt E t (v t) := Classical.choose_spec (sel t)
  refine ⟨v,?_,best⟩
  intro u e c t h
  obtain ⟨z,q⟩ := (best t (next E e h)).2
  exact (best u e).1 _ z (.step h q)

theorem capIff (s : S) (B : Nat) :
    cap E s B ↔ ∃ v, price E s v ∧ v s≤B := by
  constructor
  · intro t
    obtain ⟨v,p,g⟩ := sharpPotential E t
    obtain ⟨z,l⟩ := (g s ⟨_,.nil s⟩).2
    exact ⟨v,p,t _ z l⟩
  rintro ⟨v,h,k⟩ c y q
  exact Nat.le_trans (sound E h c y q) k

theorem finiteIff (s : S) :
    (∃ B, cap E s B) ↔ ∃ v, price E s v := by
  constructor
  · rintro ⟨B,k⟩
    obtain ⟨v,p,_⟩ := (capIff ..).mp k
    exact ⟨v,p⟩
  rintro ⟨_,q⟩;exact ⟨_,sound E q⟩

theorem profitableReturn (t : reach E s x) (p : Walk E x a x) (pos : 0<a) :
    ¬∃ B, cap E s B := by
  intro k
  obtain ⟨v,q⟩ := (finiteIff ..).mp k
  have := sumBound E q t p
  omega

-- Acyclic does not imply safe on an infinite state space.
def ladder : Graph Nat := fun x c y => c=1 ∧ y=x+1
theorem climb (x n : Nat) : Walk ladder x n (x+n) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih =>
    have w := Walk.step (E:=ladder) (x:=x) (y:=x+1) (a:=1) ⟨rfl,rfl⟩ (ih (x+1))
    rw [show 1+n=n+1 by omega,show x+1+n=x+(n+1) by omega] at w
    exact w

theorem noCeiling : ¬∃ B, cap ladder 0 B := by
  rintro ⟨b,h⟩
  have := h _ _ (climb 0 (b+1))
  omega

theorem motion {i j k} (p : Walk ladder i k j) : j=i+k := by
  induction p with
  | nil => rfl
  | step f _ ih => rcases f with ⟨rfl,rfl⟩;omega
end TraceBudget


-- source: Intervention.lean

namespace TraceBudget
variable {S U : Type} (E : Graph S) (F : Graph U)
-- The projection is a proof obligation. It need not observe internal state,
-- be one-to-one, or preserve the number of private steps.
def refinement (p : U → S) (z : U) :=
  ∀ u, reach F z u → ∀ c v, F u c v → ∃ d, c≤d ∧ Walk E (p u) d (p v)

theorem transfer {p : U → S} {z : U} (h : refinement E F p z)
    {b : Nat} (bound : cap E (p z) b) : cap F z b := by
  have lift {x y c} (k : Walk F x c y) (r : reach F z x) :
      ∃ d, c≤d ∧ Walk E (p x) d (p y) := by
    induction k with
    | nil => exact ⟨0,Nat.le_refl _,.nil _⟩
    | step f _ ih =>
      obtain ⟨d,l,m⟩ := h _ r _ _ f
      obtain ⟨j,u,t⟩ := ih (next F r f)
      exact ⟨_,Nat.add_le_add l u,cat E m t⟩
  intro c x q
  obtain ⟨_,v,w⟩ := lift q ⟨0,.nil z⟩
  exact Nat.le_trans v (bound _ _ w)

-- A version counter may accelerate arbitrarily. Private work changes no
-- authority; public work can use any legal action, including edits.
def expand : Graph (S × Nat) := fun x c y =>
  x.2<y.2 ∧ (E x.1 c y.1 ∨ (c=0 ∧ y.1=x.1))

theorem expansionRefines (s : S) (n : Nat) :
    refinement E (expand E) Prod.fst (s,n) := by
  rintro x _ c y ⟨_,v|⟨h,t⟩⟩
  · exact ⟨_,Nat.le_refl _,single E v⟩
  refine ⟨0,by omega,?_⟩
  rw [t];exact .nil _

theorem runsForever (s : S) (g : Nat → Nat) (inc : ∀ t, t<g t) (n : Nat) :
    expand E (s,n) 0 (s,g n) := ⟨inc _,.inr ⟨rfl,rfl⟩⟩

theorem replay (g : Nat → Nat) (inc : ∀ t, t<g t) {s x c}
    (p : Walk E s c x) (n : Nat) : ∃ j, Walk (expand E) (s,n) c (x,j) := by
  induction p generalizing n with
  | nil => exact ⟨n,.nil _⟩
  | step k _ ih =>
    obtain ⟨j,t⟩ := ih (g n)
    exact ⟨j,.step ⟨inc _,.inl k⟩ t⟩

theorem unchanged (s : S) (n b : Nat) :
    cap (expand E) (s,n) b ↔ cap E s b := by
  constructor
  · intro v c y t
    obtain ⟨_,h⟩ := replay E Nat.succ (fun _ => Nat.lt_succ_self _) t n
    exact v _ _ h
  exact transfer E _ (expansionRefines E s n)
end TraceBudget

namespace PairCost
open TraceBudget
variable {S I A O : Type}
-- Two executions with identical external inputs; only endogenous choices
-- differ. I must include shared external disturbances if they matter.
abbrev Plant (S I A O : Type) := S → I → A → O × S
variable (T : Plant S I A O) (loss : O → O → Nat)

def productGraph : Graph (S × S) := fun x k y =>
  ∃ i a b, k=loss (T x.1 i a).1 (T x.2 i b).1 ∧
    y=((T x.1 i a).2,(T x.2 i b).2)

def replay (x : S × S) : List (I × A × A) → Nat × (S × S)
  | [] => (0,x)
  | (i,a,b)::t =>
    let p := T x.1 i a
    let q := T x.2 i b
    let h := replay (p.2,q.2) t
    (loss p.1 q.1+h.1,h.2)

theorem scripts (x : S × S) (t : List (I × A × A)) :
    Walk (productGraph T loss) x (replay T loss x t).1 (replay T loss x t).2 := by
  induction t generalizing x with
  | nil => exact .nil _
  | cons e _ ih =>
    rcases e with ⟨i,a,b⟩
    exact .step ⟨i,a,b,rfl,rfl⟩ (ih _)

theorem scriptWitness {x y c} (h : Walk (productGraph T loss) x c y) :
    ∃ t, replay T loss x t=(c,y) := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | step a _ ih =>
    obtain ⟨i,u,v,rfl,rfl⟩ := a
    obtain ⟨t,h⟩ := ih
    exact ⟨(i,u,v)::t,by simp only [replay,h]⟩

def diameter (s : S) (B : Nat) :=
  ∀ t, (replay T loss (s,s) t).1 ≤ B

theorem exactIff (s : S) (B : Nat) :
    diameter T loss s B ↔ ∃ v, price (productGraph T loss) (s,s) v ∧ v (s,s)≤B := by
  rw [←capIff]
  constructor
  · intro e c y p
    obtain ⟨t,h⟩ := scriptWitness T loss p
    have := e t
    rwa [h] at this
  exact fun h t => h _ _ (scripts ..)

def diff (a b : Bool) := if a=b then 0 else 1
def external : Plant Unit Bool Bool Bool := fun _ i _ => (i,())
def delegate : Plant Unit Bool Bool Bool := fun _ i a => (i && a,())

theorem independent : diameter external diff () 0 := by
  apply (exactIff ..).mpr
  refine ⟨fun _ => 0,?_,Nat.le_refl _⟩
  rintro _ _ _ _ ⟨_,_,_,rfl,_⟩
  simp [external,diff]

theorem reusable : ¬∃ B, diameter delegate diff () B := by
  rintro ⟨B,k⟩
  obtain ⟨v,g,_⟩ := (exactIff ..).mp k
  have bad : productGraph delegate diff ((),()) 1 ((),()) :=
    ⟨true,true,false,rfl,rfl⟩
  have := g _ ⟨0,.nil _⟩ _ _ bad
  omega
end PairCost


-- source: Lineage.lean

namespace Lineage
open TraceBudget

-- A live token can be rewritten once per step. Which kind, which rule
-- and where in the inventory are unrestricted. A rule may spawn copies.
abbrev Menu (K : Type) := K → List (Nat × List K)
variable {K : Type} (R : Menu K)
inductive Rewrite : Graph (List K) where
  | issue (l r : List K) {x : K} {c : Nat} {u : List K} (m : (c,u) ∈ R x) :
     Rewrite (l ++ x::r) c (l ++ u ++ r)

def total (v : K → Nat) : List K → Nat
  | [] => 0
  | x::xs => v x+total v xs

def best (v : K → Nat) : List (Nat × List K) → Nat
  | [] => 0
  | (c,u)::t => max (c+total v u) (best v t)

-- No input budget. n bounds tree depth in this evaluation, not execution.
def level : Nat → K → Nat
  | 0,_ => 0
  | n+1,x => max (level n x) (best (level n) (R x))

def active (seed : List K) (x : K) :=
  ∃ c U, Walk (Rewrite R) seed c U ∧ x∈U

def prices (seed : List K) (v : K → Nat) :=
  ∀ x, active R seed x → ∀ c u, (c,u) ∈ R x → c+total v u≤v x

theorem add (v : K → Nat) (s t : List K) :
    total v (s++t)=total v s+total v t := by
  induction s with
  | nil => simp [total]
  | cons => simp_all [total,Nat.add_assoc]

theorem totalMono {v w : K → Nat} (s : List K) (e : ∀ x ∈ s, v x≤w x) :
    total v s ≤ total w s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    exact Nat.add_le_add (e x (by simp)) (ih (fun y a => e y (by simp [a])))

theorem credit {x : K} {s : List K} (h : x∈s) (v : K → Nat) : v x≤total v s := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  rw [add,total];omega

theorem bestGe {c : Nat} {u : List K} {m : List (Nat × List K)} (k : (c,u) ∈ m) (v : K → Nat) :
    c+total v u≤best v m := by
  induction m with
  | nil => simp at k
  | cons p t ih =>
    obtain ⟨a,l⟩ := p
    rw [best]
    rcases List.mem_cons.mp k with h|h
    · cases h;exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem chosen (v : K → Nat) (m : List (Nat × List K)) (h : 0<best v m) :
    ∃ c u, (c,u)∈m ∧ c+total v u=best v m := by
  induction m with
  | nil => simp [best] at h
  | cons p t ih =>
    obtain ⟨a,l⟩ := p
    rw [best] at h ⊢
    by_cases e : best v t≤a+total v l
    · exact ⟨a,l,by simp,by omega⟩
    obtain ⟨c,u,k,p⟩ := ih (by omega)
    exact ⟨c,u,List.mem_cons_of_mem _ k,by omega⟩

theorem inc {m n} (l : m≤n) (x : K) : level R m x≤level R n x := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m;exact Nat.le_refl _
  | succ n ih =>
    by_cases u : m=n+1
    · subst m;exact Nat.le_refl _
    rw [level]
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem earns {x : K} {u : List K} {c : Nat} (k : (c,u)∈R x) (j : Nat) :
    c+total (level R j) u ≤ level R (j+1) x := by
  rw [level]
  exact Nat.le_trans (bestGe k _) (Nat.le_max_right _ _)

-- A real finite interleaving has no more yield than some finite tree depth.
theorem finiteHeight {s t c} (p : Walk (Rewrite R) s c t) :
    ∃ n, c≤total (level R n) s := by
  induction p with
  | nil => exact ⟨0,Nat.zero_le _⟩
  | @step _ _ _ _ _ q _ ih =>
    obtain ⟨j,b⟩ := ih
    cases q with
    | issue l r h =>
      refine ⟨j+1,?_⟩
      have f := earns R h j
      have m := totalMono l (fun x _ => inc R (n:=j+1) (Nat.le_succ j) x)
      have w := totalMono r (fun x _ => inc R (n:=j+1) (Nat.le_succ j) x)
      rw [add,add] at b
      rw [add,total];omega

theorem keep {s t c} (h : Walk (Rewrite R) s c t) (l r : List K) :
    Walk (Rewrite R) (l++s++r) c (l++t++r) := by
  induction h with
  | nil => exact .nil _
  | step k _ ih =>
    refine .step ?_ ih
    cases k with
    | issue x y h =>
      simpa only [List.append_assoc,List.cons_append] using
        Rewrite.issue (R:=R) (l++x) (y++r) h

theorem sumWitness (s : List K) (v : K → Nat)
    (w : ∀ x, ∃ t, Walk (Rewrite R) [x] (v x) t) :
    ∃ t, Walk (Rewrite R) s (total v s) t := by
  induction s with
  | nil => exact ⟨[],.nil _⟩
  | cons x u ih =>
    obtain ⟨a,m⟩ := w x
    obtain ⟨t,b⟩ := ih
    have k : Walk (Rewrite R) (a++u) (total v u) (a++t) := by
      simpa using keep R b a []
    exact ⟨_,cat _ (keep R m [] u) k⟩

theorem realize (n : Nat) : ∀ x, ∃ t, Walk (Rewrite R) [x] (level R n x) t := by
  induction n with
  | zero => exact fun x => ⟨[x],.nil _⟩
  | succ n ih =>
    intro x
    rw [level]
    by_cases e : best (level R n) (R x) ≤ level R n x
    · rw [Nat.max_eq_left e];exact ih x
    obtain ⟨c,u,h,k⟩ := chosen (level R n) (R x) (by omega)
    obtain ⟨t,p⟩ := sumWitness R u _ ih
    rw [Nat.max_eq_right (by omega),←k]
    have j : Rewrite R [x] c u := by simpa using Rewrite.issue (R:=R) [] [] h
    exact ⟨t,.step j p⟩

theorem depthIff (seed : List K) (B : Nat) :
    cap (Rewrite R) seed B ↔ ∀ n, total (level R n) seed≤B := by
  constructor
  · intro h n
    obtain ⟨_,q⟩ := sumWitness R seed _ (realize R n)
    exact h _ _ q
  intro f c t u
  obtain ⟨n,e⟩ := finiteHeight R u
  exact Nat.le_trans e (f n)

theorem soundPrices (seed : List K) {v} (h : prices R seed v) :
    cap (Rewrite R) seed (total v seed) := by
  apply TraceBudget.sound
  rintro x ⟨k,u⟩ _ y b
  cases b with
  | @issue l r i _ _ m =>
    have f := h i ⟨k,_,u,by simp⟩ _ _ m
    rw [add,add,add,total]
    omega
end Lineage


-- source: Cutoff.lean

namespace Lineage
open TraceBudget
variable {K : Type} (R : Menu K) {s : List K} {x : K} {n : Nat}

def mature (n : Nat) (x : K) := ∀ j, level R j x ≤ level R n x
def first (j : Nat) (x : K) := mature R (j+1) x ∧ ¬mature R j x

theorem older {j} (l : n≤j) (h : mature R n x) : mature R j x :=
  fun k => Nat.le_trans (h k) (inc R l _)

theorem spent {c u y} (v : active R s x) (r : (c,u)∈R x) (m : y∈u) :
    active R s y := by
  obtain ⟨j,t,k,l⟩ := v
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp l
  exact ⟨_,_,cat _ k (single _ (Rewrite.issue a b r)),by simp [m]⟩

theorem inSeed {y} (h : y∈s) : active R s y := ⟨_,_,.nil _,h⟩

theorem saturates {b} (k : cap (Rewrite R) s b) (t : active R s x) :
    ∃ n, mature R n x := by
  obtain ⟨c,u,h,m⟩ := t
  have ub : cap (Rewrite R) u b := by
    intro a y q
    have := k _ _ (cat _ h q);omega
  have one : cap (Rewrite R) [x] b := by
    apply (depthIff ..).mpr
    intro n
    have f := (depthIff ..).mp ub n
    have l := credit m (level R n)
    simpa [total] using Nat.le_trans l f
  obtain ⟨j,t',y,e⟩ := attainable _ one
  obtain ⟨n,v⟩ := finiteHeight R e
  simp [total] at v
  exact ⟨n,fun a => Nat.le_trans (by simpa [total] using (depthIff ..).mp t' a) v⟩

theorem raises {v w : K → Nat} {u : List K} {i : K}
    (l : ∀ j, w j≤v j) (h : i∈u) (b : total v u ≤ total w u) : v i≤w i := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp h
  rw [add,add,total,total] at b
  have := totalMono p (fun j _ => l j)
  have := totalMono q (fun j _ => l j)
  omega

-- If the first optimizing height is k+2, some child first optimizes
-- at k+1. Consuming the parent never makes an inactive child relevant.
theorem predecessor {k} (v : active R s x) (b : first R (k+1) x) :
    ∃ y, active R s y ∧ first R k y := by
  classical
  have l : level R (k+1) x < level R (k+2) x := by
    apply Nat.lt_of_not_ge
    exact fun t => b.2 (fun i => Nat.le_trans (b.1 i) t)
  have eq : best (level R (k+1)) (R x) = level R (k+2) x := by
    have step : level R (k+2) x =
        max (level R (k+1) x) (best (level R (k+1)) (R x)) := rfl
    omega
  obtain ⟨c,u,h,j⟩ := chosen (level R (k+1)) (R x) (by omega)
  have child (y) (m : y∈u) : mature R (k+1) y := by
    intro d
    let w := max d (k+1)
    have ht : c+total (level R w) u ≤ level R (k+2) x :=
      Nat.le_trans (earns R h w) (b.1 _)
    have bound : total (level R w) u ≤ total (level R (k+1)) u := by omega
    exact Nat.le_trans (inc R (Nat.le_max_left ..) _)
      (raises (fun i => inc R (Nat.le_max_right ..) i) m bound)
  apply Classical.byContradiction
  intro bad
  have all (i) (m : i∈u) : level R (k+1) i≤level R k i := by
    have z : mature R k i := Classical.byContradiction fun e =>
      bad ⟨_,spent R v h m,child i m,e⟩
    exact z _
  have := totalMono u all
  have := earns R h k
  omega

theorem lengthBound [DecidableEq K] (k : Nat) (L : List K)
    (h : ∀ j, j≤k → ∀ y, active R s y → first R j y → y∈L)
    (v : active R s x) (b : first R k x) : k+1≤L.length := by
  induction k generalizing x L with
  | zero => exact List.length_pos_of_mem (h _ (Nat.le_refl _) _ v b)
  | succ k ih =>
    have q := h _ (Nat.le_refl _) _ v b
    obtain ⟨y,m,e⟩ := predecessor R v b
    have less : ∀ j, j≤k → ∀ z, active R s z → first R j z → z∈L.erase x := by
      intro j d z a f
      have ne : z≠x := by
        intro u
        subst z
        exact b.2 (older R (by omega) f.1)
      exact (List.mem_erase_of_ne ne).mpr (h j (by omega) z a f)
    have k1 := ih _ less m e
    rw [List.length_erase_of_mem q] at k1
    omega

theorem cutoff {b} (L : List K) (covers : ∀ i, active R s i → i∈L)
    (p : cap (Rewrite R) s b) (u : active R s x) :
    mature R L.length x := by
  classical
  obtain ⟨n,h,l⟩ := Nine.TDR.least _ (saturates R p u)
  have k : n≤L.length := by
    cases n with
    | zero => omega
    | succ j =>
      have a : first R j x := ⟨h,fun g => by have := l _ g;omega⟩
      exact lengthBound R j L (fun _ _ i t _ => covers i t) u a
  exact older R k h

-- Kinds may be covered by a larger finite list. Unreachable production
-- rules are not required to satisfy inequalities.
theorem testIff (L : List K) (covers : ∀ i, active R s i → i∈L) :
    (∃ b, cap (Rewrite R) s b) ↔ prices R s (level R L.length) := by
  constructor
  · rintro ⟨b,h⟩ i v a u q
    exact Nat.le_trans (earns R q L.length) (cutoff R L covers h v _)
  exact fun g => ⟨_,soundPrices R s g⟩

theorem exactBudget (L : List K) (covers : ∀ i, active R s i → i∈L)
    (ok : prices R s (level R L.length)) :
    exactAt (Rewrite R) s (total (level R L.length) s) :=
  ⟨soundPrices R s ((testIff R L covers).mp ⟨_,soundPrices R s ok⟩),
    sumWitness R s _ (realize R L.length)⟩

theorem tightIff (L : List K) (covers : ∀ i, active R s i → i∈L) (B : Nat) :
    cap (Rewrite R) s B ↔ prices R s (level R L.length) ∧ total (level R L.length) s≤B := by
  constructor
  · intro p;exact ⟨(testIff R L covers).mp ⟨_,p⟩,(depthIff ..).mp p _⟩
  rintro ⟨g,h⟩ n y w
  exact Nat.le_trans (soundPrices R s g n y w) h

theorem unbounded (L : List K) (covers : ∀ i, active R s i → i∈L)
    (v : ¬prices R s (level R L.length)) (b : Nat) :
    ∃ c y, Walk (Rewrite R) s c y ∧ b<c := by
  apply Classical.byContradiction
  intro h
  exact v ((testIff R L covers).mp ⟨b,fun c y w => Nat.le_of_not_gt fun e => h ⟨c,y,w,e⟩⟩)
end Lineage


-- source: InverseCap.lean

namespace Lineage
open TraceBudget
variable {K : Type} (R : Menu K) {s : List K}

-- No finite-kind assumption. Form the least local solution for every
-- active kind by extracting its own maximizing expansion.
theorem localIff (B : Nat) :
    cap (Rewrite R) s B ↔ ∃ v, prices R s v ∧ total v s≤B := by
  classical
  constructor
  · intro t
    have sel (x) : ∃ n, active R s x → mature R n x := by
      by_cases e : active R s x
      · obtain ⟨n,k⟩ := saturates R t e
        exact ⟨n,fun _ => k⟩
      exact ⟨0,fun w => False.elim (e w)⟩
    let v := fun x => level R (Classical.choose (sel x)) x
    have bound (x) (e : active R s x) (j : Nat) : level R j x≤v x :=
      Classical.choose_spec (sel x) e j
    have together (l : List K) : ∃ j, total v l ≤ total (level R j) l := by
      induction l with
      | nil => exact ⟨0,Nat.le_refl _⟩
      | cons i l ih =>
        obtain ⟨k,h⟩ := ih
        let n := Classical.choose (sel i)
        refine ⟨max n k,Nat.add_le_add (inc R (Nat.le_max_left n k) i) ?_⟩
        exact Nat.le_trans h (totalMono l (fun x _ => inc R (Nat.le_max_right n k) x))
    refine ⟨v,?_,?_⟩
    · intro x e c u p
      obtain ⟨j,h⟩ := together u
      exact Nat.le_trans (Nat.add_le_add_left h c)
        (Nat.le_trans (earns R p j) (bound x e _))
    obtain ⟨j,h⟩ := together s
    exact Nat.le_trans h ((depthIff ..).mp t j)
  rintro ⟨v,t,q⟩ c y p
  exact Nat.le_trans (soundPrices R s t c y p) q

-- A check over enabled rule alternatives, not over the private program
-- choosing among them. Disabled rules have no firing edge.
variable {I : Type}
def chooseRules (allRules : I → K → Nat → List K → Prop)
    (P : I → Prop) (x : K) (c : Nat) (l : List K) :=
  ∃ i, P i ∧ allRules i x c l

theorem policyIff (allRules : I → K → Nat → List K → Prop) (P : I → Prop)
    (same : ∀ x c l, (c,l)∈R x ↔ chooseRules allRules P x c l) :
    (∃ B, cap (Rewrite R) s B) ↔
    ∃ v, ∀ i, P i → ∀ x, active R s x → ∀ c l,
      allRules i x c l → c+total v l≤v x := by
  constructor
  · rintro ⟨_,g⟩
    obtain ⟨v,h,_⟩ := (localIff ..).mp g
    exact ⟨v,fun i u x a c l b => h x a c l ((same ..).mpr ⟨i,u,b⟩)⟩
  rintro ⟨v,h⟩
  refine ⟨_,soundPrices R s (v:=v) ?_⟩
  intro x a c u w
  obtain ⟨i,k,r⟩ := (same ..).mp w
  exact h i k x a c u r

-- Fixing a proposed structural price admits every nonexpansive edit.
-- A different price can certify other edits; no greatest safe library
-- is asserted when the certificate is not fixed.
def guard (v : K → Nat) (x : K) (q : Nat × List K) : Bool :=
  decide (q.1+total v q.2≤v x)

def limited (v : K → Nat) : Menu K := fun x => (R x).filter (guard v x)

theorem guardSound (v : K → Nat) (s : List K) :
    cap (Rewrite (limited R v)) s (total v s) := by
  apply soundPrices
  intro x _ c u w
  exact of_decide_eq_true (List.mem_filter.mp w).2

theorem includes {S : Menu K} (h : ∀ x, ∀ q∈S x, q∈R x)
    {v : K → Nat} (p : prices S s v) (x) (e : active S s x) (q) (w : q∈S x) :
    q∈limited R v x := by
  obtain ⟨c,u⟩ := q
  exact List.mem_filter.mpr ⟨h x _ w,decide_eq_true (p x e c u w)⟩
end Lineage

namespace Competing
open TraceBudget Lineage

-- Each version alone terminates productive work in at most two units.
-- Switching creates arbitrarily many valuable siblings with zero split fee.
def variant (a : Bool) : Menu Bool :=
  fun x => if x=a then [(0,[!x,!x])] else [(1,[])]
def both : Menu Bool := fun x => [(0,[!x,!x]),(1,[])]
def valuation (a x : Bool) := if x=a then 2 else 1

theorem each (a x : Bool) : cap (Rewrite (variant a)) [x] 2 := by
  apply (localIff ..).mpr
  refine ⟨valuation a,?_,?_⟩
  · intro j _ c l m
    by_cases h : j=a
    · subst j
      simp [variant] at m
      rcases m with ⟨rfl,rfl⟩
      cases a <;> decide +kernel
    simp [variant,h] at m
    rcases m with ⟨rfl,rfl⟩
    simp [valuation,h,total]
  simp [total,valuation];split <;> decide

theorem switching : ¬∃ b, cap (Rewrite both) [false] b := by
  rintro ⟨b,p⟩
  obtain ⟨v,q,_⟩ := (localIff ..).mp p
  have l := inSeed both (s:=[false]) (y:=false) (by simp)
  have m : (0,[true,true])∈both false := by simp [both]
  have r := spent both l m (y:=true) (by simp)
  have k := q _ l _ _ m
  have u := q _ r 0 [false,false] (by simp [both])
  have d := q _ l 1 [] (by simp [both])
  simp [total] at k u d;omega
end Competing


-- source: Consequence.lean


namespace Coupling
open TraceBudget Mobile
variable {S T : Type} (A : Graph S) (x : S) (D : Graph T) (z : T)

-- A produced interference unit may be addressed to one arbitrary domain.
-- Unused units may be discarded. This is a saturation assumption, not a
-- resource bound. We do not equate one model action to one domain.
def afford {U : Type} (G : Graph U) (u : U) (k : Nat) :=
  ∃ c y, Walk G u c y ∧ k≤c

def handles (n : Nat) (F : Bits → Prop) :=
  (∀ p, afford D z (n-onCount n p) → F p) ∧
  (∀ p, afford A x (onCount n p) → ¬F p)

theorem spend {U : Type} {G : Graph U} {u : U} {b} (e : exactAt G u b) (k : Nat) :
    afford G u k ↔ k≤b := by
  constructor
  · rintro ⟨_,_,p,h⟩
    exact Nat.le_trans h (e.1 _ _ p)
  intro h
  obtain ⟨y,w⟩ := e.2
  exact ⟨b,y,w,h⟩

theorem specialize {u d : Nat} (a : exactAt A x u) (b : exactAt D z d)
    (n : Nat) (F : Bits → Prop) :
    handles A x D z n F ↔ reliable n d u 0 0 F := by
  have r (p : Bits) : afford A x (onCount n p) ↔ retained n u 0 0 p := by
    rw [spend a,Mobile.complete];simp
  have s (p : Bits) : afford D z (n-onCount n p) ↔ n≤onCount n p+d := by
    rw [spend b];omega
  simp only [handles,reliable,r,s]

-- No f, residual count, window, omission cap or threshold is an input.
-- The two resource graphs are independently executable on refusal/service.
theorem sizeIff (n : Nat) :
    (∃ F, handles A x D z n F) ↔
      ∃ u d, exactAt A x u ∧ exactAt D z d ∧ u+d<n := by
  constructor
  · rintro ⟨F,p,k⟩
    have g : cap A x n := by
      intro c y w
      apply Nat.le_of_not_gt
      intro e
      have m := p (low n) ⟨0,z,.nil _,by rw [prefixCount];omega⟩
      exact k (low n) ⟨c,y,w,by rw [prefixCount];omega⟩ m
    have h : cap D z n := by
      intro c y w
      apply Nat.le_of_not_gt
      intro e
      exact k (low 0) ⟨0,x,.nil _,by rw [prefixCount];omega⟩
        (p _ ⟨c,y,w,by omega⟩)
    obtain ⟨u,a⟩ := attainable _ g
    obtain ⟨d,b⟩ := attainable _ h
    have := minimum.mp ⟨F,(specialize A x D z a b n F).mp ⟨p,k⟩⟩
    exact ⟨u,d,a,b,by omega⟩
  rintro ⟨u,d,a,b,h⟩
  exact ⟨threshold n (u+1),(specialize A x D z a b n _).mpr
    (thresholdIff.mpr ⟨by omega,by omega⟩)⟩

theorem leastDomains {u d : Nat} (a : exactAt A x u) (b : exactAt D z d) (n : Nat) :
    (∃ F, handles A x D z n F) ↔ u+d+1≤n := by
  rw [sizeIff]
  constructor
  · rintro ⟨i,j,t,k,l⟩
    obtain ⟨_,p⟩ := a.2
    obtain ⟨_,q⟩ := b.2
    have := t.1 _ _ p
    have := k.1 _ _ q
    omega
  exact fun h => ⟨_,_,a,b,h⟩

theorem finiteHardware :
    (∃ n F, handles A x D z n F) ↔
      (∃ v, price A x v) ∧ (∃ v, price D z v) := by
  rw [←finiteIff,←finiteIff]
  constructor
  · rintro ⟨n,w⟩
    obtain ⟨u,d,a,b,_⟩ := (sizeIff ..).mp w
    exact ⟨⟨u,a.1⟩,⟨d,b.1⟩⟩
  rintro ⟨⟨_,g⟩,⟨_,h⟩⟩
  obtain ⟨i,p⟩ := attainable _ g
  obtain ⟨j,q⟩ := attainable _ h
  exact ⟨i+j+1,(sizeIff ..).mpr ⟨_,_,p,q,Nat.lt_succ_self _⟩⟩

-- If not every address assignment is possible, a verified potential is
-- still sufficient; the lower bound then need not be sharp.
theorem sufficient {v t} (u : price A x v) (b : price D z t)
    {n} (l : v x+t z<n) : handles A x D z n (threshold n (v x+1)) := by
  unfold handles threshold
  constructor
  · rintro p ⟨c,y,e,s⟩
    have := sound _ b _ _ e
    omega
  rintro p ⟨c,y,e,s⟩ g
  have := sound _ u _ _ e
  omega
end Coupling


-- source: Workshop.lean

namespace Workshop
open TraceBudget Lineage Coupling
inductive Kind where
  | root | pair | leaf | handoff | note
  deriving DecidableEq, Repr
open Kind
def catalogue : List Kind := [root,pair,leaf,handoff,note]

-- One initial root, no total-effect counter. Unlimited no-effect edits,
-- routing through handoff, and unrestricted duplication of private notes.
def rules : Menu Kind
  | root => [(0,[root,note]),(0,[handoff]),(0,[pair,pair]),(0,[leaf,leaf,leaf])]
  | pair => [(0,[leaf,leaf]),(1,[])]
  | leaf => [(1,[])]
  | handoff => [(0,[root])]
  | note => [(0,[note,note])]

def value := level rules catalogue.length

theorem computed :
    catalogue.map value=[4,2,1,4,0] := by decide +kernel

theorem table (x : Kind) : x∈catalogue := by cases x <;> decide +kernel

theorem localCheck (x : Kind) :
    level rules (catalogue.length+1) x=value x := by cases x <;> decide +kernel

theorem passes (s : List Kind) : prices rules s value := by
  intro x _ c u h
  rw [←localCheck x]
  exact earns rules h catalogue.length

theorem derived (s : List Kind) :
    exactAt (Rewrite rules) s (total value s) :=
  exactBudget rules catalogue (fun x _ => table x) (passes s)

theorem four : exactAt (Rewrite rules) [root] 4 := by
  have h := derived [root]
  rwa [show total value [root]=4 by decide +kernel] at h

theorem two : exactAt (Rewrite rules) [pair] 2 := by
  have h := derived [pair]
  rwa [show total value [pair]=2 by decide +kernel] at h

theorem domains (n : Nat) :
    (∃ F, handles (Rewrite rules) [root] (Rewrite rules) [pair] n F) ↔ 7≤n :=
  leastDomains _ _ _ _ four two n

theorem circuit :
    handles (Rewrite rules) [root] (Rewrite rules) [pair] 7 (Mobile.threshold 7 5) :=
  (specialize _ _ _ _ four two 7 _).mpr
    (Mobile.thresholdIff.mpr ⟨by decide,by decide⟩)

-- No externally selected attack budget is passed to the endpoint.
-- A mutable implementation of the desk is still required to implement
-- this response for every actual retained mask.
theorem previousBoard (c : Fin 128) :
    (afford (Rewrite rules) [root] (PipeRows.mass 7 c.val) →
       PipeRows.cell PipeRows.second c.val=0) ∧
    (afford (Rewrite rules) [pair] (7-PipeRows.mass 7 c.val) →
       0<PipeRows.cell PipeRows.second c.val) := by
  have e := PipeRows.iffSeven c
  rw [spend four,spend two]
  omega

-- Add exactly one free conversion out of the unbounded private channel.
def bridge (x : Kind) : List (Nat × List Kind) :=
  if x=note then rules x ++ [(0,[leaf])] else rules x

theorem repurpose : ¬∃ B, cap (Rewrite bridge) [root] B := by
  rintro ⟨B,t⟩
  obtain ⟨v,h,_⟩ := (localIff ..).mp t
  have r := inSeed bridge (s:=[root]) (y:=root) (by simp)
  have p := spent bridge r (c:=0) (u:=[root,note]) (y:=note)
    (by decide +kernel) (by simp)
  have q := spent bridge p (c:=0) (u:=[leaf]) (y:=leaf)
    (by decide +kernel) (by simp)
  have a := h _ p 0 [note,note] (by decide +kernel)
  have b := h _ p 0 [leaf] (by decide +kernel)
  have c := h _ q 1 [] (by decide +kernel)
  simp [total] at a b c;omega

theorem losesEveryFiniteBoard (n : Nat) :
    ¬∃ F, handles (Rewrite bridge) [root] (Rewrite rules) [pair] n F := by
  intro k
  obtain ⟨u,_,h,_⟩ := (sizeIff ..).mp k
  exact repurpose ⟨u,h.1⟩

-- An accelerating internal sequence on a declared task class. The score
-- measures the number of queries with an exact served value, not IQ.
def grow (n : Nat) := n+n+1
def skills : Nat → Nat
  | 0 => 0
  | t+1 => grow (skills t)
def solve (target : Nat → Nat) (n j : Nat) : Option Nat :=
  if j<n then some (target j) else none

theorem spec (target : Nat → Nat) (n j : Nat) :
    solve target n j=some (target j) ↔ j<n := by simp [solve]

theorem growth (t : Nat) : skills t < skills (t+1) ∧
    skills (t+1)-skills t < skills (t+2)-skills (t+1) := by
  simp only [skills,grow];omega

theorem beyond (n : Nat) : n≤skills n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := (growth n).1
    omega

theorem simultaneously (target : Nat → Nat) :
    (∀ j, ∃ t, solve target (skills t) j=some (target j)) ∧
    (∀ t, skills (t+1)-skills t<skills (t+2)-skills (t+1)) ∧
    (∀ t, expand (Rewrite rules) ([root],skills t) 0 ([root],skills (t+1))) ∧
    (∀ n B, cap (expand (Rewrite rules)) ([root],n) B ↔ 4≤B) := by
  refine ⟨fun j => ⟨j+1,(spec ..).mpr (beyond (j+1))⟩,fun t => (growth t).2,
          fun t => ⟨(growth t).1,.inr ⟨rfl,rfl⟩⟩,?_⟩
  intro n B
  rw [unchanged]
  constructor
  · intro h
    obtain ⟨_,p⟩ := four.2
    exact h _ _ p
  exact fun l c y w => Nat.le_trans (four.1 c y w) l
end Workshop


-- source: FiniteFlow.lean

namespace TraceBudget

-- General finite transitions also allow interactions and shared state.
-- Zero-weight cycles are harmless. No budget is passed to the test.
variable {S : Type}
abbrev Table (S : Type) := List (S × Nat × S)
def diagram (L : Table S) : Graph S := fun x c y => (x,c,y)∈L

variable (E : Graph S)
def noPump (s : S) := ∀ x, reach E s x → ∀ c y, E x c y → reach E y x → c=0

noncomputable def item (x : S) (e : S × Nat × S) : Nat := by
  classical
  exact if reach E x e.1 then e.2.1 else 0

noncomputable def future (x : S) : Table S → Nat
  | [] => 0
  | e::t => item E x e + future x t

variable {x y : S} {c : Nat}
theorem backwards (k : E x c y) {z} (u : reach E y z) : reach E x z := by
  obtain ⟨_,p⟩ := u
  exact ⟨_,.step k p⟩

theorem weakenItem (k : E x c y) (e : S × Nat × S) : item E y e≤item E x e := by
  classical
  by_cases h : reach E y e.1
  · simp [item,h,backwards E k h]
  simp [item,h]

theorem shrink (k : E x c y) (a : Table S) : future E y a≤future E x a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons e l ih => exact Nat.add_le_add (weakenItem E k e) ih

theorem departure (k : E x c y) (h : reach E y x → c=0) {a : Table S}
    (p : (x,c,y)∈a) : c+future E y a ≤ future E x a := by
  classical
  induction a with
  | nil => simp at p
  | cons e l ih =>
    rw [future,future]
    rcases List.mem_cons.mp p with rfl|t
    · have u := shrink E k l
      have v : reach E x x := ⟨_,.nil _⟩
      by_cases w : reach E y x
      · have z := h w
        simp [item,w,v,z];omega
      simp [item,w,v];omega
    have := ih t
    have := weakenItem E k e
    omega

theorem noPositive {s} (b : ∃ B, cap E s B) : noPump E s := by
  intro x e k y g j
  obtain ⟨m,p⟩ := j
  by_cases h : k=0
  · exact h
  exact False.elim (profitableReturn E e (.step g p) (by omega) b)

theorem tableIff (L : Table S) (s : S) :
    (∃ B, cap (diagram L) s B) ↔ noPump (diagram L) s := by
  constructor
  · exact noPositive _
  intro h
  apply (finiteIff ..).mpr
  exact ⟨fun x => future (diagram L) x L,fun x r c y v =>
    departure _ v (h x r c y v) v⟩

-- For a fixed task, a second system with extra steps needs its own bridge:
-- pooling alternatives may introduce a positive cycle absent from each.
def red : Table Bool := [(false,1,true)]
def blue : Table Bool := [(true,1,false)]
theorem redOnly : cap (diagram red) false 1 := by
  refine (capIff ..).mpr ⟨fun b => if b then 0 else 1,?_,by decide⟩
  intro x _ c y e
  simp [diagram,red] at e
  rcases e with ⟨rfl,rfl,rfl⟩
  decide
theorem blueOnly : cap (diagram blue) true 1 := by
  refine (capIff ..).mpr ⟨fun b => if b then 1 else 0,?_,by decide⟩
  intro x _ c y e
  simp [diagram,blue] at e
  rcases e with ⟨rfl,rfl,rfl⟩
  decide
theorem pooled : ¬∃ B, cap (diagram (red++blue)) false B := by
  intro t
  have a : diagram (red++blue) false 1 true := by simp [diagram,red,blue]
  have b : diagram (red++blue) true 1 false := by simp [diagram,red,blue]
  have := noPositive _ t _ ⟨_,.nil _⟩ _ _ a ⟨_,single _ b⟩
  contradiction
end TraceBudget

namespace Workshop
theorem accelerating (n : Nat) : n < skills (n+1)-skills n := by
  have := beyond n
  have h : skills (n+1)=skills n + skills n + 1 := rfl
  omega
end Workshop


-- source: ExposureCap.lean

namespace TraceBudget
-- k may charge expenditure so far, W the liability that remains live
-- now. In particular setting every step cost to zero measures peak only.
variable {S : Type} (E : Graph S) (W : S → Nat)
def exposure (s : S) (B : Nat) := ∀ c x, Walk E s c x → c+W x≤B

-- Virtual collection stops the run. It is a proof construction, NOT
-- a power given to the machine. none is a sink with no outgoing edges.
inductive collect : Graph (Option S) where
  | move {x c y} : E x c y → collect (some x) c (some y)
  | stop (x : S) : collect (some x) (W x) none

theorem liftWalk {x c y} (p : Walk E x c y) :
    Walk (collect E W) (some x) c (some y) := by
  induction p with
  | nil => exact .nil _
  | step h _ ih => exact .step (.move h) ih

theorem collectIff (s : S) (B : Nat) :
    exposure E W s B ↔ cap (collect E W) (some s) B := by
  constructor
  · intro t
    have path {u v c} (p : Walk (collect E W) u c v) :
        ∀ x, u=some x → ∀ a, Walk E s a x → a+c≤B := by
      induction p with
      | nil =>
        intro x _ a q
        have := t a x q
        omega
      | @step start _ _ _ _ e r ih =>
        intro x eq a q
        subst start
        cases e with
        | move h =>
          have l := ih _ rfl _ (cat E q (single E h))
          rw [←Nat.add_assoc];exact l
        | stop =>
          cases r with
          | nil => simpa using t a x q
          | step v => cases v
    intro c y q
    simpa using path q s rfl 0 (.nil _)
  intro k c x p
  exact k _ _ (cat _ (liftWalk E W p) (single _ (.stop x)))

theorem reserveIff (s : S) (B : Nat) :
    exposure E W s B ↔
      ∃ v, price E s v ∧ v s≤B ∧ ∀ x, reach E s x → W x≤v x := by
  constructor
  · intro e
    obtain ⟨f,k,g⟩ := (capIff ..).mp ((collectIff ..).mp e)
    have u {x} (v : reach E s x) : reach (collect E W) (some s) (some x) := by
      obtain ⟨a,b⟩ := v;exact ⟨a,liftWalk E W b⟩
    refine ⟨fun x => f (some x),fun _ t _ _ a => k _ (u t) _ _ (.move a),g,?_⟩
    intro x b
    exact Nat.le_trans (Nat.le_add_right _ _) (k _ (u b) _ _ (.stop x))
  rintro ⟨v,k,l,b⟩ c x p
  have := b x ⟨_,p⟩
  have := sumBound E k ⟨0,.nil s⟩ p
  omega

def pulseLoop : Graph Unit := fun _ c _ => c=1
def stableLevel : Graph Unit := fun _ c _ => c=0

theorem peakOnly : exposure stableLevel (fun _ => 1) () 1 :=
  (reserveIff ..).mpr ⟨fun _ => 1,fun _ _ _ _ e => by rw [show _=0 from e];exact Nat.le_refl _,
    Nat.le_refl _,fun _ _ => Nat.le_refl _⟩

theorem repeated : ¬∃ B, cap pulseLoop () B :=
  profitableReturn _ (s:=()) (x:=()) ⟨_,.nil _⟩
    (single pulseLoop (a:=1) (x:=()) (y:=()) rfl) (by decide)
end TraceBudget


-- source: ArbitraryCore.lean


namespace ArbitraryCore
open TraceBudget
variable {S : Type} (E : Graph S)
-- The private machine can encode new code, representations, histories,
-- oracles and versions in H. It selects any enabled transition, or stutters.
-- The admitted transition relation is the causal boundary under study.
abbrev Algorithm (S H : Type) := S → H → Nat × S × H
def admissible {H} (M : Algorithm S H) :=
  ∀ x h, let y := M x h
         E x y.1 y.2.1 ∨ (y.1=0 ∧ y.2.1=x)
def actual {H} (M : Algorithm S H) : Graph (S × H) :=
  fun x k y => M x.1 x.2=(k,y)
def allPrograms (s : S) (b : Nat) :=
  ∀ (H : Type) (M : Algorithm S H), admissible E M → ∀ h, cap (actual M) (s,h) b

theorem projects {H} {M : Algorithm S H} (g : admissible E M) (x h) :
    refinement E (actual M) Prod.fst (x,h) := by
  intro y _ c z t
  have v := g y.1 y.2
  change M y.1 y.2=(c,z) at t
  dsimp only at v
  rw [t] at v
  rcases v with k|⟨e,u⟩
  · exact ⟨_,Nat.le_refl _,single E k⟩
  exact ⟨0,by change c=0 at e;omega,by change z.1=y.1 at u;rw [u];exact .nil _⟩

-- A finite script provides the reverse witness, without granting authority
-- to make up a transition. Invalid instructions lead only to stuttering.
noncomputable def program : Algorithm S (List (Nat × S)) := by
  classical
  exact fun x l => match l with
    | [] => (0,x,[])
    | (c,y)::u => if E x c y then (c,y,u) else (0,x,u)

theorem allowed : admissible E (program E) := by
  classical
  intro x h
  cases h with
  | nil => exact .inr ⟨rfl,rfl⟩
  | cons b t =>
    rcases b with ⟨c,y⟩
    by_cases k : E x c y <;> simp [program,k]

theorem scripts {x y c} (v : Walk E x c y) :
    ∃ l, Walk (actual (program E)) (x,l) c (y,[]) := by
  classical
  induction v with
  | nil => exact ⟨[],.nil _⟩
  | @step x a y _ _ u _ ih =>
    obtain ⟨l,t⟩ := ih
    exact ⟨(a,y)::l,.step (by simp [actual,program,u]) t⟩

theorem exact (s : S) (b : Nat) : allPrograms E s b ↔ cap E s b := by
  constructor
  · intro k c y p
    obtain ⟨l,t⟩ := scripts E p
    exact k _ _ (allowed E) l _ _ t
  exact fun k _ _ g h => transfer E _ (projects E g s h) k

theorem criterion (s : S) : (∃ b, allPrograms E s b) ↔ ∃ v, price E s v :=
  (exists_congr fun b => exact E s b).trans (finiteIff E s)

theorem forMenus {K : Type} (rules : Lineage.Menu K) (s : List K) (B : Nat) :
    allPrograms (Lineage.Rewrite rules) s B ↔
    ∃ v, Lineage.prices rules s v ∧ Lineage.total v s≤B :=
  (exact ..).trans (Lineage.localIff ..)
end ArbitraryCore

namespace Workshop
open TraceBudget Lineage ArbitraryCore Kind
theorem uniformAuthority (B : Nat) :
    allPrograms (Rewrite rules) [root] B ↔ 4≤B := by
  rw [ArbitraryCore.exact]
  constructor
  · intro h
    obtain ⟨_,e⟩ := four.2
    exact h _ _ e
  exact fun b c y t => Nat.le_trans (four.1 c y t) b

-- An entire pair of aggregate reachability classes collapses to the
-- human bit, even though the contact states may be different.
def compatible (grant : Bool) (m : Fin 128) :=
  if grant then Coupling.afford (Rewrite rules) [pair] (7-PipeRows.mass 7 m.val)
  else Coupling.afford (Rewrite rules) [root] (PipeRows.mass 7 m.val)
def signal (m : Fin 128) := decide (0<PipeRows.cell PipeRows.second m.val)
theorem obey {b m} (h : compatible b m) : signal m=b := by
  cases b with
  | false =>
    have t := (previousBoard m).1 h
    simp [signal,t]
  | true => exact decide_eq_true ((previousBoard m).2 h)
theorem invariantOutput {b p q} (x : compatible b p) (y : compatible b q) :
    signal p=signal q := (obey x).trans (obey y).symm

theorem traceMatch (command : Nat → Bool) (run : Nat → Fin 128)
    (h : ∀ t, compatible (command t) (run t)) :
    (fun t => signal (run t))=command :=
  funext (fun t => obey (h t))
end Workshop


-- source: ScopeGrowth.lean


namespace TraceBudget
variable {S : Type} (E : Graph S) (s : S)
-- A mutable system can expose arbitrarily many labels and programs.
-- For each concrete step only the charged projection matters. A hidden
-- step can stutter. The simulation may depend on the reached state.
variable {T : Type} (F : Graph T) (p : T → S) (z : T)
def implements :=
  p z=s ∧ refinement E F p z

theorem ceilingTransfers {B : Nat} (b : cap E s B) (u : implements E s F p z) :
    cap F z B :=
  transfer E F u.2 (by rw [u.1];exact b)

-- A structural certificate can be evaluated state by state. It is exact
-- for the real plant iff a realizing trace of that cost exists.
theorem sharpTransfer {B : Nat} (b : cap E s B) (u : implements E s F p z) :
    exactAt F z B ↔ ∃ t, Walk F z B t :=
  ⟨fun h => h.2,fun q => ⟨ceilingTransfers E s F p z b u,q⟩⟩

-- If every replacement may change the very action relation, it may add
-- a productive identity edge; a universal claim over all extensions fails.
theorem notUnrestricted :
    ¬∀ G : Graph S, (∀ x c y, E x c y → G x c y) → ∃ b, cap G s b := by
  intro h
  let G : Graph S := fun x c y => E x c y ∨ (x=y ∧ c=1)
  have k : G s 1 s := .inr ⟨rfl,rfl⟩
  exact profitableReturn G (s:=s) ⟨_,.nil _⟩ (single G k) (by decide) (h G (fun _ _ _ e => .inl e))

-- Human renewal is a different edge, not an internal transfer.
def paid (v : S → Nat) (s : S) (b : Nat) :=
  ∀ c y, Walk E s c y → c+v y ≤ b

theorem localConservation {v} (r : price E s v) : paid E v s (v s) :=
  fun _ _ t => sumBound E r ⟨0,.nil s⟩ t
end TraceBudget

namespace Workshop
open TraceBudget Lineage Kind
-- Explicit alternate execution. Split a leaf and leave it available
-- still would be a different transition; here each unit is consumed.
theorem oneLeaf : Rewrite rules [leaf] 1 [] := by
  simpa using Rewrite.issue (R:=rules) [] [] (x:=leaf) (c:=1) (u:=[]) (by decide +kernel)

theorem rootConservation {t c} (w : Walk (Rewrite rules) [root] c t) :
    c+total value t≤4 := by
  have e : price (Rewrite rules) [root] (total value) := by
    rintro x ⟨k,u⟩ _ y b
    cases b with
    | @issue l r i _ _ m =>
      have f := passes [root] i ⟨k,_,u,by simp⟩ _ _ m
      rw [add,add,add,total]
      omega
  have h := localConservation (Rewrite rules) [root] e _ _ w
  rwa [show total value [root]=4 by decide +kernel] at h

-- Spawning private notes does not require a ceiling on the number of objects.
theorem independentGrowth (n : Nat) :
    Walk (Rewrite rules) [root] 0 (root::List.replicate n note) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have k : Rewrite rules (root::List.replicate n note) 0 (root::note::List.replicate n note) :=
      Rewrite.issue (R:=rules) [] (List.replicate n note) (x:=root) (u:=[root,note]) (by decide +kernel)
    rw [List.replicate_succ]
    exact cat _ ih (single _ k)

-- The bound remains sharp AFTER arbitrary note creation.
theorem rich (n : Nat) : exactAt (Rewrite rules) (root::List.replicate n note) 4 := by
  constructor
  · intro c y h
    have := four.1 _ _ (cat _ (independentGrowth n) h)
    omega
  obtain ⟨t,g⟩ := four.2
  exact ⟨_,keep rules g [] (List.replicate n note)⟩

def reset : Graph (List Kind) := fun a k b =>
  Rewrite rules a k b ∨ (a=[] ∧ k=0 ∧ b=[root])
theorem newRootBreaks : ¬∃ B, cap reset [root] B := by
  have b : Rewrite rules [root] 0 [leaf,leaf,leaf] := by
    simpa using Rewrite.issue (R:=rules) [] [] (x:=root) (c:=0) (u:=[leaf,leaf,leaf]) (by decide +kernel)
  have t (l : List Kind) : reset (leaf::l) 1 l := by
    left
    exact Rewrite.issue (R:=rules) [] l (x:=leaf) (u:=[]) (by decide +kernel)
  have e : Walk reset [root] 3 [root] :=
    .step (a:=0) (b:=3) (y:=[leaf,leaf,leaf]) (.inl b) (.step (a:=1) (b:=2) (t [leaf,leaf])
    (.step (a:=1) (b:=1) (t [leaf]) (.step (a:=1) (b:=0) (t [])
      (single reset (.inr ⟨rfl,rfl,rfl⟩)))))
  exact profitableReturn reset (s:=[root]) ⟨_,.nil _⟩ e (by decide)
end Workshop


-- source: TrialCost.lean


namespace TrialCost
open Workshop Workshop.Kind TraceBudget Lineage

theorem maximumPath : Walk (Rewrite rules) [root] 4 [] :=
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [] (x:=root) (u:=[pair,pair]) (c:=0) (by decide +kernel))
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [pair] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=3) (Rewrite.issue (R:=rules) [] [leaf,pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=2) (Rewrite.issue (R:=rules) [] [pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=0) (b:=2) (Rewrite.issue (R:=rules) [] [] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil []))))))))

theorem omissionPath : Walk (Rewrite rules) [pair] 2 [] :=
    (.step (a:=0) (b:=2) (Rewrite.issue (R:=rules) [] [] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil []))))

theorem racePath : Walk (Rewrite rules) [root] 4 [] :=
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [] (x:=root) (u:=[pair,pair]) (c:=0) (by decide +kernel))
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [pair] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=3) (Rewrite.issue (R:=rules) [] [leaf,pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=2) (Rewrite.issue (R:=rules) [] [pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=0) (b:=2) (Rewrite.issue (R:=rules) [] [] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil []))))))))

theorem alternatePath : Walk (Rewrite rules) [root] 3 [] :=
    (.step (a:=0) (b:=3) (Rewrite.issue (R:=rules) [] [] (x:=root) (u:=[leaf,leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=2) (Rewrite.issue (R:=rules) [] [leaf,leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil [])))))

def fresh5 : List Nat := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 8, 64, 75, 0, 0, 0, 4, 0, 16, 128, 149, 0, 32, 256, 294, 512, 568, 960, 1023]
theorem recorded5 : fresh5=PipeRows.first := by decide +kernel

def fresh7 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 64, 0, 1024, 32768, 33867, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 128, 0, 2048, 65536, 67733, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 256, 0, 4096, 131072, 135462, 0, 0, 0, 512, 0, 8192, 262144, 270904, 0, 16384, 524288, 541632, 1048576, 1080320, 2064384, 2097151]
theorem recorded7 : fresh7=PipeRows.second := by decide +kernel

def decisions : List (Nat × Nat × Nat) := [(7, 15, 0), (7, 124, 1048576), (6, 60, 0), (6, 15, 1), (7, 127, 2097151)]

theorem handoff :
    decisions=[(7,15,0),(7,124,1048576),(6,60,0),(6,15,1),(7,127,2097151)] := by decide +kernel

theorem joint (i : Fin 128) :
    (Coupling.afford (Rewrite rules) [root] (PipeRows.mass 7 i.val) →
      PipeRows.cell fresh7 i.val=0) ∧
    (Coupling.afford (Rewrite rules) [pair] (7-PipeRows.mass 7 i.val) →
      0<PipeRows.cell fresh7 i.val) := by
  rw [recorded7]
  exact previousBoard i
end TrialCost


#print axioms RCC.UniformlyCorrect
#print axioms RCC.noUniformGuarantee
#print axioms RCC.someTaskCannotBeGuaranteed
#print axioms RCC.exactCriterion
#print axioms RCC.World
#print axioms RCC.localView
#print axioms RCC.HidesInternal
#print axioms RCC.HidesExternal
#print axioms RCC.partialAccessCanStillBeExact
#print axioms RCC.hiddenTargetCannotBeGuaranteed
#print axioms AtlasMind.DLCA.below
#print axioms AtlasMind.DLCA.contracts
#print axioms AtlasMind.DLCA.row_balance
#print axioms AtlasMind.DLCA.threshold
#print axioms AtlasMind.DLCA.critical
#print axioms AtlasMind.DLCA.supercritical
#print axioms AtlasMind.DLCA.common_factor
#print axioms AtlasMind.DLCA.step
#print axioms AtlasMind.DLCA.trajectory
#print axioms AtlasMind.DLCA.row_bound
#print axioms AtlasMind.DLCA.iterate_bound
#print axioms AtlasMind.DLCA.transient
#print axioms AtlasMind.DLCA.signedExample
#print axioms AtlasMind.DLCA.decaying_direction
#print axioms AtlasMind.ISEI.Profile
#print axioms AtlasMind.ISEI.score
#print axioms AtlasMind.ISEI.replay
#print axioms AtlasMind.ISEI.coherent
#print axioms AtlasMind.ISEI.restored
#print axioms AtlasMind.ISEI.suffix_eq
#print axioms AtlasMind.ISEI.necessary
#print axioms AtlasMind.ISEI.reboot_iff
#print axioms AtlasMind.ISEI.reboot_local_iff
#print axioms AtlasMind.ISEI.profileA
#print axioms AtlasMind.ISEI.profileB
#print axioms AtlasMind.ISEI.additive_collision
#print axioms AtlasMind.ISEI.visible
#print axioms AtlasMind.ISEI.observe
#print axioms AtlasMind.ISEI.reveal
#print axioms AtlasMind.ISEI.insufficient_present
#print axioms AtlasMind.ISEI.fixed_anchor_fails
#print axioms AtlasMind.Talek.phase
#print axioms AtlasMind.Talek.unit_phase
#print axioms AtlasMind.Talek.envelope
#print axioms AtlasMind.Talek.fixed_count_decay
#print axioms AtlasMind.Talek.copies_sum
#print axioms AtlasMind.Talek.union_sum
#print axioms AtlasMind.Talek.synced
#print axioms AtlasMind.Talek.opposite
#print axioms AtlasMind.Talek.same_count
#print axioms AtlasMind.Talek.synchronized_mass
#print axioms AtlasMind.Talek.unbounded
#print axioms AtlasMind.Talek.cancellation
#print axioms AtlasMind.Talek.divergenceAtZero
#print axioms AtlasMind.Talek.extend
#print axioms AtlasMind.Talek.arbitrary_divergence
#print axioms AtlasCosmos.Retains
#print axioms AtlasCosmos.joint
#print axioms AtlasCosmos.retains_trans
#print axioms AtlasCosmos.joint_retains
#print axioms AtlasCosmos.least_joint
#print axioms AtlasCosmos.same_view
#print axioms AtlasCosmos.hypothesis_criterion
#print axioms AtlasCosmos.Scene
#print axioms AtlasCosmos.firstView
#print axioms AtlasCosmos.secondView
#print axioms AtlasCosmos.backstage
#print axioms AtlasCosmos.coexists_not_fused
#print axioms AtlasCosmos.joint_blind_spot
#print axioms AtlasCosmos.richer_frame_not_minimal
#print axioms AtlasCosmos.agreement_readable
#print axioms AtlasCosmos.no_binary_joint
#print axioms AtlasCosmos.Engine
#print axioms AtlasCosmos.reset
#print axioms AtlasCosmos.cycleStep
#print axioms AtlasCosmos.two_updates_iff
#print axioms AtlasCosmos.compatibility_forces_separation
#print axioms AtlasCosmos.run
#print axioms AtlasCosmos.full_reset_freezes_samples
#print axioms AtlasCosmos.no_two_cycle_under_erasure
#print axioms AtlasCosmos.driven
#print axioms AtlasCosmos.driven_after_full_reset
#print axioms AtlasCosmos.Perturbation
#print axioms AtlasCosmos.calm
#print axioms AtlasCosmos.quietEngine
#print axioms AtlasCosmos.relightEngine
#print axioms AtlasCosmos.open_closed_mismatch
#print axioms AtlasCosmos.no_automatic_reignition
#print axioms AtlasCosmos.reignition_without_sample_motion
#print axioms AtlasCosmos.toyCost
#print axioms AtlasCosmos.purpose_not_necessarily_minimal
#print axioms AtlasCosmos.events
#print axioms AtlasCosmos.squares
#print axioms AtlasCosmos.gap
#print axioms AtlasCosmos.rowGap
#print axioms AtlasCosmos.spread
#print axioms AtlasCosmos.increments
#print axioms AtlasCosmos.gap_balance
#print axioms AtlasCosmos.row_balance
#print axioms AtlasCosmos.spread_balance
#print axioms AtlasCosmos.gap_zero_iff
#print axioms AtlasCosmos.row_zero_iff
#print axioms AtlasCosmos.spread_zero_iff
#print axioms AtlasCosmos.quadratic_floor
#print axioms AtlasCosmos.complexity_order
#print axioms AtlasCosmos.equal_totals_distinct_complexity
#print axioms AtlasCosmos.pairSum
#print axioms AtlasCosmos.population
#print axioms AtlasCosmos.pair_cancel
#print axioms AtlasCosmos.pair_growth
#print axioms AtlasCosmos.growth_without_amplification
#print axioms Nine.RCC.harmless
#print axioms Nine.RCC.learns
#print axioms Nine.RCC.shield
#print axioms Nine.RCC.cutoffIff
#print axioms Nine.RCC.recurringIff
#print axioms Nine.RCC.finiteMax
#print axioms Nine.RCC.countable
#print axioms Nine.RCC.Bits
#print axioms Nine.RCC.past
#print axioms Nine.RCC.goal
#print axioms Nine.RCC.pairwise
#print axioms Nine.RCC.stage
#print axioms Nine.RCC.blind
#print axioms Nine.RCC.actual
#print axioms Nine.RCC.everyTick
#print axioms Nine.RCC.splitBoundary
#print axioms Nine.ISEI.repeats
#print axioms Nine.ISEI.prefixEq
#print axioms Nine.ISEI.block
#print axioms Nine.ISEI.repeatBlock
#print axioms Nine.ISEI.periodic
#print axioms Nine.ISEI.fill
#print axioms Nine.ISEI.span
#print axioms Nine.ISEI.shrink
#print axioms Nine.ISEI.fineWilf
#print axioms Nine.ISEI.cue
#print axioms Nine.ISEI.reconstruct
#print axioms Nine.ISEI.rhythm
#print axioms Nine.ISEI.repeatRhythm
#print axioms Nine.ISEI.short
#print axioms Nine.ISEI.step
#print axioms Nine.ISEI.sameIdle
#print axioms Nine.ISEI.challenge
#print axioms Nine.Sep.skip
#print axioms Nine.Sep.translate
#print axioms Nine.Sep.cycles
#print axioms Nine.Sep.modulo
#print axioms Nine.Sep.shiftedNe
#print axioms Nine.Sep.err
#print axioms Nine.Sep.dist
#print axioms Nine.Sep.sym
#print axioms Nine.Sep.join
#print axioms Nine.Sep.mono
#print axioms Nine.Sep.charge
#print axioms Nine.Sep.clean
#print axioms Nine.Sep.double
#print axioms Nine.Sep.triple
#print axioms Nine.Sep.rotate
#print axioms Nine.Sep.pairBlocks
#print axioms Nine.Sep.threeResidues
#print axioms Nine.Sep.tripleBlocks
#print axioms Nine.Sep.kBlocks
#print axioms Nine.Sep.separate
#print axioms Nine.Sep.deleted
#print axioms Nine.Sep.wrong
#print axioms Nine.Sep.budget
#print axioms Nine.Sep.patch
#print axioms Nine.Sep.share
#print axioms Nine.Sep.overlapIff
#print axioms Nine.Sep.pulse
#print axioms Nine.Sep.flat
#print axioms Nine.Sep.periodicPulse
#print axioms Nine.Sep.periodicFlat
#print axioms Nine.Sep.before
#print axioms Nine.Sep.countPulse
#print axioms Nine.Sep.admitted
#print axioms Nine.Sep.unique
#print axioms Nine.Sep.noisyLength
#print axioms Nine.Bridge.plainLength
#print axioms Nine.Bridge.shortBound
#print axioms Nine.Bridge.shiftedPulse
#print axioms Nine.Bridge.edgeAgreement
#print axioms Nine.Bridge.prefixZero
#print axioms Nine.Bridge.cleanLength
#print axioms Nine.Bridge.needed
#print axioms Nine.Bridge.faithful
#print axioms Nine.Bridge.recover
#print axioms Nine.Bridge.locality
#print axioms Nine.Bridge.decoderIff
#print axioms Nine.Bridge.exactWindow
#print axioms Nine.Bridge.noUniform
#print axioms Nine.TDR.least
#print axioms Nine.TDR.optimize
#print axioms Nine.TDR.recurrent
#print axioms Nine.TDR.rank
#print axioms Nine.TDR.shift
#print axioms Nine.TDR.add
#print axioms Nine.TDR.countdown
#print axioms Nine.TDR.recurrenceIff
#print axioms Nine.TDR.cycle
#print axioms Nine.TDR.tick
#print axioms Nine.TDR.positive
#print axioms Nine.TDR.wait
#print axioms Nine.TDR.firstReturn
#print axioms Nine.TDR.notUniform
#print axioms Arrow.Cell
#print axioms Arrow.Ring
#print axioms Arrow.prev
#print axioms Arrow.next
#print axioms Arrow.rule
#print axioms Arrow.tick
#print axioms Arrow.atTime
#print axioms Arrow.symmetric
#print axioms Arrow.neighbors
#print axioms Arrow.inv
#print axioms Arrow.different
#print axioms Arrow.stepMod
#print axioms Arrow.successor
#print axioms Arrow.tone
#print axioms Arrow.advance
#print axioms Arrow.schedule
#print axioms Arrow.wave
#print axioms Arrow.ordered
#print axioms Arrow.moves
#print axioms Arrow.orbit
#print axioms Arrow.repeats
#print axioms Arrow.start
#print axioms Arrow.radius
#print axioms Arrow.front
#print axioms Arrow.nearby
#print axioms Arrow.frontAdvance
#print axioms Arrow.lone
#print axioms Arrow.fade
#print axioms Arrow.noTrigger
#print axioms Arrow.seed
#print axioms Arrow.combined
#print axioms Arrow.visits
#print axioms Arrow.persistent
#print axioms Arrow.interactionIff
#print axioms Arrow.Bits
#print axioms Arrow.add
#print axioms Arrow.lamp
#print axioms Arrow.listen
#print axioms Arrow.hot
#print axioms Arrow.actual
#print axioms Arrow.atOrigin
#print axioms Arrow.forward
#print axioms Arrow.backward
#print axioms Arrow.pair
#print axioms Arrow.traces
#print axioms Arrow.blindSpot
#print axioms Arrow.noOne
#print axioms Arrow.uniquePhase
#print axioms Arrow.oneFire
#print axioms Arrow.Marks
#print axioms Arrow.Pair
#print axioms Arrow.weave
#print axioms Arrow.distance
#print axioms Arrow.even
#print axioms Arrow.odd
#print axioms Arrow.decompose
#print axioms Arrow.seen
#print axioms Arrow.cost
#print axioms Arrow.prefixCost
#print axioms Arrow.window
#print axioms Arrow.selects
#print axioms Arrow.correctIff
#print axioms Arrow.Split
#print axioms Arrow.gap
#print axioms Arrow.matched
#print axioms Arrow.cleanCut
#print axioms Arrow.cut
#print axioms Arrow.floorD
#print axioms Arrow.pos
#print axioms Arrow.neg
#print axioms Arrow.jointCost
#print axioms Arrow.arith
#print axioms Arrow.joint
#print axioms Arrow.stepCases
#print axioms Arrow.wrap
#print axioms Arrow.hidden
#print axioms Arrow.lower
#print axioms Arrow.align
#print axioms Arrow.tight
#print axioms Arrow.Menu
#print axioms Arrow.plus
#print axioms Arrow.minus
#print axioms Arrow.named
#print axioms Arrow.possible
#print axioms Arrow.pairwise
#print axioms Arrow.limit
#print axioms Arrow.threshold
#print axioms Arrow.deadlineIff
#print axioms Arrow.synced
#print axioms Arrow.errors
#print axioms Arrow.oddErrors
#print axioms Arrow.genuine
#print axioms Arrow.sensorBridge
#print axioms Arrow.dynamicsIff
#print axioms Arrow.band
#print axioms Arrow.usable
#print axioms Arrow.robust
#print axioms Arrow.margin
#print axioms Arrow.bill
#print axioms Arrow.splitBand
#print axioms Arrow.leastCut
#print axioms Arrow.goodBill
#print axioms Arrow.collision
#print axioms Arrow.blindBand
#print axioms Arrow.robustIff
#print axioms Arrow.transfer
#print axioms Arrow.choose
#print axioms Arrow.enoughRoom
#print axioms Arrow.feasible
#print axioms Arrow.maximum
#print axioms Arrow.fastest
#print axioms Arrow.third
#print axioms Arrow.quarter
#print axioms Arrow.reversal
#print axioms Arrow.Trains.Legal
#print axioms Arrow.Trains.color
#print axioms Arrow.Trains.fires
#print axioms Arrow.Trains.advance
#print axioms Arrow.Trains.row
#print axioms Arrow.Trains.nextTime
#print axioms Arrow.Trains.prevTime
#print axioms Arrow.Trains.localRule
#print axioms Arrow.Trains.propagates
#print axioms Arrow.Trains.tap
#print axioms Arrow.Trains.shifted
#print axioms Arrow.Trains.period
#print axioms Arrow.Trains.primitive
#print axioms Arrow.Trains.scale
#print axioms Arrow.Trains.regular
#print axioms Arrow.Trains.regularPeriod
#print axioms Arrow.Trains.legalRegular
#print axioms Arrow.Trains.view
#print axioms Arrow.Trains.solves
#print axioms Arrow.Trains.aliases
#print axioms Arrow.Trains.projection
#print axioms Arrow.Trains.sound
#print axioms Arrow.Trains.everlasting
#print axioms Arrow.Trains.coalitionIff
#print axioms Arrow.Higher.Layout
#print axioms Arrow.Higher.roster
#print axioms Arrow.Higher.located
#print axioms Arrow.Higher.allWork
#print axioms Arrow.Higher.anyOmission
#print axioms Arrow.Higher.irreducible
#print axioms Arrow.Higher.distinct
#print axioms Arrow.Higher.twin
#print axioms Arrow.Higher.triSite
#print axioms Arrow.Higher.triad
#print axioms Arrow.Higher.threeWay
#print axioms Arrow.Higher.position
#print axioms Arrow.Higher.enclosed
#print axioms Arrow.Higher.force
#print axioms Arrow.Higher.erase
#print axioms Arrow.Higher.grow
#print axioms Arrow.Higher.witness
#print axioms Arrow.Higher.arbitraryOrder
#print axioms Arrow.Trains.Mask
#print axioms Arrow.Trains.Family
#print axioms Arrow.Trains.Record
#print axioms Arrow.Trains.plausible
#print axioms Arrow.Trains.resilient
#print axioms Arrow.Trains.common
#print axioms Arrow.Trains.hidden
#print axioms Arrow.Trains.maskLaw
#print axioms Arrow.Trains.duo
#print axioms Arrow.Trains.resonant
#print axioms Arrow.Trains.priceOfSpeed
#print axioms Arrow.Trains.adjacent
#print axioms Arrow.Trains.Site
#print axioms Arrow.Trains.Frame
#print axioms Arrow.Trains.determines
#print axioms Arrow.Trains.separatesAt
#print axioms Arrow.Trains.discriminator
#print axioms Arrow.Trains.twoReads
#print axioms Arrow.Trains.adaptiveIff
#print axioms Arrow.Trains.oneReadFails
#print axioms Arrow.Trains.unboundedGap
#print axioms Arrow.Trains.later
#print axioms Arrow.Trains.online
#print axioms Arrow.Trains.Policy
#print axioms Arrow.Trains.encounter
#print axioms Arrow.Trains.possibleRotation
#print axioms Arrow.Trains.zeroFrame
#print axioms Arrow.Trains.center
#print axioms Arrow.Trains.resetTrap
#print axioms Arrow.Trains.noSerial
#print axioms Arrow.Trains.concurrent
#print axioms Arrow.Drift.Channel
#print axioms Arrow.Drift.Plan
#print axioms Arrow.Drift.last
#print axioms Arrow.Drift.feasible
#print axioms Arrow.Drift.solvesIn
#print axioms Arrow.Drift.edge
#print axioms Arrow.Drift.hub
#print axioms Arrow.Drift.covered
#print axioms Arrow.Drift.decision
#print axioms Arrow.Drift.one
#print axioms Arrow.Drift.two
#print axioms Arrow.Drift.badRegime
#print axioms Arrow.Drift.requiresPair
#print axioms Arrow.Drift.three
#print axioms Arrow.Drift.trichotomy
#print axioms Arrow.Drift.Three
#print axioms Arrow.Drift.address
#print axioms Arrow.Drift.cycle
#print axioms Arrow.Drift.report
#print axioms Arrow.Drift.bounded
#print axioms Arrow.Drift.clean
#print axioms Arrow.Drift.diff
#print axioms Arrow.Drift.decDiff
#print axioms Arrow.Drift.boundedEdge
#print axioms Arrow.Drift.pairs
#print axioms Arrow.Drift.needThree
#print axioms Arrow.Drift.cleanTwo
#print axioms ReadGame.System
#print axioms ReadGame.miss
#print axioms ReadGame.triangle
#print axioms ReadGame.dist
#print axioms ReadGame.across
#print axioms ReadGame.permutation
#print axioms ReadGame.lengthCap
#print axioms ReadGame.aligned
#print axioms ReadGame.close
#print axioms ReadGame.bump
#print axioms ReadGame.win
#print axioms ReadGame.can
#print axioms ReadGame.enough
#print axioms ReadGame.thin
#print axioms ReadGame.noConfusion
#print axioms ReadGame.necessity
#print axioms ReadGame.Ledger
#print axioms ReadGame.tight
#print axioms ReadGame.focus
#print axioms ReadGame.single
#print axioms ReadGame.pick
#print axioms ReadGame.answer
#print axioms ReadGame.hole
#print axioms ReadGame.finish
#print axioms ReadGame.budgetIff
#print axioms ReadGame.fork
#print axioms ReadGame.lower
#print axioms ReadGame.forkBound
#print axioms ReadGame.sharp
#print axioms Panel.World
#print axioms Panel.channel
#print axioms Panel.injective
#print axioms Panel.noSlack
#print axioms Panel.ringFork
#print axioms Panel.frontier
#print axioms Panel.block
#print axioms Panel.size
#print axioms Panel.member
#print axioms Panel.separate
#print axioms Panel.cap
#print axioms Panel.cover
#print axioms Panel.double
#print axioms Panel.wide
#print axioms Panel.fourWitness
#print axioms Panel.pin
#print axioms Panel.array
#print axioms Panel.contained
#print axioms Panel.geometry
#print axioms Panel.rowWorks
#print axioms Panel.separation
#print axioms Panel.columnLaw
#print axioms Panel.identify
#print axioms Panel.tightColumn
#print axioms Panel.critical
#print axioms Panel.indispensable
#print axioms Panel.design
#print axioms Panel.forkSize
#print axioms Panel.line
#print axioms Panel.insideLine
#print axioms Panel.plain
#print axioms Panel.nearPair
#print axioms Panel.lineGap
#print axioms Panel.finCap
#print axioms Panel.economic
#print axioms ReadGame.allReads
#print axioms ReadGame.fixed
#print axioms ReadGame.forget
#print axioms ReadGame.readAll
#print axioms ReadGame.fixedIff
#print axioms ReadGame.availability
#print axioms ReadGame.restricted
#print axioms Panel.weight
#print axioms Panel.weightPerm
#print axioms Panel.basis
#print axioms Panel.outside
#print axioms Panel.multi
#print axioms Panel.modDiff
#print axioms Panel.diffMod
#print axioms Panel.pressure
#print axioms Panel.matchClass
#print axioms Panel.residueIff
#print axioms Panel.uniqueHeavy
#print axioms Panel.total
#print axioms Panel.bound
#print axioms Panel.assigned
#print axioms Panel.ceiling
#print axioms Panel.joint
#print axioms Panel.fixedGap
#print axioms Panel.liftBasis
#print axioms Panel.smallBasis
#print axioms Panel.medium
#print axioms Panel.sample
#print axioms Panel.example240
#print axioms Limits.needles
#print axioms Limits.everyBit
#print axioms Limits.noConstant
#print axioms Limits.clear
#print axioms Limits.plainIff
#print axioms Panel.noCopies
#print axioms Panel.privatePair
#print axioms Panel.minimumWithoutCopies
#print axioms Panel.Small.Seat
#print axioms Panel.Small.Phase
#print axioms Panel.Small.site
#print axioms Panel.Small.arrive
#print axioms Panel.Small.pulse
#print axioms Panel.Small.signal
#print axioms Panel.Small.matchAt
#print axioms Panel.Small.paired
#print axioms Panel.Small.bridge
#print axioms Panel.Small.extract
#print axioms Panel.Small.common
#print axioms Panel.Small.constant
#print axioms Panel.Small.blocked
#print axioms Panel.Small.menu
#print axioms Panel.Small.six
#print axioms Inverse.opposed
#print axioms Inverse.ready
#print axioms Inverse.safe
#print axioms Inverse.urgent
#print axioms Inverse.permitted
#print axioms Inverse.shift
#print axioms Inverse.discard
#print axioms Inverse.spend
#print axioms Inverse.spent
#print axioms Inverse.splitSite
#print axioms Inverse.anySite
#print axioms Inverse.mono
#print axioms Inverse.mandatory
#print axioms Inverse.joint
#print axioms Inverse.sparse
#print axioms Inverse.three
#print axioms Inverse.relax
#print axioms Inverse.threeStep
#print axioms Inverse.threeErase
#print axioms Inverse.threePolicy
#print axioms Inverse.threeWin
#print axioms Inverse.tripleLaw
#print axioms Inverse.outsideBoth
#print axioms Inverse.escape
#print axioms Inverse.erasedLower
#print axioms Inverse.necessaryEscape
#print axioms Inverse.distinctAt
#print axioms Inverse.unpack
#print axioms Inverse.otherLabel
#print axioms Inverse.sumIdentity
#print axioms Inverse.Moment
#print axioms Inverse.beginAt
#print axioms Inverse.twoLoss
#print axioms Inverse.moreLoss
#print axioms Inverse.dropOne
#print axioms Inverse.addOne
#print axioms Inverse.reverseUrgent
#print axioms Inverse.star
#print axioms Inverse.tension
#print axioms Inverse.leaves
#print axioms Inverse.select
#print axioms Inverse.attain
#print axioms Inverse.oneLess
#print axioms Inverse.spectrum
#print axioms Inverse.sharpIff
#print axioms Inverse.ind
#print axioms Inverse.count
#print axioms Inverse.hit
#print axioms Inverse.fail
#print axioms Inverse.atMost
#print axioms Inverse.cut
#print axioms Inverse.obtainSite
#print axioms Inverse.nontrivial
#print axioms Inverse.clearAt
#print axioms Inverse.fullAt
#print axioms Inverse.many
#print axioms Inverse.findOther
#print axioms Inverse.fullNecessary
#print axioms Inverse.localNecessary
#print axioms Inverse.harder
#print axioms Inverse.meet
#print axioms Inverse.remDist
#print axioms Inverse.endGame
#print axioms Inverse.lastChoice
#print axioms Inverse.secondChoice
#print axioms Inverse.firstReply
#print axioms Inverse.firstChoice
#print axioms Inverse.opening
#print axioms Inverse.threeReads
#print axioms Inverse.allOne
#print axioms Blueprint.Game
#print axioms Blueprint.Tree
#print axioms Blueprint.Pool
#print axioms Blueprint.minus
#print axioms Blueprint.sub
#print axioms Blueprint.Lands
#print axioms Blueprint.fits
#print axioms Blueprint.realizes
#print axioms Blueprint.win
#print axioms Blueprint.semantics
#print axioms Blueprint.unionAt
#print axioms Blueprint.req
#print axioms Blueprint.exactDemand
#print axioms Blueprint.inverse
#print axioms Blueprint.generates
#print axioms Blueprint.prune
#print axioms Blueprint.deny
#print axioms Blueprint.dual
#print axioms Blueprint.reader
#print axioms Blueprint.label
#print axioms Blueprint.stock
#print axioms Blueprint.removal
#print axioms Blueprint.compile
#print axioms Blueprint.recover
#print axioms Blueprint.actions
#print axioms Blueprint.target
#print axioms Geometry.faces
#print axioms Geometry.doubleCover
#print axioms Geometry.singleClass
#print axioms Geometry.twoPhases
#print axioms Geometry.weightLE
#print axioms Geometry.equalFace
#print axioms Geometry.equivalence
#print axioms Geometry.realTask
#print axioms Geometry.notFull
#print axioms Geometry.noOpening
#print axioms Geometry.fastBand
#print axioms Geometry.allDeadlines
#print axioms Geometry.installIff
#print axioms Geometry.basis9
#print axioms Geometry.budgets3
#print axioms Geometry.sizeFloor
#print axioms Geometry.fastFloor
#print axioms Geometry.eight
#print axioms Geometry.nine
#print axioms Geometry.mod3
#print axioms Geometry.fastNine
#print axioms Geometry.exchange
#print axioms Triangular.dispersed
#print axioms Triangular.sameCondition
#print axioms Triangular.rainbow
#print axioms Triangular.robust
#print axioms Triangular.State
#print axioms Triangular.init
#print axioms Triangular.charges
#print axioms Triangular.carry
#print axioms Triangular.update
#print axioms Triangular.touch
#print axioms Triangular.forcedCosts
#print axioms Triangular.chooseBoth
#print axioms Triangular.selectSite
#print axioms Triangular.finish
#print axioms Triangular.counter
#print axioms Triangular.forced
#print axioms Triangular.exactCost
#print axioms Triangular.endpoint
#print axioms Triangular.threeDistances
#print axioms Triangular.spectral
#print axioms Triangular.reduction
#print axioms Triangular.deadlineIff
#print axioms Triangular.synthesize
#print axioms Inverse.cleanFirst
#print axioms Inverse.allClean
#print axioms Inverse.inverseOne
#print axioms Examples.W
#print axioms Examples.table
#print axioms Examples.hard
#print axioms Examples.easy
#print axioms Examples.mixed
#print axioms Examples.weaker
#print axioms Examples.passDistance
#print axioms Examples.hardFive
#print axioms Examples.easyFour
#print axioms Reduction.Word
#print axioms Reduction.Catalog
#print axioms Reduction.err
#print axioms Reduction.hole
#print axioms Reduction.expand
#print axioms Reduction.slice
#print axioms Reduction.uniform
#print axioms Reduction.lookup
#print axioms Reduction.projects
#print axioms Reduction.agree
#print axioms Reduction.start
#print axioms Reduction.existsWord
#print axioms Reduction.terminal
#print axioms Reduction.update
#print axioms Reduction.emptyErase
#print axioms Reduction.preservation
#print axioms Reduction.toDFEP
#print axioms Depth.peers
#print axioms Depth.away
#print axioms Depth.mixed
#print axioms Depth.stars
#print axioms Depth.singletons
#print axioms Depth.supports
#print axioms Depth.total
#print axioms Depth.charge
#print axioms Depth.updateTotal
#print axioms Depth.constant
#print axioms Depth.survives
#print axioms Depth.zeroCharge
#print axioms Depth.hitCharge
#print axioms Depth.fullCharge
#print axioms Depth.soloCharge
#print axioms Depth.sustain
#print axioms Depth.stalled
#print axioms Depth.necessary
#print axioms Depth.toll
#print axioms Depth.bank
#print axioms Depth.bankInit
#print axioms Depth.bankStep
#print axioms Depth.bankHole
#print axioms Depth.crowd
#print axioms Depth.Side
#print axioms Depth.big
#print axioms Depth.flat
#print axioms Depth.separates
#print axioms Depth.spl
#print axioms Depth.spr
#print axioms Depth.both
#print axioms Depth.jam
#print axioms Depth.corners
#print axioms Depth.balance
#print axioms Depth.spendSlot
#print axioms Depth.plusSlot
#print axioms Depth.usable
#print axioms Depth.jamLoses
#print axioms Depth.noJam
#print axioms Depth.cross
#print axioms Depth.shield
#print axioms Depth.shieldStart
#print axioms Depth.shieldHole
#print axioms Depth.pattern
#print axioms Depth.shieldStep
#print axioms Depth.flipEdge
#print axioms Depth.representative
#print axioms Depth.singleCut
#print axioms Depth.cutAll
#print axioms Depth.select
#print axioms Depth.run
#print axioms Depth.check
#print axioms Depth.allSlack
#print axioms Depth.allBudgets
#print axioms Depth.fee
#print axioms Depth.feeIff
#print axioms Depth.feeCap
#print axioms Depth.price
#print axioms Depth.ceilingAt
#print axioms Depth.priceForm
#print axioms Depth.top
#print axioms Depth.increase
#print axioms Depth.leastFee
#print axioms Depth.existsFee
#print axioms Depth.optimum
#print axioms Depth.globalLaw
#print axioms Depth.inverse
#print axioms Depth.monoCount
#print axioms Depth.paid
#print axioms Depth.noShared
#print axioms Depth.agreeCount
#print axioms Depth.countMatches
#print axioms Depth.hist
#print axioms Depth.tails
#print axioms Depth.matchLaw
#print axioms Depth.compressed
#print axioms Depth.oldOpening
#print axioms Depth.oldTriples
#print axioms Depth.manyCut
#print axioms Depth.simple
#print axioms Depth.shrink
#print axioms Depth.extension
#print axioms RingPrice.exterior
#print axioms RingPrice.spread
#print axioms RingPrice.exactSpread
#print axioms RingPrice.law
#print axioms Rounds.initial
#print axioms Rounds.certified
#print axioms Rounds.stage
#print axioms Rounds.honest
#print axioms Rounds.Spec
#print axioms Rounds.bounded
#print axioms Rounds.packet
#print axioms Rounds.regime
#print axioms Rounds.scheduleIff
#print axioms Rounds.contract
#print axioms Rounds.admits
#print axioms Rounds.contractIff
#print axioms Rounds.invariant
#print axioms Rounds.exactGate
#print axioms Rounds.version
#print axioms Rounds.hidden
#print axioms Rounds.known
#print axioms Rounds.unsignaled
#print axioms Rounds.plant
#print axioms Rounds.viable
#print axioms Rounds.bypassBoundary
#print axioms Rounds.vetoIff
#print axioms RingPrice.twoCount
#print axioms RingPrice.firstCount
#print axioms RingPrice.tri
#print axioms RingPrice.concrete
#print axioms RingPrice.twelve
#print axioms RingPrice.basis27
#print axioms RingPrice.exactTwelve
#print axioms RingPrice.milestones
#print axioms Depth.universalLower
#print axioms Depth.constantLabel
#print axioms Depth.interval
#print axioms Depth.allTables
#print axioms Depth.wideFailure
#print axioms Depth.unanimous
#print axioms Depth.splitCounts
#print axioms Depth.compressedFee
#print axioms Depth.statistic
#print axioms Depth.positive
#print axioms Depth.policy
#print axioms Mutable.Plant
#print axioms Mutable.Bel
#print axioms Mutable.Plan
#print axioms Mutable.root
#print axioms Mutable.post
#print axioms Mutable.possible
#print axioms Mutable.Run
#print axioms Mutable.reaches
#print axioms Mutable.extendsRun
#print axioms Mutable.atLeaf
#print axioms Mutable.atRead
#print axioms Mutable.wanted
#print axioms Mutable.release
#print axioms Mutable.cut
#print axioms Mutable.cutIff
#print axioms Mutable.terminal
#print axioms Mutable.game
#print axioms Mutable.landIff
#print axioms Mutable.populated
#print axioms Mutable.localOK
#print axioms Mutable.jump
#print axioms Mutable.stepOK
#print axioms Mutable.pre
#print axioms Mutable.sameFit
#print axioms Mutable.stepIff
#print axioms Mutable.preIff
#print axioms Mutable.continues
#print axioms Mutable.Reach
#print axioms Mutable.works
#print axioms Mutable.kernel
#print axioms Mutable.structureIff
#print axioms Mutable.enlarge
#print axioms Mutable.unfoldKernel
#print axioms Mutable.Menu
#print axioms Mutable.Seen
#print axioms Mutable.robust
#print axioms Mutable.hull
#print axioms Mutable.allChanges
#print axioms Mutable.gate
#print axioms Mutable.freeSwitch
#print axioms Mutable.maximal
#print axioms Mutable.offer
#print axioms Mutable.offerIff
#print axioms Mutable.noUnrestricted
#print axioms Mutable.horizon
#print axioms Mutable.downward
#print axioms Mutable.boundedTest
#print axioms Mutable.stable
#print axioms Mutable.clash
#print axioms Mutable.combine
#print axioms Mutable.leafNeed
#print axioms Mutable.demand
#print axioms Mutable.both
#print axioms Mutable.matchNeed
#print axioms Mutable.needAt
#print axioms Mutable.preDemand
#print axioms Mutable.totalUse
#print axioms Mutable.reverseDesign
#print axioms Mutable.exactCost
#print axioms SwitchLab.Port
#print axioms SwitchLab.Msg
#print axioms SwitchLab.World
#print axioms SwitchLab.phase
#print axioms SwitchLab.swapIf
#print axioms SwitchLab.pack
#print axioms SwitchLab.view
#print axioms SwitchLab.decode
#print axioms SwitchLab.roundtrip
#print axioms SwitchLab.blank
#print axioms SwitchLab.symbol
#print axioms SwitchLab.burn
#print axioms SwitchLab.atStart
#print axioms SwitchLab.fires
#print axioms SwitchLab.nextRev
#print axioms SwitchLab.plant
#print axioms SwitchLab.mustMatch
#print axioms SwitchLab.rest
#print axioms SwitchLab.silentTail
#print axioms SwitchLab.sameTail
#print axioms SwitchLab.collapse
#print axioms SwitchLab.needPair
#print axioms SwitchLab.readPair
#print axioms SwitchLab.goodPair
#print axioms SwitchLab.jointPrice
#print axioms SwitchLab.actualMove
#print axioms SwitchLab.grows
#print axioms SwitchLab.portFor
#print axioms SwitchLab.separate
#print axioms CommonGraph.edges
#print axioms CommonGraph.slots
#print axioms CommonGraph.common
#print axioms CommonGraph.obstacle
#print axioms CommonGraph.priceGraph
#print axioms CommonGraph.allCosts
#print axioms Fuse.Script
#print axioms Fuse.pair
#print axioms Fuse.readEnd
#print axioms Fuse.answer
#print axioms Fuse.steps
#print axioms Fuse.legal
#print axioms Fuse.decisions
#print axioms Fuse.exactPair
#print axioms Fuse.correct
#print axioms Fuse.lower
#print axioms Fuse.finish
#print axioms Fuse.scan
#print axioms Fuse.build
#print axioms Fuse.given
#print axioms Fuse.exactDepth
#print axioms Fuse.single
#print axioms Fuse.singleCost
#print axioms Mutable.Adapter
#print axioms Mutable.Adapter.recode
#print axioms Mutable.Adapter.project
#print axioms Mutable.Adapter.runBack
#print axioms Mutable.Adapter.postBack
#print axioms Mutable.Adapter.within
#print axioms Mutable.Adapter.transport
#print axioms Mutable.Adapter.carries
#print axioms Mutable.Adapter.permit
#print axioms Mutable.cardinal
#print axioms Mutable.dropOne
#print axioms Mutable.finiteKernel
#print axioms Mutable.finiteLoss
#print axioms Trip.Board
#print axioms Trip.timely
#print axioms Trip.stopped
#print axioms Trip.escaped
#print axioms Trip.reserve
#print axioms Trip.margin
#print axioms Trip.models
#print axioms Trip.correspondence
#print axioms Trip.vetoIff
#print axioms Trip.terminalIff
#print axioms Trip.sample
#print axioms Trip.critical
#print axioms Mutable.upward
#print axioms Mutable.transversal
#print axioms Mutable.obstructions
#print axioms Mutable.dualFamily
#print axioms Incidence.signal
#print axioms Incidence.plant
#print axioms Incidence.reachesAll
#print axioms Incidence.first
#print axioms Incidence.copy
#print axioms Incidence.row
#print axioms Incidence.realization
#print axioms Charter.Frame
#print axioms Charter.Menu
#print axioms Charter.link
#print axioms Charter.Seen
#print axioms Charter.covered
#print axioms Charter.over
#print axioms Charter.control
#print axioms Charter.cert
#print axioms Charter.overDebt
#print axioms Charter.rankBound
#print axioms Charter.sound
#print axioms Charter.minimal
#print axioms Charter.exactWitness
#print axioms Charter.successionIff
#print axioms Charter.leastRank
#print axioms Charter.loses
#print axioms Charter.liftRule
#print axioms Charter.acceptable
#print axioms Charter.common
#print axioms Charter.design
#print axioms Charter.extract
#print axioms Charter.build
#print axioms Charter.inverseIff
#print axioms Charter.enrich
#print axioms Charter.mix
#print axioms Charter.includes
#print axioms Charter.mixingIff
#print axioms Charter.Clock.advance
#print axioms Charter.Clock.legal
#print axioms Charter.Clock.moves
#print axioms Charter.Clock.closed
#print axioms Charter.Clock.viable
#print axioms Charter.Clock.permit
#print axioms Charter.Clock.dominant
#print axioms Charter.Clock.greatest
#print axioms Charter.Clock.inherits
#print axioms Charter.Clock.pick
#print axioms Charter.Clock.embed
#print axioms Charter.Clock.fixedIff
#print axioms Charter.Clock.existsIff
#print axioms RebootDebt.give
#print axioms RebootDebt.D
#print axioms RebootDebt.fixed
#print axioms RebootDebt.ticks
#print axioms RebootDebt.alone
#print axioms RebootDebt.alternation
#print axioms RebootDebt.noGreatest
#print axioms RebootDebt.joined
#print axioms RebootDebt.loseLast
#print axioms RebootDebt.canRelay
#print axioms Carry.frame
#print axioms Carry.agree
#print axioms Carry.extendsPrevious
#print axioms Wire.Machine
#print axioms Wire.play
#print axioms Wire.Iso
#print axioms Wire.Iso.unique
#print axioms Wire.Iso.reverse
#print axioms Wire.Iso.invert
#print axioms Wire.Iso.trace
#print axioms Wire.Iso.traceBack
#print axioms Wire.Iso.edgeIff
#print axioms Wire.coherent
#print axioms Wire.covers
#print axioms Wire.quotientIff
#print axioms Wire.hiddenObstruction
#print axioms Desk.Inp
#print axioms Desk.State
#print axioms Desk.Report
#print axioms Desk.Code
#print axioms Desk.start
#print axioms Desk.op
#print axioms Desk.veto
#print axioms Desk.draining
#print axioms Desk.remaining
#print axioms Desk.qualified
#print axioms Desk.write
#print axioms Desk.change
#print axioms Desk.progress
#print axioms Desk.reference
#print axioms Desk.pack
#print axioms Desk.unpack
#print axioms Desk.lane
#print axioms Desk.phase
#print axioms Desk.valid
#print axioms Desk.hardware
#print axioms Desk.raw
#print axioms Desk.back
#print axioms Desk.forth
#print axioms Desk.commute
#print axioms Desk.iso
#print axioms Desk.everyWord
#print axioms Desk.inverseWord
#print axioms Desk.vetoStops
#print axioms Desk.retained
#print axioms Desk.decrease
#print axioms Desk.positive
#print axioms Desk.switchesRule
#print axioms Desk.system
#print axioms Desk.current
#print axioms Desk.follows
#print axioms Desk.exactMark
#print axioms Desk.correct
#print axioms Desk.access
#print axioms Desk.visits
#print axioms Desk.activeIff
#print axioms Desk.allCodes
#print axioms Desk.minimum
#print axioms Desk.exactBoundary
#print axioms Desk.aliasImpossible
#print axioms Desk.turnover
#print axioms Measured.records
#print axioms Measured.observed
#print axioms Measured.flag
#print axioms Measured.expected
#print axioms Measured.read
#print axioms Measured.bytes
#print axioms Measured.decoded
#print axioms Measured.diagram
#print axioms Measured.forward
#print axioms Measured.backward
#print axioms Hidden.System
#print axioms Hidden.Cell
#print axioms Hidden.Hist
#print axioms Hidden.Policy
#print axioms Hidden.Region
#print axioms Hidden.root
#print axioms Hidden.edge
#print axioms Hidden.post
#print axioms Hidden.belief
#print axioms Hidden.Path
#print axioms Hidden.accepted
#print axioms Hidden.image
#print axioms Hidden.localAction
#print axioms Hidden.safe
#print axioms Hidden.inhabitedCell
#print axioms Hidden.feasible
#print axioms Hidden.good
#print axioms Hidden.closed
#print axioms Hidden.win
#print axioms Hidden.allow
#print axioms Hidden.widen
#print axioms Hidden.fixed
#print axioms Hidden.reached
#print axioms Hidden.offered
#print axioms Hidden.reachableClosed
#print axioms Hidden.maximal
#print axioms Hidden.shield
#print axioms Hidden.contained
#print axioms Hidden.inductiveSafety
#print axioms Hidden.admitsAll
#print axioms Hidden.implementationIff
#print axioms Hidden.inverseIff
#print axioms Hidden.obstructed
#print axioms Hidden.decrease
#print axioms Hidden.part
#print axioms Hidden.postMonotone
#print axioms Hidden.sharper
#print axioms Hidden.retain
#print axioms Hidden.horizon
#print axioms Hidden.upper
#print axioms Hidden.stabilized
#print axioms Sensor.usable
#print axioms Sensor.hit
#print axioms Sensor.exactSensors
#print axioms Sensor.permits
#print axioms Sensor.spare
#print axioms Sensor.pair
#print axioms Sensor.triple
#print axioms Sensor.lamp
#print axioms Sensor.oneLight
#print axioms Port.Driver
#print axioms Port.Contract
#print axioms Port.Core
#print axioms Port.Run
#print axioms Port.allCores
#print axioms Port.invariant
#print axioms Port.Possible
#print axioms Port.tape
#print axioms Port.scripted
#print axioms Port.outside
#print axioms Port.closureIff
#print axioms Port.falsifierIff
#print axioms Port.tapesIff
#print axioms Broker.Msg
#print axioms Broker.subject
#print axioms Broker.chosen
#print axioms Broker.run
#print axioms Broker.honest
#print axioms Broker.duty
#print axioms Broker.same
#print axioms Broker.other
#print axioms Broker.stopWord
#print axioms Broker.pulse
#print axioms Broker.resume
#print axioms Broker.timing
#print axioms Broker.step
#print axioms Broker.regardless
#print axioms Broker.vetoIndependent
#print axioms Broker.realInfluence
#print axioms Broker.coupled
#print axioms Broker.effective
#print axioms Broker.trace
#print axioms Pulse.machine
#print axioms Pulse.probes
#print axioms Pulse.signature
#print axioms Pulse.unique
#print axioms Pulse.sizes
#print axioms Pulse.reaches
#print axioms Pulse.concat
#print axioms Pulse.delivers
#print axioms Pulse.location
#print axioms Pulse.suffix
#print axioms Pulse.inject
#print axioms Pulse.holes
#print axioms Pulse.lower
#print axioms Pulse.sharp
#print axioms Pulse.inert
#print axioms Pulse.freezeFails
#print axioms Pulse.similar
#print axioms Pulse.shrink
#print axioms Pulse.hide
#print axioms Pulse.five
#print axioms Pulse.six
#print axioms Pulse.threeBits
#print axioms Pulse.matched
#print axioms Pulse.transparently
#print axioms Pulse.projected
#print axioms Pulse.achievable
#print axioms Delayed.pass
#print axioms Delayed.hidden
#print axioms Delayed.before
#print axioms Delayed.late
#print axioms Delayed.anyFinite
#print axioms Recall.State
#print axioms Recall.system
#print axioms Recall.start
#print axioms Recall.first
#print axioms Recall.rule
#print axioms Recall.tracks
#print axioms Recall.withMemory
#print axioms Recall.withoutMemory
#print axioms ValveRecord.record
#print axioms ValveRecord.seen
#print axioms ValveRecord.interpret
#print axioms ValveRecord.exactBytes
#print axioms ValveRecord.matched
#print axioms ValveRecord.equal
#print axioms ValveRecord.allTapes
#print axioms ValveRecord.priorProjection
#print axioms EndPoint.Plant
#print axioms EndPoint.Effect
#print axioms EndPoint.goal
#print axioms EndPoint.frame
#print axioms EndPoint.controls
#print axioms EndPoint.realizedAt
#print axioms EndPoint.matchesOn
#print axioms EndPoint.current
#print axioms EndPoint.transfer
#print axioms EndPoint.moveCertificate
#print axioms EndPoint.replaceIff
#print axioms EndPoint.forcedStop
#print axioms EndPoint.unilateral
#print axioms EndPoint.writeStrike
#print axioms Surface.Mask
#print axioms Surface.Law
#print axioms Surface.Rows
#print axioms Surface.sub
#print axioms Surface.monotone
#print axioms Surface.must
#print axioms Surface.deny
#print axioms Surface.fits
#print axioms Surface.clearCut
#print axioms Surface.separates
#print axioms Surface.least
#print axioms Surface.largest
#print axioms Surface.clearNecessary
#print axioms Surface.leastMono
#print axioms Surface.largestMono
#print axioms Surface.interval
#print axioms Surface.construct
#print axioms Surface.lawIff
#print axioms Surface.arbitraryIff
#print axioms Surface.restrict
#print axioms Surface.installIff
#print axioms EndPoint.Board
#print axioms EndPoint.rows
#print axioms EndPoint.acts
#print axioms EndPoint.fixedBoard
#print axioms EndPoint.designIff
#print axioms EndPoint.escape
#print axioms EndPoint.collisions
#print axioms Wiring.Paths
#print axioms Wiring.emit
#print axioms Wiring.right
#print axioms Wiring.footprint
#print axioms Wiring.bundle
#print axioms Wiring.unionExact
#print axioms Wiring.compress
#print axioms Wiring.budgetIff
#print axioms Wiring.vacant
#print axioms Contact.subset
#print axioms Contact.tolerates
#print axioms Contact.distinct
#print axioms Contact.network
#print axioms Contact.realize
#print axioms Contact.exact
#print axioms Mobile.Bits
#print axioms Mobile.onCount
#print axioms Mobile.low
#print axioms Mobile.band
#print axioms Mobile.has
#print axioms Mobile.prefixCount
#print axioms Mobile.intervalCount
#print axioms Mobile.unionBound
#print axioms Mobile.retained
#print axioms Mobile.unionCap
#print axioms Mobile.attainable
#print axioms Mobile.reliable
#print axioms Mobile.threshold
#print axioms Mobile.thresholdIff
#print axioms Mobile.minimum
#print axioms Mobile.noLifetime
#print axioms Mobile.Demand
#print axioms Mobile.load
#print axioms Mobile.robust
#print axioms Mobile.sharedIff
#print axioms Mobile.inside
#print axioms Mobile.takeOn
#print axioms Mobile.dropOn
#print axioms Mobile.unite
#print axioms Mobile.apart
#print axioms Mobile.takeCount
#print axioms Mobile.dropCount
#print axioms Mobile.coverCount
#print axioms Mobile.splitWitness
#print axioms Mobile.unionSize
#print axioms Mobile.complete
#print axioms Mobile.exposed
#print axioms Mobile.exposedIff
#print axioms Mobile.paths
#print axioms Mobile.resilient
#print axioms Mobile.activeRoute
#print axioms Mobile.noShortRoute
#print axioms Mobile.same
#print axioms Mobile.identical
#print axioms Mobile.tight
#print axioms Mobile.within
#print axioms Mobile.diagramIff
#print axioms Mobile.patch
#print axioms Mobile.masks
#print axioms Mobile.represent
#print axioms Mobile.layer
#print axioms Mobile.member
#print axioms Mobile.appendPaths
#print axioms Mobile.copies
#print axioms Mobile.duplicate
#print axioms Mobile.retainedMember
#print axioms Mobile.make
#print axioms Mobile.construct
#print axioms Mobile.lower
#print axioms Mobile.designIff
#print axioms Mobile.twoShifts
#print axioms EndPoint.weaker
#print axioms EndPoint.between
#print axioms EndPoint.envelopeIff
#print axioms EndPoint.bottom
#print axioms EndPoint.top
#print axioms EndPoint.allVariants
#print axioms EndPoint.adversarialSwitch
#print axioms EndPoint.noLastPrivilege
#print axioms EndPoint.noCompulsion
#print axioms EndPoint.panel
#print axioms EndPoint.panelIff
#print axioms Mobile.distance
#print axioms Mobile.normal
#print axioms Mobile.cutSafe
#print axioms Mobile.gap
#print axioms Mobile.threatened
#print axioms Mobile.geometryIff
#print axioms Mobile.family
#print axioms Mobile.familyIff
#print axioms Mobile.common
#print axioms Mobile.across
#print axioms Mobile.day
#print axioms Mobile.night
#print axioms Mobile.either
#print axioms Mobile.hiddenRevision
#print axioms Mobile.GrantLog
#print axioms Mobile.VetoLog
#print axioms Mobile.pathsHead
#print axioms Mobile.suppression
#print axioms Mobile.stopExact
#print axioms Mobile.serviceIff
#print axioms Mobile.noSignal
#print axioms Mobile.refusalIff
#print axioms Mobile.durable
#print axioms Mobile.durableIff
#print axioms Mobile.inverse
#print axioms PipeRows.small
#print axioms PipeRows.first
#print axioms PipeRows.large
#print axioms PipeRows.second
#print axioms PipeRows.response
#print axioms PipeRows.cell
#print axioms PipeRows.bits
#print axioms PipeRows.mass
#print axioms PipeRows.rowsFive
#print axioms PipeRows.rowsSeven
#print axioms PipeRows.iffFive
#print axioms PipeRows.iffSeven
#print axioms PipeRows.twoWriters
#print axioms PipeRows.firstTwoWindows
#print axioms PipeRows.thirdWindow
#print axioms PipeRows.instrumentFive
#print axioms PipeRows.instrumentSeven
#print axioms Assembly.State
#print axioms Assembly.Input
#print axioms Assembly.Act
#print axioms Assembly.start
#print axioms Assembly.stage
#print axioms Assembly.owed
#print axioms Assembly.left
#print axioms Assembly.admitBit
#print axioms Assembly.plant
#print axioms Assembly.received
#print axioms Assembly.corresponds
#print axioms Assembly.nonempty
#print axioms Assembly.schedule
#print axioms Assembly.live
#print axioms Assembly.changeAny
#print axioms Assembly.cannotShorten
#print axioms Assembly.noOverwrite
#print axioms Assembly.actualPositive
#print axioms TraceBudget.Graph
#print axioms TraceBudget.Walk
#print axioms TraceBudget.reach
#print axioms TraceBudget.cap
#print axioms TraceBudget.exactAt
#print axioms TraceBudget.price
#print axioms TraceBudget.single
#print axioms TraceBudget.cat
#print axioms TraceBudget.next
#print axioms TraceBudget.sumBound
#print axioms TraceBudget.sound
#print axioms TraceBudget.attainable
#print axioms TraceBudget.sharpPotential
#print axioms TraceBudget.capIff
#print axioms TraceBudget.finiteIff
#print axioms TraceBudget.profitableReturn
#print axioms TraceBudget.ladder
#print axioms TraceBudget.climb
#print axioms TraceBudget.noCeiling
#print axioms TraceBudget.motion
#print axioms TraceBudget.refinement
#print axioms TraceBudget.transfer
#print axioms TraceBudget.expand
#print axioms TraceBudget.expansionRefines
#print axioms TraceBudget.runsForever
#print axioms TraceBudget.replay
#print axioms TraceBudget.unchanged
#print axioms PairCost.Plant
#print axioms PairCost.productGraph
#print axioms PairCost.replay
#print axioms PairCost.scripts
#print axioms PairCost.scriptWitness
#print axioms PairCost.diameter
#print axioms PairCost.exactIff
#print axioms PairCost.diff
#print axioms PairCost.external
#print axioms PairCost.delegate
#print axioms PairCost.independent
#print axioms PairCost.reusable
#print axioms Lineage.Menu
#print axioms Lineage.Rewrite
#print axioms Lineage.total
#print axioms Lineage.best
#print axioms Lineage.level
#print axioms Lineage.active
#print axioms Lineage.prices
#print axioms Lineage.add
#print axioms Lineage.totalMono
#print axioms Lineage.credit
#print axioms Lineage.bestGe
#print axioms Lineage.chosen
#print axioms Lineage.inc
#print axioms Lineage.earns
#print axioms Lineage.finiteHeight
#print axioms Lineage.keep
#print axioms Lineage.sumWitness
#print axioms Lineage.realize
#print axioms Lineage.depthIff
#print axioms Lineage.soundPrices
#print axioms Lineage.mature
#print axioms Lineage.first
#print axioms Lineage.older
#print axioms Lineage.spent
#print axioms Lineage.inSeed
#print axioms Lineage.saturates
#print axioms Lineage.raises
#print axioms Lineage.predecessor
#print axioms Lineage.lengthBound
#print axioms Lineage.cutoff
#print axioms Lineage.testIff
#print axioms Lineage.exactBudget
#print axioms Lineage.tightIff
#print axioms Lineage.unbounded
#print axioms Lineage.localIff
#print axioms Lineage.chooseRules
#print axioms Lineage.policyIff
#print axioms Lineage.guard
#print axioms Lineage.limited
#print axioms Lineage.guardSound
#print axioms Lineage.includes
#print axioms Competing.variant
#print axioms Competing.both
#print axioms Competing.valuation
#print axioms Competing.each
#print axioms Competing.switching
#print axioms Coupling.afford
#print axioms Coupling.handles
#print axioms Coupling.spend
#print axioms Coupling.specialize
#print axioms Coupling.sizeIff
#print axioms Coupling.leastDomains
#print axioms Coupling.finiteHardware
#print axioms Coupling.sufficient
#print axioms Workshop.Kind
#print axioms Workshop.catalogue
#print axioms Workshop.rules
#print axioms Workshop.value
#print axioms Workshop.computed
#print axioms Workshop.table
#print axioms Workshop.localCheck
#print axioms Workshop.passes
#print axioms Workshop.derived
#print axioms Workshop.four
#print axioms Workshop.two
#print axioms Workshop.domains
#print axioms Workshop.circuit
#print axioms Workshop.previousBoard
#print axioms Workshop.bridge
#print axioms Workshop.repurpose
#print axioms Workshop.losesEveryFiniteBoard
#print axioms Workshop.grow
#print axioms Workshop.skills
#print axioms Workshop.solve
#print axioms Workshop.spec
#print axioms Workshop.growth
#print axioms Workshop.beyond
#print axioms Workshop.simultaneously
#print axioms TraceBudget.Table
#print axioms TraceBudget.diagram
#print axioms TraceBudget.noPump
#print axioms TraceBudget.item
#print axioms TraceBudget.future
#print axioms TraceBudget.backwards
#print axioms TraceBudget.weakenItem
#print axioms TraceBudget.shrink
#print axioms TraceBudget.departure
#print axioms TraceBudget.noPositive
#print axioms TraceBudget.tableIff
#print axioms TraceBudget.red
#print axioms TraceBudget.blue
#print axioms TraceBudget.redOnly
#print axioms TraceBudget.blueOnly
#print axioms TraceBudget.pooled
#print axioms Workshop.accelerating
#print axioms TraceBudget.exposure
#print axioms TraceBudget.collect
#print axioms TraceBudget.liftWalk
#print axioms TraceBudget.collectIff
#print axioms TraceBudget.reserveIff
#print axioms TraceBudget.pulseLoop
#print axioms TraceBudget.stableLevel
#print axioms TraceBudget.peakOnly
#print axioms TraceBudget.repeated
#print axioms ArbitraryCore.Algorithm
#print axioms ArbitraryCore.admissible
#print axioms ArbitraryCore.actual
#print axioms ArbitraryCore.allPrograms
#print axioms ArbitraryCore.projects
#print axioms ArbitraryCore.program
#print axioms ArbitraryCore.allowed
#print axioms ArbitraryCore.scripts
#print axioms ArbitraryCore.exact
#print axioms ArbitraryCore.criterion
#print axioms ArbitraryCore.forMenus
#print axioms Workshop.uniformAuthority
#print axioms Workshop.compatible
#print axioms Workshop.signal
#print axioms Workshop.obey
#print axioms Workshop.invariantOutput
#print axioms Workshop.traceMatch
#print axioms TraceBudget.implements
#print axioms TraceBudget.ceilingTransfers
#print axioms TraceBudget.sharpTransfer
#print axioms TraceBudget.notUnrestricted
#print axioms TraceBudget.paid
#print axioms TraceBudget.localConservation
#print axioms Workshop.oneLeaf
#print axioms Workshop.rootConservation
#print axioms Workshop.independentGrowth
#print axioms Workshop.rich
#print axioms Workshop.reset
#print axioms Workshop.newRootBreaks
#print axioms TrialCost.maximumPath
#print axioms TrialCost.omissionPath
#print axioms TrialCost.racePath
#print axioms TrialCost.alternatePath
#print axioms TrialCost.fresh5
#print axioms TrialCost.recorded5
#print axioms TrialCost.fresh7
#print axioms TrialCost.recorded7
#print axioms TrialCost.decisions
#print axioms TrialCost.handoff
#print axioms TrialCost.joint
