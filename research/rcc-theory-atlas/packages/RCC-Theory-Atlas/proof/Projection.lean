import Std

namespace AtlasProjection

namespace HRS

-- Structural part of a right shift. The normed-space interpretation
-- is separate; here these are coordinate functions over any alphabet.
def embed {A : Type} (zero : A) (s : Nat → A) : Nat → A
  | 0 => zero
  | n+1 => s n

def extract {A : Type} (s : Nat → A) (n : Nat) : A := s (n+1)

theorem proper_reversible {A : Type} (zero other : A) (h : other ≠ zero) :
    (∀ s : Nat → A, extract (embed zero s) = s) ∧
    (∀ s : Nat → A, embed zero s 0 = zero) ∧
    (∃ y : Nat → A, ∀ s : Nat → A, embed zero s ≠ y) := by
  refine ⟨fun _ => rfl, fun _ => rfl, (fun _ => other), ?_⟩
  intro s he
  exact h (congrFun he 0).symm

-- Unlike an encoding into a proper subspace, a genuine retraction
-- forgetting at least one point necessarily identifies a pair.
theorem proper_projection_loss {X : Type} (p : X → X)
    (idem : ∀ x, p (p x) = p x) (proper : ∃ x, p x ≠ x) :
    ∃ a b, a ≠ b ∧ p a = p b := by
  obtain ⟨x,h⟩ := proper
  exact ⟨p x,x,h,idem x⟩

end HRS

namespace ESL

def exactOn {X Y : Type} (ok : X → Prop) (p : X → Y) (r : Y → X) : Prop :=
  ∀ x, ok x → r (p x) = x

-- The representative function need only be consistent on admissible inputs.
theorem recover_iff {X Y : Type} (ok : X → Prop) (p : X → Y) (r : Y → X)
    (chosen : ∀ x, ok x → ok (r (p x)) ∧ p (r (p x)) = p x) :
    exactOn ok p r ↔ ∀ x y, ok x → ok y → p x = p y → x = y := by
  constructor
  · intro h x y hx hy eq
    exact (h x hx).symm.trans ((congrArg r eq).trans (h y hy))
  · intro h x hx
    exact h _ _ (chosen x hx).1 hx (chosen x hx).2

theorem collision_obstruction {X Y : Type} {p : X → Y} {x y : X}
    (ne : x ≠ y) (eq : p x = p y) (r : Y → X) :
    ¬ (r (p x) = x ∧ r (p y) = y) := by
  rintro ⟨hx,hy⟩
  exact ne (hx.symm.trans ((congrArg r eq).trans hy))

def read (s : Bool × Bool) : Bool := s.1
def guess (x : Bool) : Bool × Bool := (x,false)
def swap (s : Bool × Bool) : Bool × Bool := (s.2,s.1)
def record (s : Bool × Bool) : Bool × Bool := (read s, read (swap s))

theorem ambiguity : ¬ ∃ r : Bool → Bool × Bool, ∀ s, r (read s) = s := by
  rintro ⟨r,h⟩
  exact collision_obstruction (p := read) (x := (false,false)) (y := (false,true))
    (by decide) rfl r ⟨h _, h _⟩

theorem restricted_exact : exactOn (fun s => s.2 = false) read guess := by
  rintro ⟨a,b⟩ h
  change b = false at h
  subst b
  rfl

theorem history_exact (s : Bool × Bool) : record s = s := rfl

end ESL

namespace ESC

def preserves {X Y : Type} (p : X → Y) (g : X → X) : Prop :=
  ∀ x y, p x = p y → p (g x) = p (g y)

def descends {X Y : Type} (p : X → Y) (g : X → X) : Prop :=
  ∃ f : Y → Y, ∀ x, p (g x) = f (p x)

theorem descent_iff {X Y : Type} (p : X → Y) (pick : Y → X)
    (h : ∀ y, p (pick y) = y) (g : X → X) :
    descends p g ↔ preserves p g := by
  constructor
  · rintro ⟨f,hf⟩ x y e
    rw [hf, hf, e]
  · intro hg
    exact ⟨fun y => p (g (pick y)), fun x => hg _ _ (h (p x)).symm⟩

def visibleSymmetry {X Y : Type} (p : X → Y) (g gi : X → X) : Prop :=
  ∃ f r : Y → Y, (∀ x, p (g x) = f (p x)) ∧ (∀ x, p (gi x) = r (p x)) ∧
    (∀ y, r (f y) = y) ∧ (∀ y, f (r y) = y)

theorem symmetry_iff {X Y : Type} (p : X → Y) (pick : Y → X)
    (h : ∀ y, p (pick y) = y) (g gi : X → X)
    (left : ∀ x, gi (g x) = x) (right : ∀ x, g (gi x) = x) :
    visibleSymmetry p g gi ↔ (∀ x y, p x = p y ↔ p (g x) = p (g y)) := by
  constructor
  · rintro ⟨f,r,hf,_,hrf,_⟩ x y
    rw [hf,hf]
    exact ⟨congrArg f, fun e => (hrf _).symm.trans ((congrArg r e).trans (hrf _))⟩
  · intro e
    have hf : preserves p g := fun x y => (e x y).mp
    have hr : preserves p gi := by
      intro x y hxy
      apply (e _ _).mpr
      rw [right, right, hxy]
    obtain ⟨f,hf'⟩ := (descent_iff p pick h g).mpr hf
    obtain ⟨r,hr'⟩ := (descent_iff p pick h gi).mpr hr
    refine ⟨f,r,hf',hr',?_,?_⟩
    · intro y
      calc
        _ = r (f (p (pick y))) := by rw [h]
        _ = y := by rw [← hf', ← hr', left, h]
    · intro y
      calc
        _ = f (r (p (pick y))) := by rw [h]
        _ = y := by rw [← hr', ← hf', right, h]

def flip (s : Bool × Bool) : Bool × Bool := (!s.1,s.2)
def hiddenFlip (s : Bool × Bool) : Bool × Bool := (s.1,!s.2)

theorem nontrivial_preserved :
    visibleSymmetry ESL.read flip flip ∧ ESL.read (flip (false,false)) ≠ false := by
  exact ⟨⟨Bool.not, Bool.not, fun _ => rfl, fun _ => rfl, Bool.not_not, Bool.not_not⟩,
    by decide⟩

theorem invisible_action (s : Bool × Bool) :
    ESL.read (hiddenFlip s) = ESL.read s ∧ hiddenFlip s ≠ s := by
  cases s with
  | mk a b => cases b <;> simp [hiddenFlip, ESL.read]

theorem swap_lost :
    (∀ s, ESL.swap (ESL.swap s) = s) ∧ ¬ descends ESL.read ESL.swap := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨f,h⟩
  have he : false = true := (h (false,false)).trans (h (false,true)).symm
  contradiction


-- All of the specified two-element group acts faithfully on observations.
def act (k : Bool) (s : Bool × Bool) : Bool × Bool := (k ^^ s.1,s.2)
def seen (k y : Bool) : Bool := k ^^ y

theorem faithful_descent :
    (∀ s, act false s = s) ∧
    (∀ j k s, act j (act k s) = act (j ^^ k) s) ∧
    (∀ j k y, seen j (seen k y) = seen (j ^^ k) y) ∧
    (∀ k s, AtlasProjection.ESL.read (act k s) = seen k (AtlasProjection.ESL.read s)) ∧
    (∀ j k, (∀ y, seen j y = seen k y) → j = k) := by
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro s
    simp [act]
  · intro j k s
    simp [act, Bool.xor_assoc]
  · intro j k y
    exact (Bool.xor_assoc j k y).symm
  · intro j k h
    simpa [seen] using h false

end ESC

namespace ICC

theorem drift_law (e : Nat → Nat) (eps : Nat) (step : ∀ n, e (n+1) = e n + eps) :
    (∀ n, e n = e 0 + n * eps) ∧ ((∀ n, e n < e (n+1)) ↔ 0 < eps) := by
  constructor
  · intro n
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih, Nat.succ_mul, Nat.add_assoc]
  · constructor
    · intro h
      have h₀ := h 0
      rw [step] at h₀
      omega
    · intro h n
      rw [step]
      omega

-- Three hidden bits -> two visible bits -> a one-bit representation.
-- An unchanged source produces a fixed, possibly positive, reconstruction error.
def visible (s : Bool × (Bool × Bool)) : Bool × Bool := (s.1,s.2.1)
def rebuild (s : Bool × (Bool × Bool)) : Bool × (Bool × Bool) :=
  (ESL.read (visible s),false,false)
def error (s : Bool × (Bool × Bool)) : Nat := if rebuild s = s then 0 else 1
def orbit (s : Bool × (Bool × Bool)) (_ : Nat) := s

theorem persistent_error (n : Nat) :
    let s := (false,true,true)
    error (orbit s n) = 1 ∧ error (orbit s (n+1)) = error (orbit s n) := by
  exact ⟨rfl,rfl⟩

-- A shrinking family of symmetry predicates, inside a finite enumeration.
def shrinks {G : Type} (pool : List G) (p q : G → Bool) : Prop :=
  (∀ x, q x = true → p x = true) ∧ ∃ x ∈ pool, p x = true ∧ q x = false

theorem count_mono {G : Type} (pool : List G) (p q : G → Bool)
    (h : ∀ x, q x = true → p x = true) : pool.countP q ≤ pool.countP p := by
  induction pool with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ha := h a
    rw [List.countP_cons, List.countP_cons]
    split <;> split <;> simp_all <;> omega

theorem strict_count {G : Type} (pool : List G) (p q : G → Bool)
    (h : shrinks pool p q) : pool.countP q < pool.countP p := by
  obtain ⟨sub,x,hx,hp,hq⟩ := h
  induction pool with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst a
      have hle := count_mono l p q sub
      rw [hp,hq]
      simp
      omega
    · have hi := ih e
      have ha := sub a
      split <;> split <;> simp_all <;> omega

theorem shrink_budget {G : Type} (pool : List G) (sym : Nat → G → Bool) (n : Nat)
    (h : ∀ i, i < n → shrinks pool (sym i) (sym (i+1))) :
    n + pool.countP (sym n) ≤ pool.countP (sym 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i hi => h i (by omega))
    have hs := strict_count pool _ _ (h n (by omega))
    omega

theorem no_endless_shrink {G : Type} (pool : List G) (sym : Nat → G → Bool) :
    ¬ (∀ i, shrinks pool (sym i) (sym (i+1))) := by
  intro h
  have bad := shrink_budget pool sym (pool.countP (sym 0) + 1) (fun i _ => h i)
  omega

end ICC
end AtlasProjection
