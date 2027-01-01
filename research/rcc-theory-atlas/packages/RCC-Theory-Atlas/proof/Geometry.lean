import Std

namespace AtlasGeometry

/- Integer state, unit sampling, constant offsets. These choices specify
   an algebraic specialization and do not imply a stochastic noise law. -/
structure Recursion where
  transform : Int → Int
  damping : Int
  residual : Int

def nextEnergy (law : Recursion) (e : Int) : Int :=
  law.transform e - law.damping + law.residual

def realize (goal : Int → Int) (g u : Int) : Recursion :=
  ⟨fun e => goal e + g - u, g, u⟩

theorem transform_freedom (goal : Int → Int) (g u e : Int) :
    nextEnergy (realize goal g u) e = goal e := by
  simp only [nextEnergy, realize]
  omega

def additive (d g u : Int) : Recursion := ⟨fun e => e + d, g, u⟩

def net (d g u : Int) : Int := d - g + u

def orbit (f : Int → Int) (e : Int) : Nat → Int
  | 0 => e
  | n + 1 => f (orbit f e n)

def additiveOrbit (d g u : Int) := orbit (nextEnergy (additive d g u))

theorem additive_step (d g u e : Int) :
    nextEnergy (additive d g u) e = e + net d g u := by
  simp only [nextEnergy, additive, net]
  omega

theorem same_increment_iff (d g u h : Int) :
    (∀ x, nextEnergy (additive d g u) x = x + h) ↔ net d g u = h := by
  constructor
  · intro hh
    have h0 := hh 0
    rw [additive_step] at h0
    omega
  · intro he x
    rw [additive_step, he]

theorem additive_solution (d g u e : Int) (n : Nat) :
    additiveOrbit d g u e n = e + (n : Int) * net d g u := by
  induction n with
  | zero => simp [additiveOrbit, orbit]
  | succ n ih =>
    unfold additiveOrbit at ih ⊢
    rw [orbit, additive_step, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem fixed_exactly_balanced (d g u e : Int) :
    (∀ n, additiveOrbit d g u e n = e) ↔ d + u = g := by
  constructor
  · intro h
    have h1 := h 1
    rw [additive_solution] at h1
    simp only [net, Int.natCast_one, Int.one_mul] at h1
    omega
  · intro h n
    have hz : net d g u = 0 := by unfold net; omega
    rw [additive_solution, hz, Int.mul_zero, Int.add_zero]

theorem positive_net_strict (d g u e : Int) (h : g < d + u) (i j : Nat) (lt : i < j) :
    additiveOrbit d g u e i < additiveOrbit d g u e j := by
  have pos : 0 < net d g u := by unfold net; omega
  have mul := Int.mul_lt_mul_of_pos_right (show (i : Int) < (j : Int) by omega) pos
  rw [additive_solution, additive_solution]
  omega

theorem nonzero_terms_no_motion (e : Int) (n : Nat) :
    additiveOrbit 2 3 1 e n = e :=
  (fixed_exactly_balanced 2 3 1 e).mpr (by decide +kernel) n

theorem runaway_not_recurrent (e : Int) (n : Nat) :
    additiveOrbit 2 2 1 e n = e + (n : Int) := by
  rw [additive_solution, show net 2 2 1 = 1 by decide +kernel, Int.mul_one]

theorem no_lower_crossing (floor e : Int) (h : floor < e) (n : Nat) :
    floor < additiveOrbit 2 2 1 e n := by
  rw [runaway_not_recurrent]
  omega

theorem additive_no_merger (d g u x y : Int) (n : Nat) :
    additiveOrbit d g u x n = additiveOrbit d g u y n ↔ x = y := by
  rw [additive_solution, additive_solution]
  omega

def alternating := realize (fun x => 1 - x) 3 1

theorem two_step_return (x : Int) :
    nextEnergy alternating (nextEnergy alternating x) = x ∧
      nextEnergy alternating x ≠ x := by
  simp only [alternating, transform_freedom]
  omega

/- A projection on a common carrier, driven by arbitrary samples.
   No claim is made about an ODE, a specific sampler, or Hilbert structure. -/
structure Projected (X D : Type) where
  project : X → X
  collapse : X → D → X
  idem : ∀ x, project (project x) = project x

def move {X D : Type} (m : Projected X D) (signal : Nat → D) (t : Nat) (x : X) : X :=
  m.project (m.collapse x (signal t))

def evolve {X D : Type} (m : Projected X D) (signal : Nat → D) (start : Nat) (x : X) :
    Nat → X
  | 0 => x
  | n + 1 => move m signal (start + n) (evolve m signal start x n)

def Compatible {X D : Type} (m : Projected X D) (signal : Nat → D)
    (read : X → Int) (law : Recursion) : Prop :=
  ∀ t x, read (move m signal t x) = nextEnergy law (read x)

theorem all_windows_iff {X D : Type} (m : Projected X D) (signal : Nat → D)
    (read : X → Int) (law : Recursion) :
    Compatible m signal read law ↔
      ∀ t x n, read (evolve m signal t x n) = orbit (nextEnergy law) (read x) n := by
  constructor
  · intro h t x n
    induction n with
    | zero => rfl
    | succ n ih => rw [evolve, h, ih, orbit]
  · intro h t x
    exact h t x 1

theorem observed_fiber_necessary {X D : Type} (m : Projected X D) (signal : Nat → D)
    (read : X → Int) (law : Recursion) (h : Compatible m signal read law)
    (i j : Nat) (x y : X) (same : read x = read y) :
    read (move m signal i x) = read (move m signal j y) := by
  rw [h, h, same]

-- A section of the readout supplies one representative per integer value.
theorem autonomous_lift_iff {X D : Type} (m : Projected X D) (signal : Nat → D)
    (read : X → Int) (choose : Int → X) (complete : ∀ z, read (choose z) = z)
    (g u : Int) :
    (∃ tr, Compatible m signal read ⟨tr, g, u⟩) ↔
      ∀ i j x y, read x = read y →
        read (move m signal i x) = read (move m signal j y) := by
  constructor
  · rintro ⟨tr, ht⟩
    exact observed_fiber_necessary _ _ _ ⟨tr, g, u⟩ ht
  · intro h
    let goal := fun z => read (move m signal 0 (choose z))
    refine ⟨(realize goal g u).transform, ?_⟩
    intro i x
    change read (move m signal i x) = nextEnergy (realize goal g u) (read x)
    rw [transform_freedom]
    exact h i 0 x (choose (read x)) (complete _).symm

theorem projection_stabilizes {X D : Type} (m : Projected X D) (signal : Nat → D)
    (idle : ∀ x d, m.collapse x d = x) (t : Nat) (x : X) (n : Nat) :
    evolve m signal t x (n + 1) = m.project x := by
  induction n with
  | zero => simp only [evolve, move, idle]
  | succ n ih => rw [evolve, move, idle, ih, m.idem]

abbrev World := Int × Bool

def visible (x : World) : Int := x.1
def hide (x : World) : World := (x.1, false)

def integrate : Projected World Int where
  project := hide
  collapse x d := (x.1 + d, x.2)
  idem _ := rfl

def leak : Projected World Int where
  project := hide
  collapse x _ := (if x.2 then x.1 + 1 else x.1, x.2)
  idem _ := rfl

theorem proper_visibility (x : Int) :
    hide (x, true) ≠ (x, true) ∧ hide (x, true) = hide (x, false) := by
  simp [hide]

theorem sample_constraint (signal : Nat → Int) (d g u : Int) :
    Compatible integrate signal visible (additive d g u) ↔
      ∀ t, signal t = net d g u := by
  constructor
  · intro h t
    have hz := h t (0, false)
    rw [additive_step] at hz
    change 0 + signal t = 0 + net d g u at hz
    omega
  · intro h t x
    rw [additive_step]
    change x.1 + signal t = x.1 + net d g u
    rw [h]

theorem hidden_yet_steady (x : World) (n : Nat) :
    visible (evolve integrate (fun _ => 0) 0 x n) = visible x := by
  have h : Compatible integrate (fun _ => 0) visible (additive 2 3 1) :=
    (sample_constraint _ _ _ _).mpr (fun _ => by decide +kernel)
  exact ((all_windows_iff _ _ _ _).mp h 0 x n).trans (nonzero_terms_no_motion _ n)

theorem hidden_bit_obstructs (signal : Nat → Int) (law : Recursion) :
    ¬ Compatible leak signal visible law := by
  intro h
  have impossible := observed_fiber_necessary leak signal visible law h 0 0
    (0, false) (0, true) rfl
  exact (by decide +kernel : (0 : Int) ≠ 1) impossible

end AtlasGeometry
