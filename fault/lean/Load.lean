import Std
/- Vectors are nonnegative fault counts on a finite list of sites.
   Physical counting uses a duplicate-free enumeration. All algebra
   except the irredundancy result works with multiplicities as well. -/
namespace DriftGuard
abbrev Vec (I : Type) := I → Nat
abbrev Mask (I : Type) := I → Bool
variable {I : Type}
def all : Mask I := fun _ => true
def nilV : Vec I := fun _ => 0
def sub (A B : Mask I) := ∀ i,A i=true → B i=true
def mass (A : Mask I) (v : Vec I) : List I → Nat
  | [] => 0
  | i::is => (if A i then v i else 0)+mass A v is

variable (is : List I) (A : Mask I) (x : Vec I)
theorem emptyMass : mass A nilV is=0 := by
  induction is <;> simp_all [mass,nilV]
theorem included {B : Mask I} (l : sub A B) : mass A x is ≤ mass B x is := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [mass,mass]; apply Nat.add_le_add _ ih
    cases a : A i
    · exact Nat.zero_le _
    simp [l i a]
theorem total : mass A x is ≤ mass all x is :=
  included is A x (fun _ _ => rfl)
theorem add (y : Vec I) :
    mass A (fun i => x i+y i) is=mass A x is+mass A y is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [mass,mass,mass,ih];cases A i <;> simp <;> omega

-- Regrouping may move, merge and discard inherited burden. The equation
-- below is a local, directly checkable condition, not a bound on loads.
structure Route (is : List I) where
  move : Vec I → Vec I
  back : Mask I → Mask I
  exact : ∀ S x,mass S (move x) is=mass (back S) x is
def stay : Route is := ⟨id,id,fun _ _ => rfl⟩

structure Pulse (is : List I) where
  route : Route is
  fresh : Vec I
  repair : Vec I

namespace Pulse
variable {is : List I} (e : Pulse is)
def peak (x : Vec I) : Vec I := fun i => e.route.move x i + e.fresh i
def after (x : Vec I) : Vec I := fun i => e.peak x i - e.repair i
def active (A : Mask I) (x : Vec I) : Mask I :=
  fun i => A i && decide (e.repair i < e.peak x i)
theorem activeSub : sub (e.active A x) A := by
  intro i h;exact (Bool.and_eq_true _ _).mp h |>.1
theorem peakEq : mass A (e.peak x) is=mass (e.route.back A) x is+mass A e.fresh is := by
  unfold peak;rw [add,e.route.exact]

-- Every submask gives a lower bound, with equality at the surviving sites.
theorem lower {B : Mask I} (s : sub B A) :
    mass (e.route.back B) x is+mass B e.fresh is ≤
    mass A (e.after x) is+mass B e.repair is := by
  rw [←e.peakEq]
  suffices h : ∀ js,mass B (e.peak x) js ≤ mass A (e.after x) js+mass B e.repair js from h is
  intro js
  induction js with
  | nil => exact Nat.le_refl _
  | cons i js ih =>
    rw [mass,mass,mass]
    cases b : B i
    · simp;omega
    simp only [s i b,if_true,after];omega

theorem attain :
    mass (e.route.back (e.active A x)) x is+mass (e.active A x) e.fresh is =
    mass A (e.after x) is+mass (e.active A x) e.repair is := by
  rw [←e.peakEq]
  suffices h : ∀ js,mass (e.active A x) (e.peak x) js =
      mass A (e.after x) js+mass (e.active A x) e.repair js from h is
  intro js
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [mass,mass,mass,ih]
    cases a : A i <;> simp [active,a,after] <;> split <;> omega

theorem exactTest (k : Nat) :
    mass A (e.after x) is ≤ k ↔
    ∀ B,sub B A → mass (e.route.back B) x is+mass B e.fresh is ≤ k+mass B e.repair is := by
  constructor
  · intro h B b
    exact Nat.le_trans (e.lower A x b) (Nat.add_le_add_right h _)
  intro w
  have h := w _ (e.activeSub A x)
  rw [e.attain] at h;omega
end Pulse
end DriftGuard
