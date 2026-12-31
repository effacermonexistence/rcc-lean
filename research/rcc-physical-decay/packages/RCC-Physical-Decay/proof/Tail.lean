import Arrival
namespace Tail
open Drain Arrival

-- Nonexpansive upper envelope. A held schedule may change rates at
-- each step; no assumption that an intervention can recharge the device.
def stockLaw (initial top : Nat) (port loss supply : Nat → Nat) : Law where
  first := initial
  cap := port
  next t z := min top (z-loss t+supply t)
  mono := by intro t x y h;omega
  gain := by intro t x y h;omega

def passive (E port burn : Nat) : Law where
  first := E
  cap := fun _ => port
  next _ x := x-burn
  mono := by intro t x y h;omega
  gain := by intro t x y h;omega

def noFeed (p : Law) := ∀ t x, p.next t x ≤ x
theorem decreasing {p : Law} (b : noFeed p) (r : Run p) (t n : Nat) :
    span r.use t n + r.stock (t+n) ≤ r.stock t := by
  induction n generalizing t with
  | zero => simp [span]
  | succ n ih =>
    have h := ih (t+1)
    have a := Nat.le_trans (r.move t) (b _ _)
    have c := r.funded t
    rw [span,show t+(n+1)=t+1+n by omega];omega

theorem remaining {p : Law} (b : noFeed p) (r : Run p) (a : Travel lag) (s w : Nat) :
    impact r.use a s w ≤ idle p (s-lag) := by
  have h := decreasing b r (earliest s lag) (extent s w lag)
  have z := bound p r (earliest s lag)
  exact Nat.le_trans (limit ..) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h) z)

theorem linear (e c r t : Nat) : idle (passive e c r) t=e-t*r := by
  induction t with
  | zero => simp [idle,passive]
  | succ t ih =>
    rw [idle,ih,Nat.succ_mul]
    dsimp [passive];omega

theorem noInput (e c r : Nat) : noFeed (passive e c r) := fun _ _ => Nat.sub_le _ _

-- Instantaneous hazard is defined by a lower threshold on one
-- withdrawal, NOT by an arrival made up of several withdrawals.
theorem pulse (e c r t h : Nat) :
    (∀ a : Run (passive e c r), ∀ i, t≤i → a.use i<h) ↔
      min c (e-t*r)<h := by
  rw [quietIff]
  constructor
  · intro b
    have w := b t (Nat.le_refl _)
    rw [linear] at w
    exact w
  intro b i g
  rw [linear]
  have k := Nat.mul_le_mul_right r g
  dsimp [passive];omega

-- With no new inflow and a large enough outlet all remaining stock can
-- be spent at the earliest contributing tick. The same witness works
-- for all positive window widths at this particular start.
theorem burst (e c r s w lag : Nat) (wide : e≤c) (pos : 0<w) :
    risk (passive e c r) s w lag = e-(s-lag)*r := by
  apply Nat.le_antisymm
  · rw [← maximal _ _ _ _ pos,← linear e c r (s-lag)]
    exact remaining (noInput e c r) _ _ _ _
  unfold risk worst earliest
  rw [linear]
  have a : 0<extent s w lag := by unfold extent;omega
  cases h : extent s w lag with
  | zero => omega
  | succ n =>
    rw [peak]
    dsimp [passive];omega

theorem tailBudget (e c r d lag k : Nat) (wide : e≤c) :
    (∀ a : Run (passive e c r), ∀ b : Travel lag, ∀ s, d≤s → ∀ w,
        impact a.use b s w ≤ k) ↔ e ≤ k+(d-lag)*r := by
  constructor
  · intro q
    have z := (exactAny (passive e c r) d 1 lag k (by decide)).mp
      (fun a b => q a b d (Nat.le_refl _) 1)
    rw [burst _ _ _ _ _ _ wide (by decide)] at z
    omega
  intro no a b s le w
  have t := remaining (noInput e c r) a b s w
  rw [linear] at t
  have m := Nat.mul_le_mul_right r (show d-lag≤s-lag by omega)
  omega

-- Zero access after d requires no positive withdrawal, not enough
-- budget to empty the store in one go. A positive per-slot cap suffices
-- for the converse. The zero-energy and zero-cap edge cases are explicit.
theorem silence (e c r d lag : Nat) :
    (∀ a : Run (passive e c r), ∀ b : Travel lag, ∀ s, d≤s → ∀ w,
        impact a.use b s w = 0) ↔ c=0 ∨ e≤(d-lag)*r := by
  constructor
  · intro z
    have h := (exactAny (passive e c r) d 1 lag 0 (by decide)).mp
      (fun a b => Nat.le_of_eq (z a b d (Nat.le_refl _) 1))
    unfold risk worst earliest at h
    rw [linear] at h
    have pos : 0<extent d 1 lag := by unfold extent;omega
    cases w : extent d 1 lag with
    | zero => omega
    | succ t =>
      rw [w,peak] at h
      dsimp [passive] at h;omega
  rintro (hz|hz) a b s v w
  · have nil (i n : Nat) : span a.use i n=0 := by
      induction n generalizing i with
      | zero => rfl
      | succ n ih =>
        have h := a.localCap i
        dsimp [passive] at h
        rw [span,ih];omega
    have h := limit a.use b s w
    rw [nil] at h;omega
  have h := remaining (noInput e c r) a b s w
  rw [linear] at h
  have m := Nat.mul_le_mul_right r (show d-lag≤s-lag by omega)
  omega
end Tail
