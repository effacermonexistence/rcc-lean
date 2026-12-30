import Envelope
namespace Endo
open Drift
structure Params where
  seed : Nat
  hit : Nat
  miss : Nat
  cost : Nat
  positive : 0<cost

namespace Params
variable (u : Params)
def rule : Rule where
  cap g m := (u.seed + u.hit*g + u.miss*m)/u.cost
  mono := by
    intro g h m n l w
    apply (Nat.le_div_iff_mul_le u.positive).mpr
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ l) _) (Nat.mul_le_mul_left _ w))

def net (d : Nat) := u.cost - u.miss*d
def indexAt (d g : Nat) := (u.seed+u.hit*g)/u.net d
def worst (d g : Nat) := d*(u.indexAt d g+1)

variable {d : Nat}
theorem algebra (d g k : Nat) :
    barrier u.rule d g k ↔ u.seed+u.hit*g < (k+1)*u.net d := by
  unfold barrier rule net
  simp only [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul u.positive,
    Nat.mul_sub,Nat.mul_assoc, Nat.mul_comm (k+1) u.miss, Nat.mul_comm (k+1) (u.miss*_)]
  rw [Nat.succ_eq_add_one]
  omega

theorem test (pd : 0<u.net d) (g k : Nat) :
    barrier u.rule d g k ↔ u.indexAt d g ≤ k := by
  rw [u.algebra,← Nat.lt_succ_iff]
  exact (Nat.div_lt_iff_lt_mul pd).symm
theorem stable {s k} (h : barrier u.rule d s k) : 0<u.net d := by
  have := (u.algebra _ _ _).mp h
  apply Classical.byContradiction
  intro z
  rw [show u.net d = 0 by omega,Nat.mul_zero] at this;omega
theorem blackout (pd : 0<d) (h : u.cost≤u.miss*d) (p : Policy d) :
    ∃ x,legal u.rule p x ∧ ∀ t,wins p x t=0 := by
  have a : wins p (flat p) (0+d)=0 := Nat.eq_zero_of_le_zero (warm p 0)
  have b : ¬∃ k,barrier u.rule d 0 k := by
    rintro ⟨k,v⟩
    have := u.stable v;unfold net at this;omega
  obtain ⟨y,z⟩ := starve u.rule p 0 pd a b
  exact ⟨_,y,fun t => Nat.eq_zero_of_le_zero (z t)⟩

theorem progress (pd : 0<d) :
    (∃ p : Policy d,grows u.rule p) ↔ u.miss*d<u.cost := by
  rw [growthIff u.rule pd]
  constructor
  · intro h
    obtain ⟨k,b⟩ := h 0
    have := u.stable b;unfold net at this;omega
  intro h s
  exact ⟨_,(u.test (by unfold net;omega) _ _).mpr (Nat.le_refl _)⟩

theorem time (pd : 0<d) (s T : Nat) :
    (∃ p : Policy d,achieves u.rule p T (s+1)) ↔
    0<u.net d ∧ s+1+u.worst d s≤T := by
  rw [deadline u.rule pd]
  constructor
  · rintro ⟨k,b,h⟩
    have n := u.stable b
    have f := (u.test n _ _).mp b
    exact ⟨n,Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left d (Nat.add_le_add_right f 1)) _) h⟩
  rintro ⟨n,h⟩
  exact ⟨_,(u.test n _ _).mpr (Nat.le_refl _),h⟩

theorem envelope (pd : 0<d) {P : Nat → Nat → Prop} (hp : down P) :
    (∃ p : Policy d,grows u.rule p ∧ invariant u.rule p P) ↔
    0<u.net d ∧ ∀ g,P g (u.worst d g) := by
  rw [joint u.rule pd hp]
  constructor
  · intro h
    obtain ⟨_,b,_⟩ := h 0
    have n := u.stable b
    refine ⟨n,?_⟩
    intro g
    obtain ⟨k,e,w⟩ := h g
    exact hp _ _ _ (Nat.mul_le_mul_left d (Nat.add_le_add_right ((u.test n _ _).mp e) 1)) w
  rintro ⟨n,h⟩ g
  exact ⟨_,(u.test n _ _).mpr (Nat.le_refl _),h g⟩
end Params
end Endo
