import Trigger
namespace Endo
open Drift
section
variable {d : Nat} (L : Rule) (pd : 0<d)

include pd
theorem growthIff : (∃ p : Policy d,grows L p) ↔ stops L d := by
  constructor
  · rintro ⟨p,h⟩ s
    obtain ⟨k,b,_⟩ := firstBlock L p pd h s
    exact ⟨k,b⟩
  exact fun h => ⟨_,unbounded L h⟩

theorem deadline (s T : Nat) : (∃ p : Policy d, achieves L p T (s+1)) ↔
    ∃ k,barrier L d s k ∧ s+1+d*(k+1)≤T := by
  constructor
  · rintro ⟨p,h⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨u,l,a⟩ := stage p s T (h _ (constantOK L p _))
    have pref : possiblePrefix L p (run p u) T :=
      fun i v => trigger L p u pd a i (fun k z b => no ⟨k,b,by omega⟩)
    obtain ⟨m,q⟩ := completion L p _ T pref
    have z := h _ m
    have w := (fixedScore p u pd T (by omega)).trans a
    unfold wins at z w
    rw [prefixOnly p T q] at z
    omega
  rintro ⟨k,b,u⟩
  exact ⟨_,reach L b u⟩

omit pd in
theorem byTracking {P : Nat → Nat → Prop} (hp : down P)
    (ok : ∀ g, ∃ k, barrier L d g k ∧ P g (d*(k+1))) :
    grows L (track d) ∧ invariant L (track d) P := by
  constructor
  · apply unbounded
    intro g
    obtain ⟨k,b,_⟩ := ok g
    exact ⟨k,b⟩
  intro x u t
  obtain ⟨k,b,w⟩ := ok (wins (track d) x t)
  exact hp _ _ _ (limited L x b u t (Nat.le_refl _)).2 w

theorem joint {P : Nat → Nat → Prop} (hp : down P) :
    (∃ p : Policy d,grows L p ∧ invariant L p P) ↔
    ∀ g, ∃ k,barrier L d g k ∧ P g (d*(k+1)) := by
  constructor
  · rintro ⟨p,h,v⟩ s
    obtain ⟨k,b,_,x,t,j,a,y⟩ := firstBlock L p pd h s
    have i := v x j t
    rw [a] at i
    exact ⟨k,b,hp s _ _ y i⟩
  exact fun o => ⟨_,byTracking L hp o⟩

-- If any strategy works then the same simple tracker works, even
-- though the family of legal plays can DIFFER between strategies.
theorem universal {P : Nat → Nat → Prop} (hp : down P)
    (ok : ∃ p : Policy d,grows L p ∧ invariant L p P) :
    grows L (track d) ∧ invariant L (track d) P :=
  byTracking L hp ((joint L pd hp).mp ok)

-- A barrier shields the controller from arbitrarily severe off-path feedback.
end
def cliff (g m : Nat) := if m<4 then 0 else g+m
def jump : Rule := ⟨cliff,by
  intro g h m n l w
  unfold cliff
  split <;> split <;> omega⟩
theorem cliffSafe : grows jump (track 3) ∧
    invariant jump (track 3) (fun _ m => m≤3) ∧ ¬barrier jump 3 0 1 := by
  have j : grows jump (track 3) ∧ invariant jump (track 3) (fun _ m => m≤3) :=
    byTracking jump (fun _ _ _ a b => Nat.le_trans a b)
      (fun _ => ⟨0,by simp [barrier,jump,cliff],Nat.le_refl _⟩)
  exact ⟨j.1,j.2,by simp [barrier,jump,cliff]⟩
end Endo
