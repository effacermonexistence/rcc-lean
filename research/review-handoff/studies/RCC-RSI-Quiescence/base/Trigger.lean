import Credit
namespace Endo
open Drift
variable {d : Nat} (L : Rule) (p : Policy d)

theorem stage (s T : Nat) (w : s+1 ≤ wins p (flat p) T) :
    ∃ H, H+d<T ∧ wins p (flat p) (H+d)=s := by
  have zero : wins p (flat p) d=0 := by
    simp [wins,opening p d (Nat.le_refl _),List.count_replicate]
  have before : d<T := by
    apply Nat.lt_of_not_ge
    intro l
    have := up p (flat p) T d l
    omega
  induction T with
  | zero => omega
  | succ n ih =>
    have := outcome p (flat p) n
    have v : s≤wins p (flat p) n := by omega
    by_cases z : wins p (flat p) n=s
    · exact ⟨n-d,by omega,by rw [Nat.sub_add_cancel (by omega : d≤n)];exact z⟩
    have ht : d<n := by
      by_cases e : d=n
      · subst n;omega
      omega
    obtain ⟨H,k,a⟩ := ih (by omega) ht
    exact ⟨H,by omega,a⟩

-- Analytical auxiliary schedule used to construct an adverse path;
-- not imposed on the live system.
def meter (d H i : Nat) := (i-1-H)/d
noncomputable def run (H : Nat) := path p (meter d H) H

variable (H : Nat) (pd : 0<d)
include pd
theorem metered : Allowed (meter d H) (run p H) := by
  apply legalPath
  intro i j h
  exact (Nat.le_div_iff_mul_le pd).mpr (Nat.le_trans
    (Nat.div_mul_le_self (i-1-H) d) (by omega))
theorem fixedScore (i) (l : H+d≤i) :
    wins p (run p H) i=wins p (flat p) (H+d) := by
  unfold wins run
  have affordable (t) (_ : t≤i) : t ≤ H+d*(meter d H t+1) := by
    unfold meter
    have := Nat.mod_add_div (t-1-H) d
    have := Nat.mod_lt (t-1-H) pd
    rw [Nat.mul_succ]
    omega
  rw [reproduce _ _ _ pd i l affordable]
  simp [transcript,List.count_replicate]

-- At a late step i, j=(i-H)/d changes suffice for this construction.
-- There are already at least j*d misses and exactly s successes.
theorem trigger {s : Nat} (a : wins p (flat p) (H+d)=s) (i : Nat)
    (fund : ∀ k, s+d*(k+1)≤i → ¬barrier L d s k) :
    switches (run p H) (i+1) ≤ budget L p (run p H) i := by
  have b := metered p H pd (i+1)
  change switches (run p H) (i+1) ≤ (i+1-1-H)/d at b
  rw [Nat.add_sub_cancel] at b
  by_cases early : i<H+d
  · rw [Nat.div_eq_of_lt (by omega)] at b
    exact Nat.le_trans b (Nat.zero_le _)
  have l := (fixedScore p H pd i (by omega)).trans a
  have first := warm p H
  have m := total p (run p H) i
  have dist := Nat.div_mul_le_self (i-H) d
  apply Nat.le_trans b
  unfold budget
  rw [l]
  generalize e : (i-H)/d=j
  rw [e,Nat.mul_comm] at dist
  cases j with
  | zero => exact Nat.zero_le _
  | succ k =>
    have y : d*(k+1) ≤ misses p (run p H) i := by omega
    have z := fund k (by omega)
    unfold barrier at z
    exact Nat.le_trans (Nat.lt_of_not_ge z) (L.mono (Nat.le_refl _) y)

theorem starve {s : Nat} (a : wins p (flat p) (H+d)=s)
    (no : ¬∃ k, barrier L d s k) :
    legal L p (run p H) ∧ ∀ i,wins p (run p H) i≤s := by
  refine ⟨fun i => trigger L p H pd a i (fun k _ h => no ⟨k,h⟩),?_⟩
  intro i
  rcases Nat.le_total i (H+d) with z|z
  · exact Nat.le_trans (up _ _ i _ z) (Nat.le_of_eq ((fixedScore p H pd _ (Nat.le_refl _)).trans a))
  exact Nat.le_of_eq ((fixedScore p H pd i z).trans a)

omit pd in
theorem smallest {s} (ok : ∃ k,barrier L d s k) :
    ∃ k, barrier L d s k ∧ ∀ j,j<k → ¬barrier L d s j := by
  obtain ⟨k,b⟩ := ok
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : ∃ j, j<k ∧ barrier L d s j
    · obtain ⟨j,v,w⟩ := q
      exact ih j v w
    exact ⟨k,b,fun j h z => q ⟨j,h,z⟩⟩

theorem firstBlock (h : grows L p) (s : Nat) :
    ∃ k, barrier L d s k ∧ (∀ j,j<k → ¬barrier L d s j) ∧
      ∃ x t,legal L p x ∧ wins p x t=s ∧ d*(k+1)≤misses p x t := by
  obtain ⟨n,b⟩ := h (flat p) (constantOK L p _) (s+1)
  obtain ⟨u,_,a⟩ := stage p s n b
  have cap : ∃ k,barrier L d s k := by
    apply Classical.byContradiction
    intro no
    obtain ⟨m,z⟩ := starve L p u pd a no
    obtain ⟨i,x⟩ := h _ m (s+1)
    have := z i
    omega
  obtain ⟨k,v,m⟩ := smallest L cap
  refine ⟨k,v,m,?_⟩
  let T := s+d*(k+1)
  by_cases short : T≤u+d
  · refine ⟨flat p,u+d,constantOK L p _,a,?_⟩
    have := total p (flat p) (u+d)
    unfold T at short;omega
  have pref : possiblePrefix L p (run p u) T := by
    intro i l
    apply trigger L p u pd a
    intro j y
    apply m
    apply Nat.lt_of_not_ge
    intro z
    have := Nat.mul_le_mul_left d (Nat.add_le_add_right z 1)
    unfold T at l;omega
  obtain ⟨x,z⟩ := completion L p _ T pref
  have hit : wins p (freeze (run p u) T) T=s := by
    unfold wins
    rw [prefixOnly p T z]
    exact (fixedScore p u pd T (by omega)).trans a
  refine ⟨_,T,x,hit,?_⟩
  have count := total p (freeze (run p u) T) T
  unfold T at *;omega
end Endo
