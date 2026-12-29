import Cases
namespace Mutable.Expiry
open Endo.Robust Endo.Example Forecast Chain Window
def spike (n : Nat) : Lag := fun i => if i=n then n else 0
def two (n : Nat) : Family := fun x => x=zero ∨ x=spike n

-- The realized trace may remain at lag zero. The contract allows one
-- possible recall at n; it is not known to occur.
theorem before (n g i) (l : g≤n) : required (two n) zero g i ↔ i≤g := by
  constructor
  · rintro ⟨_,_,_,a,_⟩;exact a
  intro h
  refine ⟨spike n,.inr rfl,?_,h,n,l,by simp [spike]⟩
  intro t u;simp [spike,zero,show t≠n by omega]
theorem after (n g i) (l : n<g) : required (two n) zero g i ↔ i=g := by
  constructor
  · rintro ⟨y,(rfl|rfl),_,k,h,u,w⟩
    · unfold zero at w;omega
    · rw [spike,if_neg (by omega)] at w;omega
  rintro rfl
  exact ⟨zero,.inl rfl,fun _ _ => rfl,Nat.le_refl _,i,Nat.le_refl _,Nat.le_add_right _ _⟩

theorem priceCurve (n g) :
    (minimal (two n) zero g).length=if g≤n then g+1 else 1 := by
  by_cases z : g≤n
  · rw [if_pos z]
    refine Nat.le_antisymm ?_ ?_
    · unfold minimal;exact Nat.le_trans List.filter_sublist.length_le (by simp)
    have m (i) : i∈List.range (g+1) → i∈minimal (two n) zero g := by
      rw [member,before _ _ _ z,List.mem_range];omega
    simpa using count _ _ List.nodup_range m
  rw [if_neg z]
  have p (i) : i∈minimal (two n) zero g ↔ i∈[g] := by
    rw [member,after _ _ _ (by omega)];simp
  refine Nat.le_antisymm ?_ ?_
  · exact count _ [g] (List.Nodup.sublist (List.filter_sublist) List.nodup_range) (fun i => (p i).mp)
  exact count [g] _ (by simp) (fun i => (p i).mpr)

-- A different contract: previously discarded sites can be reactivated.
-- The writer precommits to the same schedule for both lag traces.
def budget (n g : Nat) := if g=n then g+1 else 1
def replace (n g : Nat) := if g=n then List.range (g+1) else [g]
theorem reversible (n x) (a : two n x) :
    succeeds x (replace n 0) (write (replace n)) dates ∧
    within (replace n 0) (write (replace n)) (budget n) := by
  constructor
  · refine (liveIff _ _ _ _).mpr ⟨fun _ => Nat.le_refl _,?_⟩
    intro g p k q
    rw [output _ k]
    by_cases h : g=n
    · rw [replace,if_pos h,List.mem_range];unfold owner;omega
    have l : x g=0 := by
      rcases a with rfl|rfl
      · rfl
      simp [spike,h]
    simp [replace,h,owner,l]
  intro g p t
  rw [output _ t]
  unfold replace budget;split <;> simp

theorem contrast (g n) (z : 0<g) (l : g<n) :
    (minimal (two n) zero g).length=g+1 ∧ budget n g=1 ∧
    ¬Forecast.feasible (two n) dates (fun _ => budget n) := by
  have b : budget n g=1 := if_neg (by omega)
  refine ⟨(priceCurve n g).trans (if_pos (by omega)),b,?_⟩
  intro h
  have w := ((Forecast.frontier _ ⟨zero,.inl rfl⟩ _ _).mp h).2 zero (.inl rfl) g
  rw [priceCurve,if_pos (by omega),b] at w;omega
end Mutable.Expiry
