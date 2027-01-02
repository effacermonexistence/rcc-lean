import Std
namespace Nine.TDR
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
end Nine.TDR
