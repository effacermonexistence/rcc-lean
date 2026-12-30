import Portfolio
namespace Window.Reset
open Meter Meter.Clock
def pool (n : Nat) : Pool := fun u b => 2≤u ∧ u≤n+1 ∧ b=0
theorem exactPeak (n k : Nat) :
    ¬inherits lastBit (pool n) (n+2) 0 k ↔ n≤k := by
  have z : ¬zero (pool n) := by simp [zero,pool]
  have v : ¬Last.direct (pool n) (n+2) 0 := by simp [Last.direct,pool]
  have r (i : Nat) (a : i<n) : pair (pool n) (n+2) 0 (i+2) (i+2) := by
    have w : pool n (i+2) 0 := ⟨by omega,by omega,rfl⟩
    exact ⟨⟨0,w⟩,⟨0,w,Nat.zero_le 0⟩,by omega,by omega,by omega⟩
  rw [threshold]
  constructor
  · rintro ⟨_,L,h,g⟩
    have s : ∀ i,i∈List.range n → i∈L.map (fun j => j-1) := by
      intro i b
      have d := r i (List.mem_range.mp b)
      obtain ⟨j,x,y⟩ := g _ _ d
      have := (Last.one _ _ _ _ _ d v j).mp y
      exact List.mem_map.mpr ⟨j,(List.mem_cons.mp x).resolve_left (by omega),by omega⟩
    have := Last.count _ _ List.nodup_range s
    rw [List.length_range,List.length_map] at this
    omega
  intro p
  refine ⟨z,(List.range n).map Nat.succ,by simpa using p,?_⟩
  intro u b h
  obtain ⟨_,a,c,_⟩ := h.1
  exact ⟨u-1,List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨u-2,List.mem_range.mpr (by omega),by omega⟩),(Last.one _ _ _ _ _ h v _).mpr rfl⟩

theorem noPooling (n : Nat) :
    (∀ k,k<n → inherits lastBit (pool n) (n+2) 0 k) ∧
    ¬inherits lastBit (pool n) (n+2) 0 n := by
  refine ⟨?_,(exactPeak n n).mpr (Nat.le_refl _)⟩
  intro k z
  exact Classical.byContradiction fun a => (Nat.not_le.mpr z) ((exactPeak n k).mp a)
end Window.Reset
