import Coupled
namespace Window.Coupled
open Meter Meter.Clock Common Schedule Portfolio
variable {n : Nat}
theorem fixedBad (i : Fin n) :
    ¬Good (eye (read n)) (ref (n+1) 0) (Fan.timer i) 0 := by
  intro g
  obtain ⟨s,x,_,w⟩ := fullProbe (read n) (n+1) 0 [i.val+1] (by omega)
  have y := w _ _ ⟨idController,transfer _ g _ idController s
    (by rintro _ _ ⟨rfl,rfl⟩;exact x)⟩
  exact (mask i _).mp y.2.2 List.mem_cons_self

theorem sumFixed (n k : Nat) (ks) :
    suite (read n) (ref (n+1) 0) (k::ks) (targets n) ↔ n≤k+ks.sum := by
  constructor
  · intro v
    obtain ⟨L,r,g⟩ := (exactSum _ _ _ (by omega) _ _ _).mp ((single _ _ _ _ _).mp v)
    have x : ∀ j,j∈List.range n → j∈L.map (fun i => i-1) := by
      intro j b
      let i : Fin n := ⟨j,List.mem_range.mp b⟩
      have p : i.val+1∈L := Classical.byContradiction fun z =>
        g _ _ ⟨i,rfl,rfl⟩ ⟨Nat.le_of_lt (Fan.large i),Nat.zero_le _,(mask i L).mpr z⟩
      exact List.mem_map.mpr ⟨_,p,Nat.add_sub_cancel _ _⟩
    have y := Last.count _ _ List.nodup_range x
    rw [List.length_range,List.length_map] at y
    omega
  intro x
  apply (totalLaw _ _ _).mpr x Bool (read n) _ _ ⟨0,rfl⟩
  rintro _ _ ⟨i,rfl,rfl⟩;exact fixedBad i

theorem peakOld (p : 0<n) (ks) :
    suite (read n) (old n) ks (targets n) ↔ ∃ i,i∈ks ∧ n≤i := by
  constructor
  · intro x
    let i : Fin n := ⟨n-1,by omega⟩
    obtain ⟨k,y,z⟩ := escape _ _ _ _ (Fan.timer i) 0 x ⟨i,rfl,rfl⟩
    exact ⟨k,y,forces p k z⟩
  intro w
  apply build _ _ _ _ n _ _ (.inr w)
  · rintro _ _ ⟨_,b,_⟩;exact b
  rintro _ _ ⟨i,rfl,rfl⟩;exact genuine i

theorem controlled (p : 0<n) (k : Nat) (ks) :
    (suite (read n) (ref (n+1) 0) (k::ks) (targets n) ∧
      ¬suite (read n) (old n) (k::ks) (targets n)) ↔
    n≤k+ks.sum ∧ ∀ i,i∈(k::ks) → i<n := by
  rw [sumFixed,peakOld p]
  simp only [not_exists,not_and,Nat.not_le]

theorem five :
    suite (read 5) (ref 6 0) [2,1,2] (targets 5) ∧
    ¬suite (read 5) (old 5) [2,1,2] (targets 5) ∧
    suite (read 5) (old 5) [5] (targets 5) := by
  rw [sumFixed,peakOld (by decide : 0<5),peakOld (by decide : 0<5)]
  simp
end Window.Coupled
