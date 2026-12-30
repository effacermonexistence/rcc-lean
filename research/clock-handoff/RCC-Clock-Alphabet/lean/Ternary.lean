import Collision
namespace Window.Ternary
open Meter Meter.Clock Common Schedule Portfolio
variable {n : Nat}
theorem mask (i : Fin n) (L) :
    indist (sensor n) (n+1) (Fan.timer i) L ↔ i.val+1∉L := by
  constructor
  · intro v a
    exact (diff i i.isLt).mp (v _ (List.mem_cons_of_mem _ a) (by omega)) rfl
  intro b d z h
  exact (diff i (by omega)).mpr (by rintro rfl;exact b ((List.mem_cons.mp z).resolve_left (by omega)))

theorem forces (p : 0<n) (k : Nat) (w :
    ¬inherits (sensor n) (Reset.pool n) (Fan.timer (⟨n-1,by omega⟩ : Fin n)) 0 k) : n≤k := by
  obtain ⟨_,L,q,b⟩ := (threshold _ _ _ _ _).mp w
  have s : ∀ i,i∈List.range n → i∈L.map (fun j => j-1) := by
    intro i e
    have g := List.mem_range.mp e
    have c : pair (Reset.pool n) (Fan.timer (⟨n-1,by omega⟩ : Fin n)) 0 (i+2) (n+1) := by
      have j := Fan.large (⟨n-1,by omega⟩ : Fin n)
      exact ⟨⟨0,by omega,by omega,rfl⟩,⟨0,⟨by omega,Nat.le_refl _,rfl⟩,Nat.zero_le _⟩,
        by omega,by omega,by omega⟩
    obtain ⟨d,y,z⟩ := b _ _ c
    have l : d<i+2 := Classical.byContradiction fun x => z (fun a => False.elim (x a))
    have h : d=i+1 := by
      apply Classical.byContradiction
      intro no
      apply z
      intro _
      rw [blackout p (d:=d) (by omega),regular p (by omega),regular p (by omega)]
      simp only [Option.some.injEq,decide_eq_false_iff_not]
      omega
    exact List.mem_map.mpr ⟨d,(List.mem_cons.mp y).resolve_left (by omega),by omega⟩
  have v := Last.count _ _ List.nodup_range s
  rw [List.length_range,List.length_map] at v
  omega
theorem fixedBad (i : Fin n) :
    ¬Good (eye (sensor n)) (ref (n+1) 0) (Fan.timer i) 0 := by
  intro g
  obtain ⟨s,x,_,w⟩ := fullProbe (sensor n) (n+1) 0 [i.val+1] (by omega)
  have y := w _ _ ⟨idController,transfer _ g _ idController s
    (by rintro _ _ ⟨rfl,rfl⟩;exact x)⟩
  exact (mask i _).mp y.2.2 List.mem_cons_self

theorem sumFixed (n k : Nat) (ks) :
    suite (sensor n) (ref (n+1) 0) (k::ks) (targets n) ↔ n≤k+ks.sum := by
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
  apply (totalLaw _ _ _).mpr x (Option Bool) (sensor n) _ _ ⟨0,rfl⟩
  rintro _ _ ⟨i,rfl,rfl⟩;exact fixedBad i

theorem peakOld (p : 0<n) (ks) :
    suite (sensor n) (Reset.pool n) ks (targets n) ↔ ∃ i,i∈ks ∧ n≤i := by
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
    (suite (sensor n) (ref (n+1) 0) (k::ks) (targets n) ∧
      ¬suite (sensor n) (Reset.pool n) (k::ks) (targets n)) ↔
    n≤k+ks.sum ∧ ∀ i,i∈(k::ks) → i<n := by
  rw [sumFixed,peakOld p]
  simp only [not_exists,not_and,Nat.not_le]

theorem five :
    suite (sensor 5) (ref 6 0) [2,1,2] (targets 5) ∧
    ¬suite (sensor 5) (Reset.pool 5) [2,1,2] (targets 5) ∧
    suite (sensor 5) (Reset.pool 5) [5] (targets 5) := by
  rw [sumFixed,peakOld (by decide : 0<5),peakOld (by decide : 0<5)]
  simp
end Window.Ternary
