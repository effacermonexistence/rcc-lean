import Sharp
namespace Window.Cap
open Meter Meter.Clock

def extremal (t r u a : Nat) : Prop :=
  (2≤u ∧ u≤bound t r+1 ∧ ((u<t ∧ a=0) ∨ (u=t ∧ a=1))) ∨
  (t≤r ∧ 0<t ∧ u=t+1 ∧ a=0)

theorem size (t r : Nat) :
    ∃ R : List Nat,R.length≤r ∧ contains (extremal t r) R := by
  let D := (List.range (bound t r)).map (fun i => i+2)
  let E : List Nat := if t≤r ∧ 0<t then [t+1] else []
  refine ⟨D++E,?_,?_⟩
  · rw [List.length_append]
    simp only [D,E,List.length_map,List.length_range,bound]
    split <;> split <;> simp <;> omega
  rintro u a (⟨l,h,_⟩|⟨x,y,z,_⟩)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨u-2,List.mem_range.mpr (by omega),by omega⟩))
  exact List.mem_append.mpr (.inr (by simp [E,x,y,z]))

theorem diagonal (t r i : Nat) (b : i<bound t r) :
    ∃ v,pair (extremal t r) t 0 (i+2) v := by
  have x : i+2≤t := by unfold bound at b;split at b <;> omega
  by_cases a : i+2<t
  · have w : extremal t r (i+2) 0 :=
      .inl ⟨by omega,by omega,.inl ⟨a,rfl⟩⟩
    exact ⟨i+2,⟨0,w⟩,⟨0,w,Nat.zero_le 0⟩,by omega,x,by omega⟩
  have y : t≤r := by unfold bound at b;split at b <;> omega
  exact ⟨t+1,⟨1,.inl ⟨by omega,by omega,.inr ⟨by omega,rfl⟩⟩⟩,
    ⟨0,.inr ⟨y,by omega,rfl,rfl⟩,Nat.le_refl 0⟩,by omega,x,by omega⟩

theorem lower (t r k : Nat) :
    ¬inherits lastBit (extremal t r) t 0 k ↔ bound t r≤k := by
  have z : ¬zero (extremal t r) := by simp [zero,extremal]
  have v : ¬Last.direct (extremal t r) t 0 := by
    rintro ⟨b,(⟨_,_,x⟩|⟨_,_,x,_⟩),y⟩
    · rcases x with x|x <;> omega
    omega
  rw [threshold]
  constructor
  · rintro ⟨_,L,h,g⟩
    have s : ∀ i,i∈List.range (bound t r) → i∈L.map (fun j => j-1) := by
      intro i b
      obtain ⟨u,d⟩ := diagonal t r i (List.mem_range.mp b)
      obtain ⟨j,x,y⟩ := g _ _ d
      have := (Last.one _ _ _ _ _ d v j).mp y
      exact List.mem_map.mpr ⟨j,(List.mem_cons.mp x).resolve_left (by omega),by omega⟩
    have := Last.count _ _ List.nodup_range s
    rw [List.length_range,List.length_map] at this
    omega
  intro p
  refine ⟨z,(List.range (bound t r)).map Nat.succ,by simpa using p,?_⟩
  intro u b h
  have := h.2.2.2.1
  obtain ⟨_,(⟨a,c,_⟩|⟨_,_,g,_⟩)⟩ := h.1
  · exact ⟨u-1,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨u-2,List.mem_range.mpr (by omega),by omega⟩),(Last.one _ _ _ _ _ h v _).mpr rfl⟩
  omega

theorem worstCase (t r k : Nat) :
    (∀ (K : Type) (f : Nat → K) (C : Pool) (R : List Nat) (h : Nat),
     R.length≤r → contains C R →
     (inherits f C t h k ↔ Good (eye f) C t h)) ↔ bound t r≤k := by
  constructor
  · intro a
    obtain ⟨R,x,y⟩ := size t r
    apply (lower t r k).mp
    intro ok
    have g := (a Bool lastBit _ R 0 x y).mp ok
    exact (lower t r _).mpr (Nat.le_refl _) (every _ _ _ _ g _)
  intro b K f C R h x y
  refine ⟨?_,fun g => every _ _ _ _ g _⟩
  intro a
  apply (upper _ _ _ _ _ R x y).mp
  apply Classical.byContradiction
  intro fail
  obtain ⟨z,L,c,d⟩ := (threshold _ _ _ _ _).mp fail
  exact (threshold _ _ _ _ _).mpr ⟨z,L,Nat.le_trans c b,d⟩ a
end Window.Cap
