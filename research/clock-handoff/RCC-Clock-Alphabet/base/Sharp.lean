import Saturation
namespace Window.Cap
open Meter Meter.Clock
variable {K : Type} (f : Nat → K) (C : Pool) (t h : Nat)
theorem trimBad (R : List Nat) (all : ∀ u a,C u a → u≠t → u∈R) (L : List Nat)
    (bad : blocks f C t h L) :
    ∃ B : List Nat,B.length≤R.length ∧ blocks f C t h B := by
  obtain ⟨e,v⟩ := earliest f t
  refine ⟨R.map e,by simp,?_⟩
  intro x y a
  obtain ⟨j,_,b⟩ := bad _ _ a
  have r : j<x := Classical.byContradiction fun w => b (fun q => False.elim (w q))
  obtain ⟨⟨c,s⟩,⟨d,p,_⟩,_⟩ := a
  by_cases g : miss f t x j
  · obtain ⟨l,m⟩ := v _ _ g
    exact ⟨e x,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,all x c s (by rintro rfl;exact m rfl),rfl⟩),
      fun z => m (z (by omega)).1⟩
  have o : miss f t y j := fun z => b (fun _ => ⟨Classical.byContradiction g,z⟩)
  obtain ⟨l,m⟩ := v _ _ o
  exact ⟨e y,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,all y d p (by rintro rfl;exact m rfl),rfl⟩),
      fun z => m (z (by omega)).2⟩


def bound (t r : Nat) := if t≤r then t-1 else min r (t-2)

theorem shrink (r : Nat) (R : List Nat) (a : R.length≤r) (all : contains C R)
    (L : List Nat) (b : blocks f C t h L) :
    ∃ B : List Nat,B.length≤bound t r ∧ blocks f C t h B := by
  by_cases s : r≤t-2
  · obtain ⟨B,q,w⟩ := compress f C t h R all L b
    exact ⟨B,by unfold bound;split <;> omega,w⟩
  by_cases z : t∈R ∧ r<t
  · have d : ∀ u i,C u i → u≠t → u∈R.erase t := by
      intro u i y e
      exact (List.mem_erase_of_ne e).mpr (all _ _ y)
    obtain ⟨B,q,w⟩ := trimBad f C t h (R.erase t) d L b
    rw [List.length_erase_of_mem z.1] at q
    exact ⟨B,by unfold bound;split <;> omega,w⟩
  refine ⟨(List.range (bound t r)).map Nat.succ,by simp,?_⟩
  intro u v p
  obtain ⟨j,_,w⟩ := b _ _ p
  have g : j<u := Classical.byContradiction fun x => w (fun y => False.elim (x y))
  obtain ⟨⟨i,c⟩,_,_,e,_⟩ := p
  have l : u=t → t≤r := by
    intro d
    exact Nat.le_of_not_lt (fun o => z ⟨d ▸ all _ _ c,o⟩)
  refine ⟨j,?_,w⟩
  by_cases x : j=0
  · exact List.mem_cons.mpr (.inl x)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
     ⟨j-1,List.mem_range.mpr (by unfold bound;split <;> omega),by omega⟩)

theorem upper (r : Nat) (R : List Nat) (a : R.length≤r) (all : contains C R) :
    inherits f C t h (bound t r) ↔ Good (eye f) C t h := by
  refine ⟨fun u => full _ _ _ _ ?_,fun w => every _ _ _ _ w _⟩
  apply Classical.byContradiction
  intro w
  obtain ⟨z,L,_,b⟩ := (threshold _ _ _ _ _).mp w
  exact (threshold _ _ _ _ _).mpr ⟨z,shrink f C t h r R a all L b⟩ u
end Window.Cap
