import SameInstance
namespace Window.Cross
open Meter Meter.Clock Coupled
variable {n : Nat}

def allSeen (L : List (Fin n)) := ∀ i : Fin n,i∈L
def joined (p : 0<n) (L : List (Fin n)) :=
  blocks (read n) (old n) (Fan.timer (⟨n-1,by omega⟩ : Fin n)) 0 (L.map (fun i => i.val+1))

theorem coordinate (p : 0<n) {u j : Nat} (a : 2≤u) (b : u≤n+1) :
    ¬agrees (read n) u (n+1) (Fan.timer (⟨n-1,by omega⟩ : Fin n)) j ↔ j=u-1 := by
  constructor
  · intro x
    have l : j<u := Classical.byContradiction fun z => x (fun y => False.elim (z y))
    apply Classical.byContradiction
    intro e
    apply x;intro _
    rw [blackout p (d:=j) (by omega),tick p (by omega),tick p (by omega)]
    simp only [decide_eq_false_iff_not];omega
  rintro rfl w
  have r := (w (by omega)).1
  rw [blackout p (d:=u-1) (by omega),tick p (by omega),show u-(u-1)=1 by omega] at r
  contradiction

theorem complete (p : 0<n) (L : List (Fin n)) :
    joined p L ↔ allSeen L := by
  constructor
  · intro w i
    have z := Fan.large (⟨n-1,by omega⟩ : Fin n)
    obtain ⟨d,y,x⟩ := w (i.val+2) (n+1)
      ⟨⟨_,by omega,by omega,rfl⟩,⟨0,⟨by omega,Nat.le_refl _,by simp⟩,Nat.zero_le _⟩,
        by omega,by omega,by omega⟩
    have := (coordinate p (by omega) (by omega)).mp x
    obtain ⟨j,r,s⟩ := List.mem_map.mp ((List.mem_cons.mp y).resolve_left (by omega))
    have e : j=i := Fin.ext (by omega)
    exact e ▸ r
  intro w u v x
  obtain ⟨⟨_,a,b,_⟩,⟨_,⟨_,_,d⟩,y⟩,_⟩ := x
  have r : v=n+1 := by split at d <;> omega
  subst v
  let i : Fin n := ⟨u-2,by omega⟩
  exact ⟨u-1,List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨i,w i,by dsimp [i];omega⟩),(coordinate p a b).mpr rfl⟩
end Window.Cross
