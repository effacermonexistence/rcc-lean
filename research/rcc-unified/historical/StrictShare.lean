import CommonTag
namespace SplitExample
open Twin OneTag TestRig
def regime (i : Mode) : Twin.Regime :=
  ⟨if i.val < 2 then ⟨0,1⟩ else ⟨1,0⟩,⟨0,0⟩⟩
def observation (i : Mode) (x : Nat) := x=i.val/2
def high (i : Mode) : Fin 2 := ⟨i.val/2,by omega⟩
def low (i : Mode) : Fin 2 := ⟨i.val%2,by omega⟩

theorem separately :
    Guard.Online rig State.mode (fun s => observation s.mode) 2 ∧ code regime 2 1 2 := by
  constructor
  · apply (operational observation (fun _ => ⟨_,rfl⟩) _).mpr
    refine ⟨low,?_⟩
    intro i j x v w h
    have eq : i.val%2=j.val%2 := congrArg (@Fin.val 2) h
    unfold observation at v w
    change i=j
    exact Fin.ext (by omega)
  · refine (coloring _ _ _ _).mpr ⟨high,?_⟩
    intro i j e
    have x : i.val/2=j.val/2 := congrArg (@Fin.val 2) e
    unfold compatible regime
    split <;> split <;> simp <;> omega

theorem different {K} {t : Mode → Fin K}
    (v : equal K observation id t) (w : coherent regime 2 1 K t)
    (i j) (e : t i=t j) : i=j := by
  apply v i j (i.val/2) rfl _ e
  have a := (w i j e).1
  have b := (w j i e.symm).1
  unfold regime at a b
  unfold observation
  by_cases f : i.val<2 <;> by_cases l : j.val<2 <;> simp [f,l] at a b <;> omega

theorem exact (K : Nat) : joint regime 2 1 K observation id ↔ 4≤K := by
  rw [unionLaw]
  constructor
  · rintro ⟨t,v,w⟩
    have neq (i j) (z : i≠j) : (t i).val ≠ (t j).val :=
      fun q => z (different v w i j (Fin.ext q))
    have u := neq 0 1 (by decide)
    have l := neq 0 2 (by decide)
    have r := neq 0 3 (by decide)
    have x := neq 1 2 (by decide)
    have y := neq 1 3 (by decide)
    have z := neq 2 3 (by decide)
    omega
  · intro l
    have inj (i j : Mode) (h : Fin.castLE l i=Fin.castLE l j) : i=j :=
      Fin.ext (congrArg (@Fin.val K) h)
    refine ⟨Fin.castLE l,fun i j _ _ _ e => inj i j e,?_⟩
    intro i j e
    rw [inj _ _ e]
    simp only [compatible,regime]
    split <;> decide

-- A fixed helper must support the actual same code on the four-mode rig.
theorem rigBridge {K} (tag : Mode → Fin K) :
    (∃ (read : Nat → Fin K → Mode), ∃ q,
      Guard.Good rig (Guard.Menu (Guard.imageM State.mode (fun s => observation s.mode) tag read)) q)
    ↔ OneTag.decode K observation id tag := by
  constructor
  · rintro ⟨r,q,h⟩
    refine ⟨r,?_⟩
    intro i x a
    let M := Guard.imageM State.mode (fun s => observation s.mode) tag r
    have startOK : rig.region (Guard.Menu M) (start i) := .start ⟨i,rfl⟩
    have edge : Guard.Edge rig M (start i) (next (start i) (r x (tag i)) 0) :=
      ⟨_,0,⟨x,a,rfl⟩,rfl⟩
    exact (show (next (start i) (r x (tag i)) 0).ok from h.2.1 _ _ startOK edge).2
  · rintro ⟨r,a⟩
    refine ⟨r,_,good _ ?_ ?_⟩
    · rintro s v ⟨x,i,rfl⟩
      exact a _ _ i
    exact fun s => ⟨_,_,rfl,rfl⟩
end SplitExample
