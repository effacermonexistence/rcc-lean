import BoxControl

namespace Twin.Five
-- 3×3 threshold grid. Intersection graph A-B-C-D-E-A.
def box : Fin 5 → Regime
 | 0 => ⟨⟨0,1⟩,⟨0,2⟩⟩
 | 1 => ⟨⟨1,0⟩,⟨0,2⟩⟩
 | 2 => ⟨⟨2,0⟩,⟨0,0⟩⟩
 | 3 => ⟨⟨0,0⟩,⟨2,0⟩⟩
 | _ => ⟨⟨0,2⟩,⟨0,0⟩⟩
def border (x y : Fin 5) : Bool :=
  decide ((box x).info.lo + (box y).info.hi < 3 ∧
    (box x).act.lo + (box y).act.hi < 3)
def meet (x y : Fin 5) := border x y && border y x
theorem between (x y : Fin 5) :
    meet x y=true ↔ ∃ t, inside (box x) 3 3 t ∧ inside (box y) 3 3 t := by
  simp only [meet,Bool.and_eq_true,border,decide_eq_true_eq]
  have own (i : Fin 5) : (box i).info.lo + (box i).info.hi < 3 ∧
      (box i).act.lo + (box i).act.hi < 3 := by revert i;decide
  have := own x
  have := own y
  constructor
  · intro h
    refine ⟨(max (box x).info.lo (box y).info.lo,max (box x).act.lo (box y).act.lo),?_⟩
    simp only [inside,inRange]; omega
  · rintro ⟨z,k⟩
    simp only [inside,inRange] at k
    omega
set_option maxHeartbeats 2200000 in
theorem packTwo : meet 0 2=false ∧
    ∀ x y z, meet x y=true ∨ meet y z=true ∨ meet z x=true := by decide

theorem notTwo : ¬pierce box 3 3 2 := by
  intro h
  obtain ⟨tag,v⟩ := (coloring _ _ _ _).mp ((price _ _ _ _).mpr h)
  have diff (i j) (t : meet i j=false) : (tag i).val ≠ (tag j).val := by
    intro n
    have e := Fin.ext n
    have q : meet i j=true := Bool.and_eq_true _ _ |>.mpr
      ⟨decide_eq_true (v i j e),decide_eq_true (v j i e.symm)⟩
    rw [q] at t; contradiction
  have d1 := diff 0 2 (by decide)
  have d2 := diff 2 4 (by decide)
  have d3 := diff 4 1 (by decide)
  have d4 := diff 1 3 (by decide)
  have d5 := diff 3 0 (by decide)
  omega
def pts : Fin 3 → Nat × Nat
 | 0 => (1,0)
 | 1 => (2,2)
 | _ => (0,0)
def assign : Fin 5 → Fin 3
 | 0 | 1 => 0
 | 2 | 3 => 1
 | _ => 2
theorem three : pierce box 3 3 3 := by
  refine ⟨pts,fun i => ⟨assign i,?_⟩⟩
  unfold inside inRange
  revert i
  decide
theorem exact : ¬code box 3 3 2 ∧ code box 3 3 3 :=
  ⟨fun h => notTwo ((price _ _ _ _).mp h),(price _ _ _ _).mpr three⟩
end Twin.Five
