import RingInverse
namespace Geometry
open ReadGame Panel
open scoped Classical
variable {n : Nat}

theorem basis9 : basis 9 [3] := by
  constructor
  · intro i e
    simp at e;subst i;decide
  intro p a d
  have := Nat.le_of_dvd (by decide : 0<9) d
  refine ⟨3,by simp,?_⟩
  have v : ∀ i : Fin 10, 3≤i.val → i.val∣9 → 3∣i.val := by decide +kernel
  exact v ⟨p,by omega⟩ a d

theorem budgets3 (s : List (Fin n)) :
    weight (outside 3 0) s + weight (outside 3 1) s + weight (outside 3 2) s=2*s.length ∧
    weight (faces n 3 0 1) s + weight (faces n 3 0 2) s +
       weight (faces n 3 1 2) s=s.length := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i s ih =>
    simp only [weight,List.length_cons]
    have E (i : Fin n) : outside 3 0 i+outside 3 1 i+outside 3 2 i=2 ∧
        faces n 3 0 1 i+faces n 3 0 2 i+faces n 3 1 2 i=1 := by
      have := (show 2*i.val%3=0 ∨ 2*i.val%3=1 ∨ 2*i.val%3=2 by omega)
      rcases this with e|e|e <;> simp [outside,miss,faces,e]
    have := E i
    omega

theorem sizeFloor (s : List (Fin n)) (h : Nat) (a : multi s [3] (h+3)) :
    3*(h+3)≤2*s.length := by
  have k := (budgets3 s).1
  have e := a 3 (by simp)
  have := e 0;have := e 1;have := e 2
  omega

theorem fastFloor (s : List (Fin n)) (h : Nat) (a : doubleCover s [3] h) :
    3*(h+1)≤s.length := by
  have k := (budgets3 s).2
  have e := a 3 (by simp)
  have := e 0 1;have := e 0 2;have := e 1 2
  omega

def eight : List (Fin 9) := [0,1,2,3,4,5,6,7]
def nine : List (Fin 9) := 8::eight

-- Reduce unbounded residue names to three finite representatives.
theorem mod3 (s : List (Fin 9)) (h : Nat)
    (ok : ∀ r : Fin 3, h+3≤weight (outside 3 r.val) s) : multi s [3] (h+3) := by
  intro p m r
  simp at m;subst p
  apply Nat.le_trans (ok ⟨r%3,by omega⟩)
  apply weightLE
  intro j
  change miss (2*j.val%3) (r%3)≤miss (2*j.val%3) r
  unfold miss;split <;> split <;> omega

theorem fastNine : doubleCover nine [3] 2 := by
  have small : ∀ r z : Fin 3, 2<weight (faces 9 3 r.val z.val) nine := by decide +kernel
  intro q m r z
  simp at m;subst q
  apply Nat.lt_of_lt_of_le (small ⟨r%3,by omega⟩ ⟨z%3,by omega⟩)
  apply weightLE
  intro i
  change faces 9 3 (r%3) (z%3) i ≤ faces 9 3 r z i
  unfold faces;split <;> split <;> omega

-- Exact inverse frontier: all installation and time budgets.
theorem exchange (K m : Nat) :
    (∃ s : List (Fin 9), s.Nodup ∧ s.length≤K ∧ can (channel 9) s 1 2 m) ↔
      (8≤K ∧ 7≤m) ∨ (9≤K ∧ 6≤m) := by
  rw [installIff (by decide) basis9]
  constructor
  · rintro ⟨s,_,cap,v,r⟩
    have := sizeFloor s 2 v
    rcases r with ⟨a,k⟩|a
    · have := fastFloor s 2 k;omega
    omega
  rintro (⟨a,k⟩|⟨a,k⟩)
  · exact ⟨eight,by decide +kernel,a,mod3 eight 2 (by decide +kernel),.inr k⟩
  exact ⟨nine,by decide +kernel,a,mod3 nine 2 (by decide +kernel),.inl ⟨k,fastNine⟩⟩
end Geometry
