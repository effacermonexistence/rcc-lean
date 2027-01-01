import Calibration
namespace Arrow

variable {n s u e : Nat}
-- Choose one integer spacing realizing the optimum, ties allowed.
def choose (n u e : Nat) :=
  u + if e=0 then (n-4*u)/3 else (n-4*u+1)/4

theorem enoughRoom (n u : Nat) :
    (∃ s, usable n s u) ↔ 4*u+3≤n := by
  unfold usable
  constructor
  · rintro ⟨s,h,t⟩;omega
  exact fun h => ⟨u+1,by omega⟩

theorem feasible (h : 4*u+3≤n) (e : Nat) : usable n (choose n u e) u := by
  unfold usable choose
  split <;> omega

theorem maximum (v : usable n s u) (e : Nat) :
    margin n s u e≤margin n (choose n u e) u e := by
  unfold usable at v
  unfold margin choose
  split <;> omega

theorem fastest (h : 4*u+3≤n) (L e : Nat) :
    (∃ s, 2*s≤n ∧ robust n s u L e 0) ↔ bill n (choose n u e) u e ≤ L := by
  constructor
  · rintro ⟨s,l,ok⟩
    obtain ⟨v,w⟩ := (robustIff (by omega) l L e).mp ok
    exact Nat.le_trans (Nat.sub_le_sub_left (maximum v e) _) w
  intro ok
  have f := feasible h e
  exact ⟨_,by have := f.2;omega,(goodBill f L e).mpr ok⟩

-- What changes with noise is not just how long to observe.
theorem third (m : Nat) (h : 0<m) :
    bill (12*m) (4*m) 0 0=8*m ∧
    (∀ s, 2*s≤12*m → (genuine (12*m) s (8*m) 0 0 ↔ s=4*m)) ∧
    ¬∃ s, 2*s≤12*m ∧ genuine (12*m) s (8*m-1) 0 0 := by
  unfold bill margin
  refine ⟨by simp;omega,?_,?_⟩
  · intro s l
    rw [transfer (by omega) l]
    unfold usable bill margin
    simp;omega
  rintro ⟨s,l,p⟩
  rw [transfer (by omega) l] at p
  unfold usable bill margin at p
  simp at p;omega

theorem quarter (m e : Nat) (h : 0<m) (hot : 0<e) :
    let deadline := e*(12*m)+6*m
    bill (12*m) (3*m) 0 e=deadline ∧
    (∀ s, 2*s≤12*m → (genuine (12*m) s deadline e 0 ↔ s=3*m)) ∧
    ¬∃ s, 2*s≤12*m ∧ genuine (12*m) s (deadline-1) e 0 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold bill margin
    rw [if_neg (by omega : e≠0),Nat.add_mul e 1,Nat.one_mul];omega
  · intro s l
    rw [transfer (by omega) l]
    unfold usable bill margin
    rw [if_neg (by omega : e≠0),Nat.add_mul e 1,Nat.one_mul];omega
  rintro ⟨s,l,p⟩
  rw [transfer (by omega) l] at p
  unfold usable bill margin at p
  rw [if_neg (by omega : e≠0),Nat.add_mul e 1,Nat.one_mul] at p
  omega

theorem reversal (m : Nat) (h : 0<m) :
    genuine (12*m) (4*m) (8*m) 0 0 ∧ ¬genuine (12*m) (3*m) (8*m) 0 0 ∧
    genuine (12*m) (3*m) (18*m) 1 0 ∧ ¬genuine (12*m) (4*m) (18*m) 1 0 := by
  have a := (third m h).2.1
  have b := (quarter m 1 h (by decide)).2.1
  rw [show 1*(12*m)+6*m=18*m by omega] at b
  exact ⟨(a _ (by omega)).mpr rfl, fun q => by have := (a _ (by omega)).mp q;omega,
    (b _ (by omega)).mpr rfl,fun q => by have := (b _ (by omega)).mp q;omega⟩
end Arrow
