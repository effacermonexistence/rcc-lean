import Higher
namespace Arrow.Higher
open Trains
variable {k : Nat}

def position (L : Layout k) : Fin (k+1) → Nat :=
  Fin.cases L.n (fun i => L.site i * (L.n+1))

theorem enclosed (L : Layout k) (i : Fin (k+1)) :
    0<position L i ∧ position L i < L.n*(L.n+1) := by
  have h := L.cells
  induction i using Fin.cases with
  | zero =>
    change 0<L.n ∧ L.n<L.n*(L.n+1)
    have p := Nat.mul_lt_mul_of_pos_left (by omega : 1<L.n+1) (by omega : 0<L.n)
    rw [Nat.mul_one] at p
    exact ⟨by omega,p⟩
  | succ i =>
    have a := L.inside i
    exact ⟨Nat.mul_pos a.1 (by omega : 0<L.n+1),
      Nat.mul_lt_mul_of_pos_right a.2 (by omega)⟩

theorem force (L : Layout k) (pos : 0<k) (p c : Nat) (total : p∣c*(L.n*(L.n+1)))
    (data : ∀ i j, p∣c*(position L j-position L i)) : p∣c := by
  have old : p∣c*(L.n+1) := by
    apply L.span p (c*(L.n+1))
    · rw [Nat.mul_assoc,Nat.mul_comm (L.n+1)]
      exact total
    · intro i j
      have e := data i.succ j.succ
      simp only [position,Fin.cases_succ] at e
      rw [←Nat.sub_mul] at e
      rw [Nat.mul_assoc,Nat.mul_comm (L.n+1)]
      exact e
  let i : Fin k := ⟨0,pos⟩
  have more : L.n ≤ L.site i*(L.n+1) := by
    have l := Nat.mul_le_mul_right (L.n+1) (L.inside i).1
    rw [Nat.one_mul] at l;omega
  have d : p∣c*(L.site i*(L.n+1)-L.n) := data 0 i.succ
  have u : p∣c*(L.site i*(L.n+1)) := by
    rw [Nat.mul_comm (L.site i),←Nat.mul_assoc]
    exact Nat.dvd_mul_right_of_dvd old _
  have t : p∣c*L.n := by
    have v := Nat.dvd_sub u d
    rw [←Nat.mul_sub,show L.site i*(L.n+1)-(L.site i*(L.n+1)-L.n)=L.n by omega] at v
    exact v
  have r := Nat.dvd_sub old t
  rw [←Nat.mul_sub,show L.n+1-L.n=1 by omega,Nat.mul_one] at r
  exact r

theorem erase (L : Layout k) (i : Fin (k+1)) :
    ∃ p, 3≤p ∧ p∣L.n*(L.n+1) ∧ ∀ j, j≠i → p∣2*position L j := by
  induction i using Fin.cases with
  | zero =>
    refine ⟨L.n+1,Nat.le_trans L.cells (Nat.le_succ _),Nat.dvd_mul_left ..,?_⟩
    intro j ne
    induction j using Fin.cases with
    | zero => contradiction
    | succ j =>
      change L.n+1∣2*(L.site j*(L.n+1))
      rw [←Nat.mul_assoc]
      exact Nat.dvd_mul_left ..
  | succ a =>
    obtain ⟨p,l,v,h⟩ := L.missing a
    refine ⟨p,l,Nat.dvd_mul_right_of_dvd v _,?_⟩
    intro j ne
    induction j using Fin.cases with
    | zero => exact Nat.dvd_trans v (Nat.dvd_mul_left L.n 2)
    | succ j =>
      change p∣2*(L.site j*(L.n+1))
      rw [←Nat.mul_assoc]
      exact Nat.dvd_mul_right_of_dvd (h j (fun e => ne (congrArg Fin.succ e))) _

def grow (L : Layout k) (hk : 0<k) : Layout (k+1) where
  n := L.n*(L.n+1)
  cells := Nat.le_trans L.cells (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  site := position L
  inside := enclosed L
  span := force L hk
  missing := erase L

def witness : (k : Nat) → Layout (k+2)
  | 0 => twin
  | k+1 => grow (witness k) (by omega)

-- Quantifier order: each omitted coalition has its own adversarial
-- pair; no one pair is claimed to hide simultaneously from all.
theorem arbitraryOrder (k : Nat) :
    ∃ L : Layout (k+2),
      (∀ i j, L.site i=L.site j → i=j) ∧
      solves L.n (roster L (fun _ => True)) ∧
      ∀ keep : Fin (k+2) → Prop, (∃ i, ¬keep i) →
       ∃ x y, Legal L.n x ∧ Legal L.n y ∧ ∀ i, roster L keep i → ∀ t,
        listen L.n (row L.n x true 0) i t=listen L.n (row L.n y false 0) i t :=
  ⟨witness k,distinct _,allWork _ (by omega),anyOmission _⟩
end Arrow.Higher
