import TwoResidues
namespace Geometry
open ReadGame Panel Arrow Arrow.Trains Inverse
open scoped Classical
variable {n : Nat} {B : List Nat} {s : List (Fin n)}

theorem realTask (g : 3≤n) : nontrivial (channel n) := by
  have h := legalRegular g (Nat.dvd_refl n)
  exact ⟨⟨true,_,h⟩,⟨false,_,h⟩,(by decide : true≠false)⟩

theorem notFull (g : 3≤n) (i : Fin n) : ¬fullAt (channel n) i := by
  intro full
  obtain ⟨x,h⟩ := twoPhases g g (Nat.dvd_refl n)
  obtain ⟨y,v,s⟩ := h (2*i.val%n)
  exact full x y v (s i rfl)

theorem noOpening (g : 3≤n) (s : List (Fin n)) (h : Nat) :
    ¬opening (channel n) s h := by
  have k : count s (fullAt (channel n))=0 := by
    induction s with
    | nil => rfl
    | cons i s ih => rw [cut (List.Perm.refl (i::s)),fail (notFull g i),ih]
  intro v
  have := v.1;omega

theorem fastBand (g : 3≤n) (c : basis n B) {b h : Nat} (p : 0<b) :
    can (channel n) s b h (3*b+h+1) ↔
      multi s B (2*b+h+1) ∧ doubleCover s B h := by
  rw [oneLess _ (noSlack g s) p,←residueIff g c]
  exact and_congr_right (equivalence g c)

theorem allDeadlines (g : 3≤n) (c : basis n B) (s : List (Fin n)) (h m : Nat) :
    can (channel n) s 1 h m ↔
      multi s B (h+3) ∧ ((h+4≤m ∧ doubleCover s B h) ∨ h+5≤m) := by
  rw [allOne _ (realTask g) (noSlack g s)]
  have k : enough (channel n) s 1 h ↔ multi s B (h+3) := by
    rw [residueIff g c,show 2*1+h+1=h+3 by omega]
  rw [←k]
  apply and_congr_right
  intro a
  simp only [equivalence g c a,noOpening g s h,and_false,false_or]

theorem installIff (g : 3≤n) (c : basis n B) (h m : Nat)
    (allow : List (Fin n) → Prop) :
    (∃ s, s.Nodup ∧ allow s ∧ can (channel n) s 1 h m) ↔
    ∃ s, s.Nodup ∧ allow s ∧ multi s B (h+3) ∧
      ((h+4≤m ∧ doubleCover s B h) ∨ h+5≤m) := by
  simp only [allDeadlines g c]

end Geometry
