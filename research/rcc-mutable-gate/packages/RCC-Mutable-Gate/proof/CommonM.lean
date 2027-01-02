import SwitchM
namespace CommonGraph
open Inverse Panel ReadGame Triangular Depth
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat} {x y : W} {T : List W}

-- Right vertices are selected list positions (only one per test when nodup).
-- All selected rows must be adjacent to every selected column.
def edges (y : W) (T : List W) (L : List I) :=
  ∀ z ∈ T, ∀ i ∈ L, C.read i z=C.read i y

theorem slots (p : I → Prop) (s : List I) (z : Nat) :
    z ≤ count s p ↔ ∃ L : List I, L.Sublist s ∧ L.length=z ∧ ∀ i ∈ L, p i := by
  classical
  constructor
  · intro h
    induction s generalizing z with
    | nil =>
      have e : z=0 := Nat.eq_zero_of_le_zero h
      exact ⟨[],.slnil,e.symm,by simp⟩
    | cons i t ih =>
      rw [cut (List.Perm.refl _) p] at h
      by_cases a : z ≤ count t p
      · obtain ⟨L,v,f,k⟩ := ih z a
        exact ⟨L,.cons _ v,f,k⟩
      have u : p i := by
        apply Classical.byContradiction
        intro c
        rw [fail c] at h;omega
      rw [hit u] at h
      obtain ⟨L,v,f,k⟩ := ih (z-1) (by omega)
      refine ⟨i::L,.cons₂ _ v,by simp [f];omega,?_⟩
      intro j e;rcases List.mem_cons.mp e with rfl|m
      · exact u
      exact k _ m
  rintro ⟨L,v,rfl,k⟩
  induction v with
  | slnil => exact Nat.zero_le _
  | cons i _ ih =>
    rw [cut (List.Perm.refl _)]
    have := ih k
    omega
  | cons₂ i _ ih =>
    rw [cut (List.Perm.refl _),hit (k i (by simp)),List.length_cons]
    have := ih (fun _ m => k _ (List.mem_cons_of_mem _ m))
    omega

omit [DecidableEq Y] in
theorem common (s : List I) (y : W) (T : List W) (q : Nat) :
    q ≤ count s (unanimous C y T) ↔
      ∃ L : List I, L.Sublist s ∧ L.length=q ∧ edges C y T L := by
  rw [slots]
  constructor
  · rintro ⟨L,k,g,f⟩
    exact ⟨L,k,g,fun z h i v => f i v z (List.mem_cons_of_mem _ h)⟩
  rintro ⟨L,k,g,f⟩
  refine ⟨L,k,g,?_⟩
  intro i a z v
  rcases List.mem_cons.mp v with rfl|u
  · rfl
  exact f _ u _ a

-- Allows zero selected columns: the row term alone can already obstruct.
def obstacle (s : List I) (b h r : Nat) (x y : W) (T : List W) :=
  T.length*r ≤ b ∧ ∃ L : List I, L.Sublist s ∧ L.length≤b ∧ edges C y T L ∧
    s.length+T.length*r ≤ b+h+weight (agreeCount C s x) (y::T)+L.length

theorem priceGraph (g : dispersed C s) (p : peers C x y T) (z : 0<T.length) :
    (price C s b h x y T ≤ r) ↔ ¬obstacle C s b h r x y T := by
  rw [statistic C g p z]
  unfold compressedFee
  dsimp only
  rw [Nat.div_le_iff_le_mul z,Nat.mul_comm r T.length]
  constructor
  · rintro h1 ⟨k,L,a,d,e,v⟩
    have l := (common C s y T L.length).mpr ⟨L,a,rfl,e⟩
    omega
  intro h2
  obtain ⟨L,a,d,e⟩ := (common C s y T (min b (count s (unanimous C y T)))).mp
    (Nat.min_le_right ..)
  apply Classical.byContradiction
  intro u
  exact h2 ⟨by omega,L,a,by omega,e,by omega⟩

theorem allCosts (g : dispersed C s) :
    can C s b h (2*b+h+1+r) ↔ enough C s b h ∧
    (r=0 → corners C s b h) ∧
    ∀ x y T, peers C x y T → 0<T.length → ¬obstacle C s b h r x y T := by
  rw [allSlack C g,priceForm]
  constructor
  · rintro ⟨p,c,k⟩
    exact ⟨p,c,fun _ _ _ a u => (priceGraph C g a u).mp (k _ _ _ a u)⟩
  rintro ⟨p,c,k⟩
  exact ⟨p,c,fun _ _ _ a u => (priceGraph C g a u).mpr (k _ _ _ a u)⟩
end CommonGraph
