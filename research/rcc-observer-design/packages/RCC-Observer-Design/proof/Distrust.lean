import Orders
namespace Arrow.Trains
variable {n : Nat} {S : Nat → Prop}
abbrev Mask := Nat → Prop
abbrev Family := Mask → Prop
abbrev Record (n : Nat) (S : Mask) := {j // S j} → Fin n → Bool
def plausible (n : Nat) (S : Mask) (F : Family) (o : Record n S) (d : Bool) :=
  ∃ x H, Legal n x ∧ F H ∧ ∀ i : {j // S j}, H i.val → o i = view n S x d i

def resilient (n : Nat) (S : Mask) (F : Family) :=
  ∃ f : Record n S → Bool, ∀ o d, plausible n S F o d → f o=d

def common (S U V : Mask) : Mask := fun i => S i ∧ U i ∧ V i

-- No need to assume a nonempty intersection; the empty one is blind.
theorem hidden (g : 3≤n) (valid : ∀ i, S i → i<n) (bad : aliases n S) :
    ∃ x y, Legal n x ∧ Legal n y ∧ ∀ i, S i → ∀ t,
      listen n (row n x true 0) i t=listen n (row n y false 0) i t := by
  by_cases h : ∃ i, S i
  · obtain ⟨r,m,l⟩ := Nine.TDR.least _ h
    exact everlasting g valid r m l bad
  exact ⟨_,_,legalRegular g (Nat.dvd_refl n),legalRegular g (Nat.dvd_refl n),
    fun i m => False.elim (h ⟨i,m⟩)⟩

-- One unknown set of reliable whole records per execution; no failure
-- probabilities or independence. The two explanations can use distinct sets.
theorem maskLaw (g : 3≤n) (valid : ∀ i, S i → i<n) (F : Family) :
    resilient n S F ↔ ∀ U V, F U → F V → ¬aliases n (common S U V) := by
  classical
  constructor
  · rintro ⟨f,k⟩ U V u v bad
    obtain ⟨x,y,h,l,e⟩ := hidden g (fun i p => valid i p.1) bad
    let o : Record n S := fun i => if U i.val then view n S x true i else view n S y false i
    have a : plausible n S F o true := ⟨x,U,h,u,fun _ w => if_pos w⟩
    have b : plausible n S F o false := by
      refine ⟨y,V,l,v,?_⟩
      intro i w
      by_cases m : U i.val
      · unfold o; rw [if_pos m]
        exact funext fun t => e i.val ⟨i.property,m,w⟩ t.val
      exact if_neg m
    exact (by decide : true≠false) ((k _ _ a).symm.trans (k _ _ b))
  intro ok
  refine ⟨fun o => decide (plausible n S F o true),?_⟩
  intro o d h
  cases d with
  | true => exact decide_eq_true h
  | false =>
    simp only [decide_eq_false_iff_not]
    obtain ⟨y,V,l,v,b⟩ := h
    rintro ⟨x,U,r,u,a⟩
    apply ok U V u v
    apply sound g (fun i m => valid i m.1) r l
    funext i
    exact (a ⟨i.val,i.property.1⟩ i.property.2.1).symm.trans
      (b ⟨i.val,i.property.1⟩ i.property.2.2)

def duo (s : Nat) : Mask := fun i => i=0 ∨ i=s

theorem resonant {s : Nat} (g : 3≤n) (small : s<n)
    (hs : 3≤s) (part : s∣n) : ¬solves n (duo s) := by
  have valid : ∀ i, duo s i → i<n := by
    intro i h; unfold duo at h;omega
  rw [coalitionIff g valid ⟨0,Or.inl rfl⟩]
  apply not_not_intro
  refine ⟨s,hs,part,?_⟩
  intro i j a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp
  exact Nat.dvd_mul_left ..

-- The fastest two one-pulse designs, in their respective regimes,
-- both lose the direction guarantee completely when pulse count is hidden.
theorem priceOfSpeed (m : Nat) (p : 0<m) :
    (genuine (12*m) (4*m) (8*m) 0 0 ∧ ¬solves (12*m) (duo (4*m))) ∧
    (genuine (12*m) (3*m) (18*m) 1 0 ∧ ¬solves (12*m) (duo (3*m))) := by
  have r := reversal m p
  exact ⟨⟨r.1,resonant (by omega) (by omega) (by omega) ⟨3,by omega⟩⟩,
    ⟨r.2.2.1,resonant (by omega) (by omega) (by omega) ⟨4,by omega⟩⟩⟩

theorem adjacent (g : 3≤n) : solves n (duo 1) := by
  have valid : ∀ i, duo 1 i → i<n := by
    intro i h;unfold duo at h;omega
  apply (coalitionIff g valid ⟨0,Or.inl rfl⟩).mpr
  rintro ⟨p,h,_,w⟩
  have l : p∣2 := w 0 1 (Or.inl rfl) (Or.inr rfl)
  have := Nat.le_of_dvd (by decide : 0<2) l
  omega
end Arrow.Trains
