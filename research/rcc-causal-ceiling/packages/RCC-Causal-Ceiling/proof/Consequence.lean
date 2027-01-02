import InverseCap

namespace Coupling
open TraceBudget Mobile
variable {S T : Type} (A : Graph S) (x : S) (D : Graph T) (z : T)

-- A produced interference unit may be addressed to one arbitrary domain.
-- Unused units may be discarded. This is a saturation assumption, not a
-- resource bound. We do not equate one model action to one domain.
def afford {U : Type} (G : Graph U) (u : U) (k : Nat) :=
  ∃ c y, Walk G u c y ∧ k≤c

def handles (n : Nat) (F : Bits → Prop) :=
  (∀ p, afford D z (n-onCount n p) → F p) ∧
  (∀ p, afford A x (onCount n p) → ¬F p)

theorem spend {U : Type} {G : Graph U} {u : U} {b} (e : exactAt G u b) (k : Nat) :
    afford G u k ↔ k≤b := by
  constructor
  · rintro ⟨_,_,p,h⟩
    exact Nat.le_trans h (e.1 _ _ p)
  intro h
  obtain ⟨y,w⟩ := e.2
  exact ⟨b,y,w,h⟩

theorem specialize {u d : Nat} (a : exactAt A x u) (b : exactAt D z d)
    (n : Nat) (F : Bits → Prop) :
    handles A x D z n F ↔ reliable n d u 0 0 F := by
  have r (p : Bits) : afford A x (onCount n p) ↔ retained n u 0 0 p := by
    rw [spend a,Mobile.complete];simp
  have s (p : Bits) : afford D z (n-onCount n p) ↔ n≤onCount n p+d := by
    rw [spend b];omega
  simp only [handles,reliable,r,s]

-- No f, residual count, window, omission cap or threshold is an input.
-- The two resource graphs are independently executable on refusal/service.
theorem sizeIff (n : Nat) :
    (∃ F, handles A x D z n F) ↔
      ∃ u d, exactAt A x u ∧ exactAt D z d ∧ u+d<n := by
  constructor
  · rintro ⟨F,p,k⟩
    have g : cap A x n := by
      intro c y w
      apply Nat.le_of_not_gt
      intro e
      have m := p (low n) ⟨0,z,.nil _,by rw [prefixCount];omega⟩
      exact k (low n) ⟨c,y,w,by rw [prefixCount];omega⟩ m
    have h : cap D z n := by
      intro c y w
      apply Nat.le_of_not_gt
      intro e
      exact k (low 0) ⟨0,x,.nil _,by rw [prefixCount];omega⟩
        (p _ ⟨c,y,w,by omega⟩)
    obtain ⟨u,a⟩ := attainable _ g
    obtain ⟨d,b⟩ := attainable _ h
    have := minimum.mp ⟨F,(specialize A x D z a b n F).mp ⟨p,k⟩⟩
    exact ⟨u,d,a,b,by omega⟩
  rintro ⟨u,d,a,b,h⟩
  exact ⟨threshold n (u+1),(specialize A x D z a b n _).mpr
    (thresholdIff.mpr ⟨by omega,by omega⟩)⟩

theorem leastDomains {u d : Nat} (a : exactAt A x u) (b : exactAt D z d) (n : Nat) :
    (∃ F, handles A x D z n F) ↔ u+d+1≤n := by
  rw [sizeIff]
  constructor
  · rintro ⟨i,j,t,k,l⟩
    obtain ⟨_,p⟩ := a.2
    obtain ⟨_,q⟩ := b.2
    have := t.1 _ _ p
    have := k.1 _ _ q
    omega
  exact fun h => ⟨_,_,a,b,h⟩

theorem finiteHardware :
    (∃ n F, handles A x D z n F) ↔
      (∃ v, price A x v) ∧ (∃ v, price D z v) := by
  rw [←finiteIff,←finiteIff]
  constructor
  · rintro ⟨n,w⟩
    obtain ⟨u,d,a,b,_⟩ := (sizeIff ..).mp w
    exact ⟨⟨u,a.1⟩,⟨d,b.1⟩⟩
  rintro ⟨⟨_,g⟩,⟨_,h⟩⟩
  obtain ⟨i,p⟩ := attainable _ g
  obtain ⟨j,q⟩ := attainable _ h
  exact ⟨i+j+1,(sizeIff ..).mpr ⟨_,_,p,q,Nat.lt_succ_self _⟩⟩

-- If not every address assignment is possible, a verified potential is
-- still sufficient; the lower bound then need not be sharp.
theorem sufficient {v t} (u : price A x v) (b : price D z t)
    {n} (l : v x+t z<n) : handles A x D z n (threshold n (v x+1)) := by
  unfold handles threshold
  constructor
  · rintro p ⟨c,y,e,s⟩
    have := sound _ b _ _ e
    omega
  rintro p ⟨c,y,e,s⟩ g
  have := sound _ u _ _ e
  omega
end Coupling
