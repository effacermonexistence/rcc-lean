import Endpoint

namespace Surface
abbrev Mask (J : Type) := J → Prop
abbrev Law (T J : Type) := T → Mask J → Prop
structure Rows (E T J : Type) where
  possible : E → Prop
  yes : E → Prop
  direct : E → Prop
  mode : E → T
  active : E → Mask J

variable {E T J : Type}
def sub (P Q : Mask J) := ∀ j, P j → Q j
def monotone (L : Law T J) := ∀ t p q, sub p q → L t p → L t q
variable (D : Rows E T J)
def must (e : E) := D.possible e ∧ D.yes e ∧ ¬D.direct e
def deny (e : E) := D.possible e ∧ ¬D.yes e
def fits (L : Law T J) := ∀ e, D.possible e →
    (D.direct e ∨ L (D.mode e) (D.active e) ↔ D.yes e)
def clearCut := ∀ e, deny D e → ¬D.direct e
def separates :=
  ∀ p n, must D p → deny D n → D.mode p=D.mode n → ∃ j, D.active p j ∧ ¬D.active n j

def least : Law T J := fun t c =>
  ∃ p, must D p ∧ D.mode p=t ∧ sub (D.active p) c
def largest : Law T J := fun t c =>
  ∀ n, deny D n → D.mode n=t → ¬sub c (D.active n)

theorem clearNecessary {L} (h : fits D L) : clearCut D :=
  fun e k r => k.2 ((h e k.1).mp (.inl r))

theorem leastMono : monotone (least D) := by
  rintro t p q d ⟨x,h,m,a⟩
  exact ⟨x,h,m,fun j b => d j (a j b)⟩

theorem largestMono : monotone (largest D) :=
  fun _ _ _ k h n d m l => h n d m (fun _ a => l _ (k _ a))

theorem interval {L : Law T J} (g : monotone L) :
    fits D L ↔ clearCut D ∧ (∀ t c, least D t c → L t c) ∧
      (∀ t c, L t c → largest D t c) := by
  classical
  constructor
  · intro h
    refine ⟨clearNecessary D h,?_,?_⟩
    · rintro t c ⟨e,⟨p,y,d⟩,rfl,l⟩
      exact g _ _ _ l (((h e p).mpr y).resolve_left d)
    rintro t c w n ⟨p,d⟩ rfl s
    exact d ((h n p).mp (.inr (g _ _ _ s w)))
  rintro ⟨k,u,v⟩ e p
  constructor
  · intro d
    apply Classical.byContradiction
    intro n
    rcases d with a|a
    · exact k e ⟨p,n⟩ a
    exact v _ _ a e ⟨p,n⟩ rfl (fun _ b => b)
  intro y
  by_cases r : D.direct e
  · exact .inl r
  exact .inr (u _ _ ⟨e,⟨p,y,r⟩,rfl,fun _ b => b⟩)

theorem construct (c : clearCut D) (s : separates D) : fits D (least D) := by
  apply (interval D (leastMono D)).mpr
  refine ⟨c,fun _ _ e => e,?_⟩
  rintro t C ⟨p,k,f,u⟩ n d m l
  obtain ⟨j,w,e⟩ := s p n k d (f.trans m.symm)
  exact e (l _ (u _ w))

theorem lawIff : (∃ L, monotone L ∧ fits D L) ↔ clearCut D ∧ separates D := by
  classical
  constructor
  · rintro ⟨L,g,h⟩
    refine ⟨clearNecessary D h,?_⟩
    rintro p n b e m
    obtain ⟨_,l,u⟩ := (interval D g).mp h
    have a := l _ _ (show least D (D.mode p) (D.active p) from ⟨p,b,rfl,fun _ v => v⟩)
    apply Classical.byContradiction
    intro v
    exact u _ _ a n e m.symm (fun j w => Classical.byContradiction (fun k => v ⟨j,w,k⟩))
  rintro ⟨c,s⟩
  exact ⟨_,leastMono D,construct D c s⟩

-- Arbitrary logic (including negation) needs inequality, not ordered separation.
theorem arbitraryIff :
    (∃ L, fits D L) ↔ clearCut D ∧
    ∀ p n, must D p → deny D n → D.mode p=D.mode n → D.active p≠D.active n := by
  classical
  constructor
  · rintro ⟨L,h⟩
    refine ⟨clearNecessary D h,?_⟩
    intro p n a b v eq
    have r := ((h p a.1).mpr a.2.1).resolve_left a.2.2
    rw [v,eq] at r
    exact b.2 ((h n b.1).mp (.inr r))
  rintro ⟨c,s⟩
  refine ⟨fun t B => ∃ p, must D p ∧ D.mode p=t ∧ D.active p=B,?_⟩
  intro e q
  constructor
  · intro v
    apply Classical.byContradiction
    intro a
    rcases v with b|⟨p,d,m,k⟩
    · exact c _ ⟨q,a⟩ b
    exact s p e d ⟨q,a⟩ m k
  intro y
  by_cases b : D.direct e
  · exact .inl b
  exact .inr ⟨e,⟨q,y,b⟩,rfl,rfl⟩

-- Contacts outside the selected panel are physically ignored.
def restrict (P : Mask J) : Rows E T J :=
  {D with active := fun e j => P j ∧ D.active e j}

theorem installIff (P : Mask J) :
    (∃ L, monotone L ∧ fits (restrict D P) L) ↔ clearCut D ∧
    ∀ p n, must D p → deny D n → D.mode p=D.mode n →
      ∃ j, P j ∧ D.active p j ∧ ¬D.active n j := by
  rw [lawIff]
  constructor
  · rintro ⟨c,w⟩
    refine ⟨c,?_⟩
    intro p n a b v
    obtain ⟨j,⟨l,e⟩,k⟩ := w p n a b v
    exact ⟨j,l,e,fun q => k ⟨l,q⟩⟩
  rintro ⟨c,w⟩
  refine ⟨c,?_⟩
  intro p n a b v
  obtain ⟨j,l,e,k⟩ := w p n a b v
  exact ⟨j,⟨l,e⟩,fun q => k q.2⟩
end Surface
