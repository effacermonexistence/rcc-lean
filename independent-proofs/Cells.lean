/- Demand and cell predicates. No import of RCC. -/
namespace RCC14
variable {R D I : Type}
def Hit (f : R → D) (a b : R) (B : R → Prop) : Prop :=
  f b = f a ∧ ∀ z, B z → f z ≠ f a

def Sep (H : (R → Prop) → Prop) (p : I → R → D) : Prop :=
  ∀ a b B, H B → ¬ B a → ¬ B b → ∃ i, Hit (p i) a b B

def Interval (a b : R) (B U : R → Prop) : Prop :=
  (∀ z, z = a ∨ z = b → U z) ∧ ∀ z, U z → ¬ B z

theorem cellInterval (f : R → D) (a b : R) (B : R → Prop) :
    Hit f a b B ↔ Interval a b B (fun z => f z = f a) := by
  constructor
  · rintro ⟨eq, avoid⟩
    refine ⟨?_, fun z hz bz => avoid z bz hz⟩
    rintro z (rfl | rfl)
    · rfl
    · exact eq
  · exact fun h => ⟨h.1 _ (.inr rfl), fun z bz hz => h.2 _ hz bz⟩

theorem booleanClause (a b : R) (B : R → Prop) (u : R → Bool) :
    Interval a b B (fun z => u z = true) ↔
    u a = true ∧ u b = true ∧ ∀ z, B z → u z = false := by
  constructor
  · intro h
    refine ⟨h.1 _ (.inl rfl), h.1 _ (.inr rfl), ?_⟩
    intro z bz
    cases he : u z
    · rfl
    · exact False.elim (h.2 _ he bz)
  · rintro ⟨x,y,h⟩
    constructor
    · rintro z (rfl|rfl)
      · exact x
      · exact y
    · intro z hz bz
      exact Bool.noConfusion (hz.symm.trans (h _ bz))

theorem consistency (a b : R) (B : R → Prop) :
    (∃ u : R → Bool, Hit u a b B) ↔ ¬ B a ∧ ¬ B b := by
  classical
  constructor
  · rintro ⟨_,e,t⟩
    exact ⟨fun x => t _ x rfl, fun x => t _ x e⟩
  · rintro ⟨ha,hb⟩
    refine ⟨fun z => decide (B z), by simp [ha,hb], ?_⟩
    intro z hz
    simp [hz, ha]

def One (B : R → Prop) := ∃ z, ∀ x, B x ↔ x = z

theorem enlarge (H G : (R → Prop) → Prop) (p : I → R → D)
    (pad : ∀ a b B, H B → ¬ B a → ¬ B b →
       ∃ C, G C ∧ ¬ C a ∧ ¬ C b ∧ ∀ z, B z → C z)
    (h : Sep G p) : Sep H p := by
  intro a b B e ha hb
  obtain ⟨C,c,ca,cb,inc⟩ := pad a b B e ha hb
  obtain ⟨i,r,s⟩ := h a b C c ca cb
  exact ⟨i,r,fun z bz => s z (inc z bz)⟩

theorem changingSupports (H G : (R → Prop) → Prop) (p : I → R → D) :
    Sep (fun B => H B ∨ G B) p ↔ Sep H p ∧ Sep G p := by
  constructor
  · intro h
    exact ⟨fun a b B c => h a b B (.inl c),fun a b B c => h a b B (.inr c)⟩
  · rintro ⟨h,g⟩ a b B (u|u)
    · exact h a b B u
    · exact g a b B u

theorem zeroHazard (R : Type) :
    Sep (fun B : R → Prop => ∀ z, ¬ B z) (fun _ : Unit => fun _ => ()) := by
  exact fun _ _ _ e _ _ => ⟨(),rfl,fun z hz => False.elim (e z hz)⟩

theorem nonemptyTests (a : R) (p : I → R → D)
    (h : Sep (fun B => ∀ z, ¬ B z) p) : Nonempty I := by
  obtain ⟨i,_⟩ := h a a (fun _ => False) (fun _ e => e) id id
  exact ⟨i⟩
end RCC14

#print axioms RCC14.cellInterval
#print axioms RCC14.booleanClause
#print axioms RCC14.consistency
#print axioms RCC14.enlarge
#print axioms RCC14.changingSupports
#print axioms RCC14.zeroHazard
#print axioms RCC14.nonemptyTests
