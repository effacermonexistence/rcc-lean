import Incumbent
/- Algebraic reduction to the Q^3 / B^3 conditions. No claim that the
   full timing, duty, or protocol models of the paper are formalized.
   F i A says A is a fail-prone set from viewpoint i. -/
namespace PriorQuorums
open WitnessCut
variable {I Q : Type}
def complement (a : Panel I) : Panel I := fun i => ¬a i
def below (f : Panel I → Prop) (x : Panel I) :=
  ∃ a, f a ∧ ∀ i, x i → a i
def uncovered (a b c : Panel I) := ∃ i, ¬a i ∧ ¬b i ∧ ¬c i
def cubic (f : Panel I → Prop) :=
  ∀ a b c, f a → f b → f c → uncovered a b c
def asymmetric (F : Rule Q I) :=
  ∀ q u a b c, F q a → F u b → below (F q) c → below (F u) c → uncovered a b c

def canonical (F : Rule Q I) : Spec Q I where
  need q s := ∃ a, F q a ∧ s=complement a
  invalid _ _ := False
  contest q u d := ∃ c, below (F q) c ∧ below (F u) c ∧ d=complement c

theorem b3 (F : Rule Q I) :
    feasible (canonical F) ↔ asymmetric F := by
  constructor
  · intro h q u a b c f g v z
    exact h.2 q u (complement a) (complement b) (complement c)
      ⟨_,f,rfl⟩ ⟨_,g,rfl⟩ ⟨_,v,z,rfl⟩
  intro h
  constructor
  · exact fun _ _ _ _ no => False.elim no
  rintro q u _ _ _ ⟨a,f,rfl⟩ ⟨b,g,rfl⟩ ⟨c,v,z,rfl⟩
  exact h q u a b c f g v z

theorem q3 (f : Panel I → Prop) :
    feasible (canonical (fun _ : Unit => f)) ↔ cubic f := by
  rw [b3]
  constructor
  · intro h a b c u v t
    exact h () () a b c u v ⟨c,t,fun _ => id⟩ ⟨c,t,fun _ => id⟩
  rintro h _ _ a b c u v ⟨d,p,g⟩ _
  obtain ⟨i,r,s,t⟩ := h a b d u v p
  exact ⟨i,r,s,fun e => t (g i e)⟩

theorem canonicalExistence (F : Rule Q I) :
    (∃ a, serves (canonical F) a ∧ ¬breach (canonical F) a ∧
        ¬fork (canonical F) a) ↔ asymmetric F := by
  rw [WitnessCut.exact,b3]

-- Add a genuine single-view invalid outcome without changing the
-- consistency test. Intersection alone then no longer suffices.
def extendInvalid (F : Rule Q I) (v : Rule Q I) : Spec Q I :=
  {canonical F with invalid := v}
theorem separate (F : Rule Q I) (v : Rule Q I) :
    feasible (extendInvalid F v) ↔ asymmetric F ∧
      ∀ q a d, F q a → v q d → ∃ i, ¬a i ∧ d i := by
  constructor
  · intro h
    have p : feasible (canonical F) :=
      ⟨fun _ _ _ _ x => False.elim x,h.2⟩
    exact ⟨(b3 F).mp p,fun q a d f z => h.1 q _ d ⟨a,f,rfl⟩ z⟩
  rintro ⟨h,s⟩
  refine ⟨?_,((b3 F).mpr h).2⟩
  rintro q _ d ⟨a,f,rfl⟩ z
  exact s q a d f z

def intact : Rule Unit Unit := fun _ fault => ¬fault ()
def invisible : Rule Unit Unit := fun _ d => ¬d ()
theorem limitation :
    feasible (canonical intact) ∧ ¬feasible (extendInvalid intact invisible) := by
  have k : feasible (canonical intact) := by
    unfold intact;rw [q3];exact fun _ _ _ a b c => ⟨(),a,b,c⟩
  refine ⟨k,?_⟩
  intro h
  obtain ⟨i,_,u⟩ := ((separate ..).mp h).2 () (fun _ => False) (fun _ => False)
    (fun t => t) (fun t => t)
  exact u
end PriorQuorums
