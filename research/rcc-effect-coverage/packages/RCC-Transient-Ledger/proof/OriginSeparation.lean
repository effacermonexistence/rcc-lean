import AssuranceCase

/- When a recorder reports only the UNION of permissions or effects,
   a duplicate hidden source can be invisible at every tested input.
   This is a separate question from behavior containment. -/
namespace OriginSeparation
open ProbeBasis
variable {X I E : Type}
def observed (onSite : X → I → Prop) (a : Map I E) (x : X) (e : E) :=
  ∃ i, onSite x i ∧ a i e
def separates (onSite : X → I → Prop) (d : Map I E) :=
  ∀ i e, ¬d i e → ∃ x, onSite x i ∧ ¬observed onSite d x e

theorem indistinguishable (onSite : X → I → Prop) (d : Map I E) (i : I) (e : E)
    (omitted : ¬d i e) (hidden : ∀ x, onSite x i → observed onSite d x e) :
    ∃ a, ¬sub a d ∧ ∀ x y, observed onSite a x y ↔ observed onSite d x y := by
  let a : Map I E := fun j b => d j b ∨ (i=j ∧ e=b)
  refine ⟨a,fun h => omitted (h i e (.inr ⟨rfl,rfl⟩)),?_⟩
  intro x y
  constructor
  · rintro ⟨j,h,u|⟨rfl,rfl⟩⟩
    · exact ⟨j,h,u⟩
    exact hidden x h
  rintro ⟨j,h,u⟩;exact ⟨j,h,.inl u⟩

theorem fixed (onSite : X → I → Prop) (d : Map I E) :
    (∀ a, sub (observed onSite a) (observed onSite d) → sub a d) ↔
    separates onSite d := by
  constructor
  · intro sound i e missing
    apply Classical.byContradiction;intro no
    have covered : ∀ x, onSite x i → observed onSite d x e := by
      intro x h;exact Classical.byContradiction (fun v => no ⟨x,h,v⟩)
    obtain ⟨a,b,k⟩ := indistinguishable onSite d i e missing covered
    exact b (sound a (fun x y => (k x y).mp))
  intro h a subMap i e real
  apply Classical.byContradiction;intro absent
  obtain ⟨x,k,neg⟩ := h i e absent
  exact neg (subMap x e ⟨i,k,real⟩)

def isolate (onSite : X → I → Prop) :=
  ∀ i, ∃ x, onSite x i ∧ ∀ j, onSite x j → j=i

-- For ANY possible declaration even a single binary endpoint can force
-- an isolation witness for every source. A fixed declaration may not.
theorem unrestricted (onSite : X → I → Prop) :
    (∀ a d : Map I Unit, sub (observed onSite a) (observed onSite d) → sub a d) ↔
      isolate onSite := by
  constructor
  · intro all i
    let d : Map I Unit := fun j _ => j≠i
    have h := (fixed onSite d).mp (fun a => all a d)
    obtain ⟨x,b,u⟩ := h i () (fun n => n rfl)
    exact ⟨x,b,fun j a => Classical.byContradiction (fun ne => u ⟨j,a,ne⟩)⟩
  intro k a d
  refine (fixed onSite d).mpr ?_ a
  intro i e v
  obtain ⟨x,g,t⟩ := k i
  refine ⟨x,g,?_⟩
  rintro ⟨j,u,b⟩
  rw [t j u] at b;contradiction

-- Probe exactly the singleton seed when the input case is a monotone
-- closure. Every other experiment enabling i includes those consequences.
open Anchor Ingredients
variable {n : Nat}
def activates (rs : Book n) (s : Sites n) (i : Fin n) := close rs s i=true
def singleton (i : Fin n) : Sites n := fun j => decide (j=i)

theorem leastInput (rs : Book n) (i : Fin n) (s : Sites n) (onI : activates rs s i) :
    CarryScope.Sub (close rs (singleton i)) (close rs s) := by
  apply Extension.cut
  intro j h;have t : j=i := of_decide_eq_true h
  subst j;exact onI

theorem allInputs (rs : Book n) (d : Map (Fin n) E) :
    separates (activates rs) d ↔
      ∀ i j e, activates rs (singleton i) j → d j e → d i e := by
  constructor
  · intro f i j e reaches declared
    apply Classical.byContradiction;intro b
    obtain ⟨s,v,miss⟩ := f i e b
    exact miss ⟨j,leastInput rs i s v j reaches,declared⟩
  intro h i e absent
  have a : activates rs (singleton i) i :=
    Extension.extendsSeed _ _ _ (by simp [singleton])
  exact ⟨_,a,fun ⟨j,p,y⟩ => absent (h i j e p y)⟩

-- A fixed, independent source tag avoids the union ambiguity, even
-- when one source always co-activates another.
theorem tagged (rs : Book n) (a d : Map (Fin n) E) :
    sub (fun s (p : Fin n × E) => activates rs s p.1 ∧ a p.1 p.2)
        (fun s (p : Fin n × E) => activates rs s p.1 ∧ d p.1 p.2) ↔ sub a d := by
  constructor
  · intro h i e x
    exact (h (singleton i) (i,e)
      ⟨Extension.extendsSeed _ _ i (by simp [singleton]),x⟩).2
  exact fun h _ _ u => ⟨u.1,h _ _ u.2⟩
end OriginSeparation
