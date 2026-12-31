import Separation
namespace DesignCuts
open Coupled FiveRates
variable {I X S : Type}

-- A public choice changes the entire set of normal histories and emergency
-- sensing contracts. A separate guard accounts for all transition phases.
structure Setup (X : Type) where
  alpha : Nat
  record : X → History
  clock : Nat → Nat
  mono : JointRate.Rising clock
  slots : Nat
  budget : Nat
  allowed : Prop

def passes (d : Setup X) (A : X → Prop) :=
  d.allowed ∧ viable d.alpha (fun x : Subtype A => d.record x.val) d.clock d.slots d.budget

def possible (d : I → Setup X) (A : X → Prop) := ∃ j,passes (d j) A

def two (x y : X) : X → Prop := fun z => z=x ∨ z=y
theorem small (d : Setup X) (A : X → Prop) (v : ∃ x,A x) :
    passes d A ↔ ∀ x y,A x → A y → passes d (two x y) := by
  simp only [passes,twoWitness _ _ _ d.mono]
  constructor
  · intro h x y ax ay
    have keep : ∀ z : Subtype (two x y), A z.val := by
      intro z;rcases z.property with e|e
      · exact e.symm ▸ ax
      · exact e.symm ▸ ay
    exact ⟨h.1,fun z => h.2.1 ⟨_,keep z⟩,
      fun z u => h.2.2 ⟨_,keep z⟩ ⟨_,keep u⟩⟩
  intro h
  obtain ⟨z,j⟩ := v
  exact ⟨(h z z j j).1,fun x => (h _ _ x.property x.property).2.1 ⟨_,Or.inl rfl⟩,
    fun x y => (h _ _ x.property y.property).2.2 ⟨_,Or.inl rfl⟩ ⟨_,Or.inr rfl⟩⟩

def pool (w : I → X × X) : X → Prop := fun x => ∃ i,two (w i).1 (w i).2 x

-- Two histories for each available public action suffice, NOT two overall.
theorem obstruction (d : I → Setup X) (A : X → Prop) (v : ∃ x,A x) :
    ¬possible d A ↔ ∃ w : I → X × X,(∀ x,pool w x → A x) ∧ ¬possible d (pool w) := by
  classical
  constructor
  · intro h
    have bad (i : I) : ∃ p : X × X,A p.1 ∧ A p.2 ∧ ¬passes (d i) (two p.1 p.2) := by
      apply Classical.byContradiction
      intro z
      exact h ⟨i,(small (d i) A v).mpr (fun x y a b => Classical.byContradiction
        (fun n => z ⟨(x,y),a,b,n⟩))⟩
    let w := fun i => Classical.choose (bad i)
    have k := fun i => Classical.choose_spec (bad i)
    refine ⟨w,?_,?_⟩
    · rintro x ⟨i,e|e⟩
      · rw [e];exact (k i).1
      · rw [e];exact (k i).2.1
    rintro ⟨i,s⟩
    have l : pool w (w i).1 := ⟨i,Or.inl rfl⟩
    exact (k i).2.2 ((small _ _ ⟨_,l⟩).mp s _ _ l ⟨i,Or.inr rfl⟩)
  rintro ⟨w,u,h⟩ ⟨i,p⟩
  have e : pool w (w i).1 := ⟨i,Or.inl rfl⟩
  exact h ⟨i,(small _ _ ⟨_,e⟩).mpr (fun x y r s =>
    (small _ _ v).mp p _ _ (u x r) (u y s))⟩

-- Sharpness even with identical, positive time, service, and read speed.
-- Mode i makes exactly its own opposite pair hard to separate.
def instanceAt [DecidableEq I] (i : I) : Setup (I × Bool) where
  alpha := 1
  record x := ⟨x.2,0,JointRate.steady 1,JointRate.steady 0,JointRate.steady 0,
    if x.1=i then 1 else 0,0⟩
  clock _ := 3
  mono _ _ _ := Nat.le_refl _
  slots := 1
  budget := 0
  allowed := True

theorem modeIff [DecidableEq I] (i : I) (A : I × Bool → Prop) :
    passes (instanceAt i) A ↔ ¬(A (i,false) ∧ A (i,true)) := by
  rw [passes,twoWitness _ _ _ (instanceAt i).mono]
  simp only [instanceAt,load,input,JointRate.steady,JointRate.peak]
  constructor
  · rintro ⟨_,_,e⟩ ⟨u,v⟩
    have := e ⟨_,u⟩ ⟨_,v⟩ (by simp) 0 (by decide) (by simp)
    omega
  intro no
  refine ⟨trivial,fun _ => by decide,?_⟩
  rintro ⟨⟨x,b⟩,u⟩ ⟨⟨y,c⟩,v⟩ ne _ _ k
  dsimp only at ne k
  have hx : x=i := by split at k <;> split at k <;> first | assumption | omega
  have hy : y=i := by split at k <;> split at k <;> first | assumption | omega
  subst x;subst y
  cases b <;> cases c <;> first | contradiction | exact False.elim (no ⟨u,v⟩) | exact False.elim (no ⟨v,u⟩)

theorem sharp [DecidableEq I] (A : I × Bool → Prop) :
    ¬possible instanceAt A ↔ ∀ x,A x := by
  classical
  simp only [possible,modeIff,not_exists,Classical.not_not]
  exact ⟨fun h ⟨i,b⟩ => by cases b;exact (h i).1;exact (h i).2,fun h i => ⟨h _,h _⟩⟩

-- State is public; possible histories and safety/phase guards are supplied,
-- NOT inferred from a claim of an improving system. No history-dependent
-- choice of mode inside one public state.
def recursiveGame (d : S → I → Setup X) (next : S → I → S → Prop) :
    Dynamic.Game S I where
  ok s i := passes (d s i) (fun _ => True)
  step := next

theorem forever [Nonempty I] (d : S → I → Setup X) (next : S → I → S → Prop) (s : S) :
    (∃ p,Renewal.Valid (recursiveGame d next).ok next p s) ↔
    ∃ K : S → Prop,K s ∧ ∀ t,K t → ∃ j,
      (d t j).allowed ∧
      windowsOK (d t j).alpha (fun x : {_x : X // True} => (d t j).record x.val)
        (d t j).clock (d t j).slots (d t j).budget ∧
      (∃ u,next t j u) ∧ ∀ u,next t j u → K u := by
  rw [Renewal.renewableIff]
  simp only [recursiveGame,passes,frontier _ _ _ (d _ _).mono,and_assoc]
end DesignCuts
