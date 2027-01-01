import Cosmos

namespace Nine.OUFT
/- A reversible chart change between local observer descriptions.
   Paths contain actual admissible transformations, not all functions.
   Require a coherent label on each vertex for every root value. -/
structure Net (V A : Type) where
  path : V → V → (A → A) → Prop
  unit : ∀ x, path x x id
  join : ∀ {x y z f g}, path x y f → path y z g → path x z (g ∘ f)
  reverse : ∀ {x y f}, path x y f → ∃ g, path y x g ∧ ∀ a, g (f a)=a

variable {V A : Type} (G : Net V A) (root : V)
def sectionAt (label : V → A) :=
  ∀ x y f, G.path x y f → label y=f (label x)
def compatible (a : A) := ∃ label, label root=a ∧ sectionAt G label

theorem oneValue (reach : ∀ y, ∃ f, G.path root y f) (a : A) :
    compatible G root a ↔ ∀ k, G.path root root k → k a=a := by
  constructor
  · rintro ⟨l,e,s⟩ k h
    rw [←e]
    exact (s _ _ k h).symm
  intro loops
  let pick := fun y => Classical.choose (reach y)
  have good (y) : G.path root y (pick y) := Classical.choose_spec (reach y)
  have same (y f) (h : G.path root y f) : pick y a=f a := by
    obtain ⟨g,back,left⟩ := G.reverse (good y)
    obtain ⟨u,_,cancel⟩ := G.reverse back
    have e : g (f a)=g (pick y a) := (loops _ (G.join h back)).trans (left a).symm
    exact (cancel _).symm.trans ((congrArg u e.symm).trans (cancel _))
  refine ⟨fun y => pick y a,loops _ (good root),?_⟩
  exact fun x y f h => same y _ (G.join (good x) h)

theorem allValues (reach : ∀ y, ∃ f, G.path root y f) :
    (∀ a, compatible G root a) ↔ ∀ k, G.path root root k → k=id := by
  constructor
  · intro h k e
    exact funext fun a => (oneValue G root reach a).mp (h a) k e
  exact fun h a => (oneValue G root reach a).mpr (fun k e => by rw [h _ e];rfl)

theorem unique (reach : ∀ y, ∃ f, G.path root y f)
    (l m : V → A) (hl : sectionAt G l) (hm : sectionAt G m) (e : l root=m root) :
    l=m := by
  funext y
  obtain ⟨f,path⟩ := reach y
  rw [hl _ _ _ path,hm _ _ _ path,e]

-- Each pair of the three constraints is consistent, not all three.
theorem triangle :
    (∃ x y z : Bool, x=y ∧ y=z) ∧
    (∃ x y z : Bool, x=y ∧ z=(!x)) ∧
    (∃ x y z : Bool, y=z ∧ z=(!x)) ∧
    ¬∃ x y z : Bool, x=y ∧ y=z ∧ z=(!x) := by
  refine ⟨⟨true,true,true,rfl,rfl⟩,⟨true,true,false,rfl,rfl⟩,
    ⟨true,false,false,rfl,rfl⟩,?_⟩
  rintro ⟨x,_,_,rfl,rfl,e⟩
  cases x <;> contradiction

-- With a single site, every local permutation fixing 0 is allowed.
-- One label can be aligned, but not all. Reversibility is explicit.
def flip : Option Bool → Option Bool := Option.map Bool.not
theorem twice (x : Option Bool) : flip (flip x)=x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl
def loop : Net Unit (Option Bool) where
  path _ _ f := f=id ∨ f=flip
  unit _ := .inl rfl
  join := by
    rintro _ _ _ _ _ (rfl|rfl) (rfl|rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    exact .inl (funext twice)
  reverse := by
    rintro _ _ _ (rfl|rfl)
    · exact ⟨id,.inl rfl,fun _ => rfl⟩
    exact ⟨flip,.inr rfl,twice⟩

theorem oneNotAll : compatible loop () none ∧ ¬compatible loop () (some true) := by
  have reach : ∀ y, ∃ f, loop.path () y f := fun _ => ⟨id,.inl rfl⟩
  constructor
  · apply (oneValue loop () reach _).mpr
    rintro k (rfl|rfl) <;> rfl
  intro h
  have e := (oneValue loop () reach _).mp h flip (.inr rfl)
  cases e

-- Stable recoding cannot manufacture an unobservable fact.
theorem noExtra {X U V T : Type} (u : X → U) (v : X → V)
    (f : U × V → T) (h : X → Bool)
    (missing : ¬AtlasCosmos.Retains (AtlasCosmos.joint u v) h) :
    ¬AtlasCosmos.Retains (f ∘ AtlasCosmos.joint u v) h :=
  fun k => missing (AtlasCosmos.retains_trans ⟨f,fun _ => rfl⟩ k)
end Nine.OUFT
